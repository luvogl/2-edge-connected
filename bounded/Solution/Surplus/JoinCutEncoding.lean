module

public import Solution.Optimization.ExactLP.TerminalCover.ParityCutSearch
public import Solution.Optimization.RationalQueries
public import Solution.Graph.ArcEncoding
import Solution.Graph.Connectivity
import Solution.Machines.BinaryFields
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.GraphHeader
import Solution.Machines.GraphRows
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Run parity-cut separation on an enabled set of edges. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Graph

structure JoinGraph where
  G : Graph
  twoVertices : 2 ≤ G.n

namespace JoinGraph

@[expose] def word (a : JoinGraph) : Word := graphWord a.G

@[expose] def endpoints (a : JoinGraph) (e : E a.G) : V a.G × V a.G :=
  if (a.G.ends e).1 = (a.G.ends e).2 then (⟨0,by have := a.twoVertices; omega⟩,⟨1,a.twoVertices⟩) else a.G.ends e

theorem endpoints_ne (a : JoinGraph) (e : E a.G) : (a.endpoints e).1 ≠ (a.endpoints e).2 := by
  by_cases h : (a.G.ends e).1 = (a.G.ends e).2
  · simp only [endpoints,h,ite_true]
    intro h'
    cases congrArg Fin.val h'
  · rw [endpoints,ite_eq_right h]
    exact h

def vertexWidth : WordQuery word (fun a => List.replicate a.G.n true) :=
  ⟨Machine.takeUnaryPrefix,fun a => by
    simpa only [word,graphWord,List.append_assoc,List.singleton_append,List.cons_append] using
      Machine.runs_takeUnaryPrefix a.G.n _⟩

def edgeWidth : WordQuery word (fun a => List.replicate a.G.m true) :=
  ⟨Machine.edgeCount,fun a => by simpa only [word,List.append_nil] using Machine.runs_edgeCount a.G []⟩

def endpointTable : WordQuery word (fun a => wordBatch ((arcOrder a.G).map (endpointFrame a.G))) :=
  ⟨Machine.arcEndpointTable,fun a => by simpa only [word,List.append_nil] using Machine.runs_arcEndpointTable a.G []⟩

@[expose] def edgeJob (x : (a : JoinGraph) × E a.G) : Word :=
  frameWord (List.replicate x.2.val true) (wordBatch ((arcOrder x.1.G).map (endpointFrame x.1.G)))

def readEndpoints : WordQuery edgeJob (fun x => endpointFrame x.1.G (x.2,false)) :=
  let f := WordQuery.id edgeJob
  (f.left.pair f.right).mapOutput Machine.batchAt fun x => by
    have h := Machine.runs_batchAt ((arcOrder x.1.G).map (endpointFrame x.1.G)) x.2.val
      (by rw [List.length_map,arcOrder_length]; omega)
    rwa [arcEndpointAt_edge x.1.G x.2] at h

def loopFlag : WordQuery edgeJob (fun x => [decide ((x.1.G.ends x.2).1 = (x.1.G.ends x.2).2)]) :=
  (readEndpoints.left.natValue.eqNat readEndpoints.right.natValue).castOutput fun x => by
    simp only [arcEnds,Bool.false_eq_true,ite_false,Fin.ext_iff]

private def edgeRow : WordQuery edgeJob (fun x =>
    natWord (x.1.endpoints x.2).1.val ++ natWord (x.1.endpoints x.2).2.val) :=
  (loopFlag.choose (WordQuery.const edgeJob (natWord 0 ++ natWord 1))
    (readEndpoints.left.natValue.append readEndpoints.right.natValue)).castOutput fun x => by
      by_cases h : (x.1.G.ends x.2).1 = (x.1.G.ends x.2).2 <;>
        simp only [h,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,endpoints,arcEnds]

def parityGraph : WordQuery word (fun a => ExactLP.parityCutGraphWord a.twoVertices a.endpoints a.endpoints_ne) :=
  let hdr := vertexWidth.append ((WordQuery.const word ([false] ++ natWord 0)).append edgeWidth.natValue)
  let rows := WordQuery.indexed (n := fun a : JoinGraph => a.G.m)
    (dataWord := fun a => wordBatch ((arcOrder a.G).map (endpointFrame a.G)))
    (entry := fun a e => natWord (a.endpoints e).1.val ++ natWord (a.endpoints e).2.val)
    (edgeWidth.pair endpointTable) edgeRow
  (hdr.append rows).castOutput fun a => by
    rw [ExactLP.parityCutGraphWord_eq]
    simp only [List.ofFn_eq_map,List.flatMap_map,List.flatten_eq_flatMap,id_eq,List.append_assoc]

end JoinGraph

structure JoinGuide where
  graph : JoinGraph
  enabled : Edges graph.G
  terminals : Shore graph.G
  guide : Guide graph.G

namespace JoinGuide

abbrev G (a : JoinGuide) := a.graph.G

@[expose] def word (a : JoinGuide) : Word := frameWord a.graph.word
  (frameWord (setWord a.enabled) (frameWord (setWord a.terminals) (vectorWord a.guide)))

@[expose] def capacity (a : JoinGuide) (e : E a.G) : ℚ :=
  if e ∈ a.enabled ∧ (a.G.ends e).1 ≠ (a.G.ends e).2 then a.guide e else 0

private def capacityData (a : JoinGuide) : Word :=
  frameWord (wordBatch ((arcOrder a.G).map (endpointFrame a.G)))
    (frameWord (setWord a.enabled) (vectorWord a.guide))

private def capacityJob (x : (a : JoinGuide) × E a.G) : Word :=
  frameWord (List.replicate x.2.val true) (capacityData x.1)

private def capacityEntry : WordQuery capacityJob (fun x => ratWord (x.1.capacity x.2)) :=
  let f := WordQuery.id capacityJob
  let loop := (f.left.pair f.right.left).pipe (JoinGraph.loopFlag.reindex
    (fun x : (a : JoinGuide) × E a.G => (⟨x.1.graph,x.2⟩ : (g : JoinGraph) × E g.G)))
  let on := f.left.maskBit f.right.right.left
  ((on.andBit loop.notBit).choose (f.left.ratAt f.right.right.right) (WordQuery.const capacityJob (ratWord 0))).castOutput
    fun x => by
      by_cases he : x.2 ∈ x.1.enabled <;> by_cases hl : (x.1.G.ends x.2).1 = (x.1.G.ends x.2).2 <;>
        simp [capacity,he,hl]

private def parityRequest : WordQuery word (fun a => frameWord
    (frameWord (ExactLP.parityCutGraphWord a.graph.twoVertices a.graph.endpoints a.graph.endpoints_ne) (vectorWord a.capacity))
    (setWord a.terminals)) :=
  let f := WordQuery.id word
  let geom := f.left.pipe (JoinGraph.parityGraph.reindex JoinGuide.graph)
  let edgeCount := f.left.pipe (JoinGraph.edgeWidth.reindex JoinGuide.graph)
  let ends := f.left.pipe (JoinGraph.endpointTable.reindex JoinGuide.graph)
  let data := ends.pair (f.right.left.pair f.right.right.right)
  let cap := (WordQuery.indexed (n := fun a : JoinGuide => a.G.m) (dataWord := capacityData)
    (entry := fun a e => ratWord (a.capacity e)) (edgeCount.pair data) capacityEntry).castOutput
    fun a => by simp only [vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def]
  (geom.pair cap).pair f.right.right.left

private lemma cutMass_eq (a : JoinGuide) (S : Shore a.G) :
    (∑ e : E a.G, if ((a.graph.endpoints e).1 ∈ S) ≠ ((a.graph.endpoints e).2 ∈ S) then a.capacity e else 0) =
      ∑ e ∈ a.G.cut a.enabled S, a.guide e := by
  have hCut : a.G.cut a.enabled S = (univ : Edges a.G).filter (fun e =>
      e ∈ a.enabled ∧ ¬ ((a.G.ends e).1 ∈ S ↔ (a.G.ends e).2 ∈ S)) := by
    ext i
    simp only [mem_cut_iff,mem_filter,mem_univ,true_and]
  rw [hCut,sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases h : (a.G.ends e).1 = (a.G.ends e).2
  · simp [capacity,h]
  · by_cases hA : e ∈ a.enabled <;> by_cases h₁ : (a.G.ends e).1 ∈ S <;> by_cases h₂ : (a.G.ends e).2 ∈ S <;>
      simp [JoinGraph.endpoints,capacity,h,hA,h₁,h₂]

private def flattenCutReply : Machine :=
  Machine.firstBit.chooseQuery
    ((Machine.constantWord [true]).concatOutput (Machine.dropBit.compose (Machine.batch Machine.identityWord)))
    (Machine.constantWord [false])

def parityTest : Machine := (parityRequest.machine.compose ExactLP.parityCutSearch).compose flattenCutReply

set_option maxHeartbeats 800000 in
theorem runs_parityTest (a : JoinGuide) (hx : ∀ e, 0 ≤ a.guide e) (hT : Even a.terminals.card) :
    ((∀ S : Shore a.G, Odd (a.terminals ∩ S).card → 1 ≤ ∑ e ∈ a.G.cut a.enabled S, a.guide e) ∧
      parityTest.runs a.word [false]) ∨
    ∃ S : Shore a.G, Odd (a.terminals ∩ S).card ∧ (∑ e ∈ a.G.cut a.enabled S, a.guide e) < 1 ∧
      parityTest.runs a.word (true :: setWord S) := by
  have hcap (e : E a.G) : 0 ≤ a.capacity e := by unfold capacity; split <;> first | exact hx e | exact le_rfl
  rcases ExactLP.runs_parityCutSearch a.graph.twoVertices a.graph.endpoints a.graph.endpoints_ne a.capacity hcap a.terminals hT
    with ⟨hCuts,hRun⟩ | ⟨S,hS,hVal,hRun⟩
  · refine Or.inl ⟨fun S hS => a.cutMass_eq S ▸ hCuts S hS,?_⟩
    exact Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ (parityRequest.runs a) hRun)
      (Machine.runs_chooseQuery _ _ _ (Machine.runs_firstBit false []) (by simp)
        (fun _ => Machine.runs_constantWord _ [false]))
  · have hm : (∑ e ∈ a.G.cut a.enabled S, a.guide e) < 1 := a.cutMass_eq S ▸ hVal
    let fields := (setWord S).map fun b => [b]
    have hBits : fields.flatten = setWord S := by
      simp only [fields,List.flatten_eq_flatMap,List.flatMap_map,id_eq]
      rw [← List.map_eq_flatMap]
      exact List.map_id _
    have hFlat (ws : List Word) : List.Forall₂ Machine.identityWord.runs ws ws := by
      induction ws with
      | nil => exact .nil
      | cons w ws ih => exact .cons (Machine.runs_identityWord w) ih
    have hFlatten := Machine.runs_batch Machine.identityWord fields fields (hFlat fields)
    rw [hBits] at hFlatten
    have hTail := Machine.runs_compose _ _ _ _ _ (Machine.runs_dropBit true (wordBatch fields)) hFlatten
    have hReply : flattenCutReply.runs (true :: wordBatch fields) (true :: setWord S) :=
      Machine.runs_chooseQuery _ _ _ (Machine.runs_firstBit true (wordBatch fields)) (fun _ =>
      Machine.runs_concatOutput _ _ _ _ _ (Machine.runs_constantWord _ [true]) hTail) (by simp)
    exact Or.inr ⟨S,hS,hm,Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ (parityRequest.runs a) hRun) hReply⟩

end JoinGuide
end BoundedWeights
