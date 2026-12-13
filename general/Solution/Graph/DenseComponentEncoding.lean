module

public import Solution.Graph.DenseComponents
public import Solution.Machines.QueryFields
import Solution.Graph.MarkedFreeEncoding
import Solution.Graph.DegreeEncoding
import Solution.Graph.ShoreEncoding
import Solution.Graph.Connectivity
import Solution.Machines.GraphRows
import Solution.Machines.GraphHeader
import Solution.Machines.MaskRanks
import Solution.Machines.UnaryLookups
import Mathlib.Tactic

/-! Encode contraction to connected components with one row per physical label. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

open Graph

private structure DenseInput where
  G : Graph
  B : Edges G
  positive : 0 < G.n

private def DenseInput.word (a : DenseInput) : Word := frameWord (graphWord a.G) (setWord a.B)

private def DenseInput.table (a : DenseInput) : Word :=
  wordBatch (List.ofFn fun v : V a.G => setWord (a.G.component a.B v))

private def DenseInput.componentsWord (a : DenseInput) : Word := frameWord (graphWord a.G) a.table

private def DenseInput.rootsWord (a : DenseInput) : Word := frameWord a.componentsWord (setWord (a.G.componentRoots a.B))

private def prepareComponents : WordQuery DenseInput.word DenseInput.componentsWord :=
  let raw := WordQuery.id DenseInput.word
  raw.left.pair ((raw.left.append raw.right).mapOutput Machine.markedComponentMasks (fun a =>
    Machine.runs_markedComponentMasks a.G a.B))

private abbrev DenseVertex := (a : DenseInput) × V a.G

private def denseVertexWord (v : DenseVertex) : Word := frameWord (List.replicate v.2.val true) v.1.componentsWord

private def minimumComponentTicks : WordQuery denseVertexWord
    (fun v => List.replicate (v.1.G.componentRoot v.1.B v.2).val true) :=
  let raw := WordQuery.id denseVertexWord
  (raw.left.batchLookup (n := fun v : DenseVertex => v.1.G.n) (i := fun v => v.2)
    (record := fun v u => setWord (v.1.G.component v.1.B u)) raw.right.right).mapOutput
      Machine.minimumMaskIndex (fun v => Machine.runs_minimumMaskIndex _ (v.1.G.component_nonempty_at v.1.B v.2))

private theorem componentRoot_fixed_iff (G : Graph) (B : Edges G) (v : V G) :
    G.componentRoot B v = v ↔ v ∈ G.componentRoots B := by
  refine ⟨fun h => mem_image.mpr ⟨v,mem_univ _,h⟩,?_⟩
  rintro h
  obtain ⟨u,_,rfl⟩ := mem_image.mp h
  exact ((G.componentRoot_eq_iff B _ _).mpr ((G.mem_component_iff _ _ _).mp (G.componentRoot_mem B u))).symm

private def isComponentRoot : WordQuery denseVertexWord (fun v => [decide (v.2 ∈ v.1.G.componentRoots v.1.B)]) :=
  (minimumComponentTicks.natValue.eqNat (WordQuery.id denseVertexWord).left.natValue).castOutput fun v => by
    congr 1
    apply decide_eq_decide.mpr
    rw [Fin.val_inj]
    exact componentRoot_fixed_iff v.1.G v.1.B v.2

private def graphVertexTicks {T : Type} {word : T → Word} {g : T → Graph} (q : WordQuery word (graphWord ∘ g)) :
    WordQuery word (fun a => List.replicate (g a).n true) :=
  q.mapOutput Machine.takeUnaryPrefix fun a => by
    simpa only [Function.comp_def,graphWord,List.append_assoc,List.singleton_append,List.cons_append] using
      Machine.runs_takeUnaryPrefix (g a).n _

private def componentRootMask : WordQuery DenseInput.componentsWord (fun a => setWord (a.G.componentRoots a.B)) :=
  let raw := WordQuery.id DenseInput.componentsWord
  ((graphVertexTicks (g := DenseInput.G) raw.left).pair raw).writeMask
    (dataWord := DenseInput.componentsWord) (p := fun a (v : V a.G) => v ∈ a.G.componentRoots a.B)
      isComponentRoot |>.castOutput fun a => by congr 1; ext v; simp

private def prepareRoots : WordQuery DenseInput.word DenseInput.rootsWord :=
  prepareComponents.pipe ((WordQuery.id DenseInput.componentsWord).pair componentRootMask)

private abbrev DenseEdge := (a : DenseInput) × E a.G

private def denseEdgeWord (e : DenseEdge) : Word := frameWord (List.replicate e.2.val true) e.1.rootsWord

private def denseEndpoint (e : DenseEdge) (side : Bool) : V e.1.G := if side then (e.1.G.ends e.2).2 else (e.1.G.ends e.2).1

private def denseEndpointTicks (side : Bool) : WordQuery denseEdgeWord (fun e => List.replicate (denseEndpoint e side).val true) :=
  let raw := WordQuery.id denseEdgeWord
  let pair := (raw.left.pair raw.right.left.left).mapOutput Machine.edgeEndpointsAt
    (fun e => Machine.runs_edgeEndpointsAt e.1.G e.2)
  match side with
  | false => pair.left
  | true => pair.right

private def componentEndpoint (side : Bool) : WordQuery denseEdgeWord
    (fun e => natWord (e.1.G.denseComponent e.1.B e.1.positive (denseEndpoint e side)).val) :=
  let raw := WordQuery.id denseEdgeWord
  let v (e : DenseEdge) : DenseVertex := ⟨e.1,denseEndpoint e side⟩
  let idx := ((denseEndpointTicks side).pair raw.right.left).pipe (minimumComponentTicks.reindex v)
  (idx.pair raw.right.right).mapOutput Machine.maskRank fun e => by
    change Machine.maskRank.runs
      (frameWord (List.replicate (e.1.G.componentRoot e.1.B (denseEndpoint e side)).val true) (setWord (e.1.G.componentRoots e.1.B))) _
    unfold denseComponent
    rw [e.1.G.shoreIndex_val _ _ (e.1.G.componentRoot_mem_roots e.1.B _)]
    exact Machine.runs_maskRank _ _ (e.1.G.componentRoot_mem_roots e.1.B _)

private def denseEdgeRow : WordQuery denseEdgeWord (fun e => edgeRowWord (e.1.G.denseComponents e.1.B e.1.positive) e.2) :=
  ((componentEndpoint false).append ((componentEndpoint true).append (WordQuery.const denseEdgeWord (ratWord 0)))).castOutput
    (fun e => by simp only [edgeRowWord,denseEndpoint,ite_true,List.append_assoc]; rfl)

private def denseGraphQuery : WordQuery DenseInput.rootsWord (fun a => graphWord (a.G.denseComponents a.B a.positive)) :=
  let raw := WordQuery.id DenseInput.rootsWord
  let G := raw.left.left
  let n := raw.right.mapOutput Machine.unaryMaskCount (fun a => by
    simpa only [setWord_countP] using Machine.runs_unaryMaskCount (setWord (a.G.componentRoots a.B)))
  let l := G.mapOutput Machine.binaryEdgeCount (fun a => Machine.runs_binaryEdgeCount a.G)
  let m := G.mapOutput Machine.edgeCount (fun a => by simpa only [List.append_nil] using Machine.runs_edgeCount a.G [])
  let rows := (m.pair raw).indexed (dataWord := DenseInput.rootsWord) (n := fun a => a.G.m)
    (entry := fun a e => edgeRowWord (a.G.denseComponents a.B a.positive) e) denseEdgeRow
  (n.append (l.append rows)).castOutput fun a => by
    simp only [graphWord,edgeRowWord,denseComponents,shoreGraph,componentGraph,List.append_assoc]

def Machine.denseComponentGraph : Machine := (prepareRoots.pipe denseGraphQuery).machine

theorem Machine.runs_denseComponentGraph (G : Graph) (B : Edges G) (hG : 0 < G.n) :
    Machine.denseComponentGraph.runs (frameWord (graphWord G) (setWord B)) (graphWord (G.denseComponents B hG)) :=
  (prepareRoots.pipe denseGraphQuery).runs ⟨G,B,hG⟩

end WeightedECSS
