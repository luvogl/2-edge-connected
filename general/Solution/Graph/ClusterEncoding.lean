module

public import Solution.Graph.ClusterHierarchy
public import Solution.Graph.QueryOperations
public import Solution.Graph.RepriceEncoding
import Solution.Exchanges.ScanProjection
import Solution.Ascending.EligibilityEncoding
import Solution.Machines.ComponentMasks
import Solution.Machines.UnaryArithmetic
import Solution.Machines.UnaryLookups
import Solution.Optimization.RationalQueries
import Mathlib.Tactic

/-! Enumerate threshold components by their price and vertex. Repeated masks
are retained in this table and can be filtered by their first occurrence. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def levelAt (d : Guide G) : Fin (G.m+1) → ℚ :=
  Fin.lastCases 0 d

lemma levelAt_range (d : Guide G) : Set.range (G.levelAt d) = ↑(G.priceLevels d) := by
  ext t
  change (∃ i, G.levelAt d i = t) ↔ t ∈ G.priceLevels d
  simp only [priceLevels,mem_insert,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    refine Fin.lastCases ?_ (fun e => ?_) i hi
    · intro h
      exact Or.inl (by simpa only [levelAt,Fin.lastCases_last] using h.symm)
    · intro he
      exact Or.inr ⟨e,by simpa [levelAt] using he⟩
  · rintro (rfl | ⟨e,rfl⟩)
    · exact ⟨Fin.last G.m,by simp [levelAt]⟩
    · exact ⟨e.castSucc,by simp [levelAt]⟩

@[expose] def hierarchyRows (d : Guide G) : List (Shore G) :=
  (List.ofFn fun v : V G => ({v} : Shore G)) ++
    (List.ofFn fun i : Fin (G.m+1) =>
      List.ofFn fun v : V G => G.component (G.threshold d (G.levelAt d i)) v).flatten

theorem mem_hierarchyRows (d : Guide G) (C : Shore G) :
    C ∈ G.hierarchyRows d ↔ C ∈ G.clusters d := by
  simp only [hierarchyRows,List.mem_append,List.mem_ofFn,List.mem_flatten]
  constructor
  · rintro (⟨v,rfl⟩ | ⟨_,⟨i,rfl⟩,h⟩)
    · exact G.singleton_cluster d v
    · obtain ⟨v,rfl⟩ := List.mem_ofFn.mp h
      apply G.cluster_of_threshold
      · rw [← SetLike.mem_coe,← G.levelAt_range d]
        exact ⟨i,rfl⟩
      · exact (G.mem_components_iff _ _).mpr ⟨v,rfl⟩
  · intro h
    rcases G.cluster_cases h with ⟨v,rfl⟩ | ⟨t,ht,hC⟩
    · exact Or.inl ⟨v,rfl⟩
    · have htr : t ∈ Set.range (G.levelAt d) := by rw [G.levelAt_range d]; exact ht
      obtain ⟨i,rfl⟩ := htr
      obtain ⟨v,rfl⟩ := (G.mem_components_iff _ _).mp hC
      exact Or.inr ⟨_,⟨i,rfl⟩,List.mem_ofFn.mpr ⟨v,rfl⟩⟩

theorem hierarchyRows_length (d : Guide G) : (G.hierarchyRows d).length = G.n + (G.m+1)*G.n := by
  unfold hierarchyRows
  rw [List.length_append,List.length_ofFn,List.length_flatten,List.map_ofFn]
  simp only [Function.comp_def,List.length_ofFn,List.ofFn_const,List.sum_replicate,nsmul_eq_mul,Nat.cast_id]

end WeightedECSS.Graph

namespace WeightedECSS
open Graph

structure HierarchyInput where
  G : Graph
  d : Guide G
  nonneg : ∀ e, 0 ≤ d e

@[reducible, expose] def HierarchyInput.word (a : HierarchyInput) : Word :=
  frameWord (graphWord a.G) (guideWord a.d)

@[expose] def HierarchyInput.output (a : HierarchyInput) : Word :=
  wordBatch ((a.G.hierarchyRows a.d).map setWord)

private abbrev LevelJob := (a : HierarchyInput) × Fin (a.G.m+1)

@[reducible] private def levelInput (a : LevelJob) : Word :=
  frameWord (List.replicate a.2.val true) a.1.word

private lemma level_vector (a : HierarchyInput) :
    (List.ofFn (a.G.levelAt a.d)).flatMap ratWord = guideWord a.d ++ ratWord 0 := by
  rw [List.ofFn_succ_last]
  simp only [Graph.levelAt,Fin.lastCases_castSucc,Fin.lastCases_last,List.flatMap_def,List.map_append,
    List.map_cons,List.map_nil,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
    guideWord,List.map_ofFn,Function.comp_def]

private def runLevel : WordQuery levelInput (fun r => wordBatch
    (List.ofFn fun v : V r.1.G => setWord (r.1.G.component (r.1.G.threshold r.1.d (r.1.G.levelAt r.1.d r.2)) v))) :=
  let raw := WordQuery.id levelInput
  let index : WordQuery levelInput (fun r => List.replicate r.2.val true) := raw.left
  let values : WordQuery levelInput (fun r => guideWord r.1.d) := raw.right.right
  let levels : WordQuery levelInput (fun r => (List.ofFn (r.1.G.levelAt r.1.d)).flatMap ratWord) :=
    (values.append (WordQuery.const levelInput (ratWord 0))).castOutput fun r => (level_vector r.1).symm
  let t : WordQuery levelInput (fun r => ratWord (r.1.G.levelAt r.1.d r.2)) :=
    (index.pair levels).mapOutput Machine.ratWordAt fun r => by
      have h := Machine.runs_ratWordAt (List.ofFn (r.1.G.levelAt r.1.d)) [] r.2.val (by simpa only [List.length_ofFn] using r.2.isLt)
      simpa only [List.append_nil,List.getElem_ofFn,Fin.eta] using h
  let priced : WordQuery levelInput (fun r => graphWord (r.1.G.reprice r.1.d r.1.nonneg)) := (raw.right.left.pair raw.right.right).mapOutput Machine.repriceGraph
    (fun r => by simpa only [guideWord,vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def] using
      Machine.runs_repriceGraph r.1.G r.1.d r.1.nonneg)
  let pricedMask : WordQuery levelInput (fun r => setWord ((r.1.G.reprice r.1.d r.1.nonneg).belowPrice (r.1.G.levelAt r.1.d r.2))) :=
    WordQuery.mapOutput
      (first := fun r : LevelJob => frameWord (graphWord (r.1.G.reprice r.1.d r.1.nonneg))
        (ratWord (r.1.G.levelAt r.1.d r.2)))
      (priced.pair t) Machine.priceMask (fun r => Machine.runs_priceMask
        (r.1.G.reprice r.1.d r.1.nonneg) (r.1.G.levelAt r.1.d r.2))
  let mask : WordQuery levelInput (fun r => setWord (r.1.G.threshold r.1.d (r.1.G.levelAt r.1.d r.2))) :=
    pricedMask.castOutput (fun r => by rw [Graph.belowPrice,Graph.threshold]; rfl)
  raw.right.left.componentMasks mask

private abbrev SingletonJob := (a : HierarchyInput) × V a.G

@[reducible] private def singletonInput (a : SingletonJob) : Word :=
  frameWord (List.replicate a.2.val true) a.1.word

private def runSingleton : WordQuery singletonInput (fun a => setWord ({a.2} : Shore a.1.G)) :=
  let raw := WordQuery.id singletonInput
  (raw.left.pair (raw.right.left.vertexTicks.pair raw.right)).mapOutput Machine.singletonMask
    (fun a => Machine.runs_singletonMask a.2 a.1.word)

def HierarchyInput.enumerate : WordQuery HierarchyInput.word HierarchyInput.output :=
  let raw := WordQuery.id HierarchyInput.word
  let leaves := (raw.left.vertexTicks.pair raw).indexedFramed
    (A := HierarchyInput) (dataWord := HierarchyInput.word) (entry := fun a v => setWord ({v} : Shore a.G)) runSingleton
  let components := ((raw.left.edgeTicks (G := HierarchyInput.G)).nextTicks.pair raw).indexed
    (A := HierarchyInput) (dataWord := HierarchyInput.word) (entry := fun a i => wordBatch (List.ofFn fun v : V a.G => setWord (a.G.component (a.G.threshold a.d (a.G.levelAt a.d i)) v))) runLevel
  (leaves.append components).castOutput (right := HierarchyInput.output) fun a => by
    unfold HierarchyInput.output Graph.hierarchyRows
    simp only [List.map_append,wordBatch,List.flatMap_append,List.map_ofFn,Function.comp_def]
    congr 1
    let lists := List.ofFn fun i : Fin (a.G.m+1) =>
      List.ofFn fun v : V a.G => a.G.component (a.G.threshold a.d (a.G.levelAt a.d i)) v
    let enc : List (Shore a.G) → Word := fun row => row.flatMap (fun S => batchEntryWord (setWord S))
    have h : (List.ofFn fun i : Fin (a.G.m+1) =>
        (List.ofFn fun v : V a.G => setWord (a.G.component (a.G.threshold a.d (a.G.levelAt a.d i)) v)).flatMap
          batchEntryWord) = lists.map enc := by
      simp only [lists,enc,List.map_ofFn,Function.comp_def]
      congr 1
      funext i
      have hMap : (List.ofFn fun v : V a.G => setWord (a.G.component (a.G.threshold a.d (a.G.levelAt a.d i)) v)) =
          (List.ofFn fun v : V a.G => a.G.component (a.G.threshold a.d (a.G.levelAt a.d i)) v).map setWord := by
        simp only [List.map_ofFn,Function.comp_def]
      rw [hMap,List.flatMap_map]
    rw [h]
    change (lists.map enc).flatten = _
    rw [List.flatMap_map]
    change (lists.map enc).flatten = lists.flatten.flatMap (fun S => batchEntryWord (setWord S))
    clear h
    generalize lists = rows
    induction rows with
    | nil => rfl
    | cons h t ih =>
      rw [List.map_cons,List.flatten_cons,List.flatten_cons,List.flatMap_append,ih]

end WeightedECSS
