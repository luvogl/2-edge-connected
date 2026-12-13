module

public import Solution.Exchanges.ScanTick
import Solution.Exchanges.ScanOrderEncoding
import Solution.Graph.FreeEncoding
import Solution.Machines.Composition
import Solution.Machines.FiniteLookup
import Solution.Machines.GraphRows
import Solution.Machines.MaskOperations
import Solution.Machines.RecordProducts
import Solution.Machines.WordFolds
import Mathlib.Data.Finset.Range
import Mathlib.Tactic

/-! Run each scan independently in nondecreasing order of its upper endpoints. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

private def scanJobs (G : Graph) (D : Arcs G) (A : Edges G) : List Word := G.priceOrder.map (scanJob G D A)

private def prepareScan (h : ℚ) (j : ℕ) : Machine :=
  let graph := Machine.keepFrameContext
  let base := Machine.takeFramePayload.compose Machine.keepFrameContext
  let eligible := Machine.scanEligible h j
  let labels := graph.compose Machine.scanOrder
  let dataWord := graph.pairOutput (base.pairOutput (eligible.compose Machine.frameEntry))
  let jobs := (dataWord.pairOutput labels).compose (Machine.mapSharedRecords Machine.frameEntry)
  let empty := (graph.compose Machine.edgeCount).compose (Machine.mapWord (fun _ => [false]) [])
  empty.pairOutput jobs

private theorem runs_prepareScan (a : ScanInput) (h : ℚ) (j : ℕ) :
    (prepareScan h j).runs a.word (frameWord (setWord (∅ : Edges a.G))
      (wordBatch (scanJobs a.G a.D (a.G.scanLabels h a.D a.w j)))) := by
  let G := a.G
  let A := G.scanLabels h a.D a.w j
  let table := wordBatch (a.w.map (moveItem G))
  let tail := frameWord (G.arcsWord a.D) table
  let dataWord := frameFields [graphWord G,G.arcsWord a.D,setWord A] []
  have hg := Machine.runs_keepFrameContext (graphWord G) tail
  have hd := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (graphWord G) tail)
    (Machine.runs_keepFrameContext (G.arcsWord a.D) table)
  have he := Machine.runs_scanEligible a h j
  have hEnd := Machine.runs_compose _ _ _ _ _ he (Machine.runs_frameEntry (setWord A))
  have hData := Machine.runs_pairOutput _ _ a.word _ _ hg (Machine.runs_pairOutput _ _ a.word _ _ hd hEnd)
  have hLabels := Machine.runs_compose _ _ _ _ _ hg (Machine.runs_scanOrder G)
  have hJob := Machine.runs_mapSharedRecords Machine.frameEntry dataWord G.priceOrder
    (fun e => List.replicate e.val true) (fun e => batchEntryWord (scanJob G a.D A e))
    (fun e _ => by simpa only [scanJob,frameFields,List.foldr_cons,List.foldr_nil,batchEntryWord,frameWord,
      List.append_nil,dataWord] using Machine.runs_frameEntry (scanJob G a.D A e))
  have hBatch : G.priceOrder.flatMap (fun e => batchEntryWord (scanJob G a.D A e)) =
      wordBatch (scanJobs G a.D A) := by simp only [wordBatch,scanJobs,List.flatMap_map]
  rw [hBatch] at hJob
  have hm := Machine.runs_edgeCount G []
  rw [List.append_nil] at hm
  have hEmpty : (Machine.mapWord (fun _ => [false]) []).runs (List.replicate G.m true) (setWord (∅ : Edges G)) := by
    simpa only [← List.map_eq_flatMap,List.map_replicate,List.append_nil,setWord,notMem_empty,
      decide_false,List.ofFn_const] using Machine.runs_mapWord (fun _ => [false]) [] (List.replicate G.m true)
  exact Machine.runs_pairOutput _ _ a.word _ _
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ hg hm) hEmpty)
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ a.word _ _ hData hLabels) hJob)

private def scanAdvance (G : Graph) (h : ℚ) (j : ℕ) (D : Arcs G) (A S : Edges G) (e : E G) : Edges G :=
  (ScanTick.mk G D A e S).outcome h j

private theorem scanTrace (G : Graph) (h : ℚ) (j : ℕ) (D : Arcs G) (A S : Edges G) (labels : List (E G)) :
    WidthPreservingWordFold (Machine.scanTick h j) (setWord S) (labels.map (scanJob G D A))
      (setWord (labels.foldl (scanAdvance G h j D A) S)) := by
  induction labels generalizing S with
  | nil => exact .nil _
  | cons e l ih =>
    exact .cons (Machine.runs_scanTick ⟨G,D,A,e,S⟩ h j)
      (by simp only [setWord,List.length_ofFn]) (ih (scanAdvance G h j D A S e))

private theorem scanAdvance_eq (G : Graph) (h : ℚ) (j : ℕ) (D : Arcs G) (A S : Edges G) (labels : List (E G)) :
    labels.foldl (scanAdvance G h j D A) S =
      (labels.filter fun e => decide (e ∈ A)).foldl (fun R e =>
        if G.joined (G.proj (G.cheapArcs D (G.scanUpper h j e)) ∪ R) (G.ends e).1 (G.ends e).2
        then R else insert e R) S := by
  induction labels generalizing S with
  | nil => rfl
  | cons e l ih =>
    by_cases hA : e ∈ A
    · by_cases hJ : G.joined (G.proj (G.cheapArcs D (G.scanUpper h j e)) ∪ S) (G.ends e).1 (G.ends e).2
      · simpa only [List.foldl_cons,scanAdvance,ScanTick.outcome,ScanTick.joined,ScanTick.cheap,List.filter_cons,
          hA,hJ,decide_true,ite_true,not_true_eq_false,and_false,ite_false] using ih S
      · simpa only [List.foldl_cons,scanAdvance,ScanTick.outcome,ScanTick.joined,ScanTick.cheap,List.filter_cons,
          hA,hJ,decide_true,ite_true,not_false_eq_true,and_true,ite_false] using ih (insert e S)
    · simpa only [List.foldl_cons,scanAdvance,ScanTick.outcome,List.filter_cons,hA,decide_false,
        Bool.false_eq_true,false_and,ite_false] using ih S

def Machine.runScan (h : ℚ) (j : ℕ) : Machine := (prepareScan h j).compose (Machine.foldWords (Machine.scanTick h j))

theorem Machine.runs_runScan (a : ScanInput) (h : ℚ) (hh : 0 < h) (j : ℕ) :
    ∃ R, a.G.scan a.D (a.G.scanLabels h a.D a.w j) (a.G.scanUpper h j) R ∧
      (Machine.runScan h j).runs a.word (setWord R) := by
  let G := a.G
  let A := G.scanLabels h a.D a.w j
  let labels := G.priceOrder
  let R := labels.foldl (scanAdvance G h j a.D A) ∅
  let eligible := labels.filter fun e => decide (e ∈ A)
  have hRun := Machine.runs_compose _ _ _ _ _ (runs_prepareScan a h j)
    (Machine.runs_foldWords _ _ _ _ (scanTrace G h j a.D A ∅ labels))
  have hr := (stepRatio_pos hh j).le
  have hOrder : labels.Pairwise (fun e f => G.scanUpper h j e ≤ G.scanUpper h j f) :=
    G.priceOrder_sorted.imp fun {e f} h => by
      unfold Graph.scanUpper
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by linarith)
  refine ⟨R,⟨?_,eligible,List.Nodup.filter _ G.priceOrder_nodup,?_,hOrder.filter _,scanAdvance_eq G h j a.D A ∅ labels⟩,hRun⟩
  · intro e he
    have hel : e ∈ G.links := by
      by_cases hj : j = mSteps h
      · simpa only [A,Graph.scanLabels,hj,ite_true] using he
      · exact (mem_filter.mp (by simpa only [A,Graph.scanLabels,hj,ite_false] using he)).1
    have hp : 0 < G.c e := lt_of_le_of_ne (G.nonneg e) (Ne.symm ((G.mem_links_iff e).mp hel))
    have hc : (0 : ℝ) ≤ G.c e := by exact_mod_cast hp.le
    exact ⟨hp,by unfold Graph.scanUpper; nlinarith only [mul_nonneg hr hc]⟩
  · ext e
    simp only [eligible,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,labels,G.priceOrder_mem,true_and]
    rfl

private def scanPrefix (h : ℚ) : ℕ → Machine
  | 0 => Machine.keepFrameContext.compose Machine.graphFreeMask
  | n+1 => ((scanPrefix h n).pairOutput (Machine.runScan h n)).compose (Machine.zipMasks Bool.or)

private theorem runs_scanPrefix (a : ScanInput) (h : ℚ) (hh : 0 < h) (n : ℕ) :
    ∃ R : ℕ → Edges a.G, (∀ j < n, a.G.scan a.D (a.G.scanLabels h a.D a.w j) (a.G.scanUpper h j) (R j)) ∧
      (scanPrefix h n).runs a.word (setWord (a.G.free ∪ (range n).biUnion R)) := by
  induction n with
  | zero =>
    have h := Machine.runs_graphFreeMask a.G []
    rw [List.append_nil] at h
    refine ⟨fun _ => ∅,by simp,?_⟩
    have hf := Machine.runs_keepFrameContext (graphWord a.G) (frameWord (a.G.arcsWord a.D) (wordBatch (a.w.map (moveItem a.G))))
    simpa only [scanPrefix,range_zero,biUnion_empty,union_empty,ScanInput.word] using Machine.runs_compose _ _ _ _ _ hf h
  | succ n ih =>
    obtain ⟨R,hR,hRun⟩ := ih
    obtain ⟨S,hS,hSrun⟩ := Machine.runs_runScan a h hh n
    let T (k : ℕ) : Edges a.G := if k = n then S else R k
    have hT : ∀ j < n+1, a.G.scan a.D (a.G.scanLabels h a.D a.w j) (a.G.scanUpper h j) (T j) := by
      intro j hj
      by_cases hj' : j = n
      · subst j
        simpa only [T,ite_true] using hS
      · simpa only [T,ite_eq_right hj'] using hR j (by omega)
    have he : a.G.free ∪ (range (n+1)).biUnion T = (a.G.free ∪ (range n).biUnion R) ∪ S := by
      rw [range_add_one,biUnion_insert,show T n = S by simp [T]]
      have hEq : (range n).biUnion T = (range n).biUnion R := by
        apply biUnion_congr rfl
        intro j hj
        exact ite_eq_right (mem_range.mp hj).ne
      rw [hEq]
      ac_rfl
    have hm := Machine.runs_zipMasks Bool.or (setWord (a.G.free ∪ (range n).biUnion R)) (setWord S) (by simp [setWord])
    rw [zipMasks_setWord Bool.or _ _ ((a.G.free ∪ (range n).biUnion R) ∪ S) (by simp [Bool.decide_or,Bool.or_assoc]),← he] at hm
    exact ⟨T,hT,Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hRun hSrun) hm⟩

def Machine.runScans (h : ℚ) : Machine := scanPrefix h (mSteps h+1)

theorem Machine.runs_runScans (a : ScanInput) (h : ℚ) (hh : 0 < h) :
    ∃ R : ℕ → Edges a.G, a.G.allScans h a.D a.w R ∧ (Machine.runScans h).runs a.word (setWord (a.G.extraLabels h R)) := by
  obtain ⟨R,hR,hMt⟩ := runs_scanPrefix a h hh (mSteps h+1)
  exact ⟨R,fun j hj => hR j (Nat.lt_succ_of_le hj),hMt⟩

end WeightedECSS
