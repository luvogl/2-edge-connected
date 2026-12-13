module

public import Solution.Ascending.GridScoring
import Solution.Machines.BitFolds
import Solution.Machines.Conditional
import Solution.Machines.IndexedBatches
import Solution.Machines.RationalComparison
import Solution.Machines.UnaryLookups
import Solution.Machines.UnaryArithmetic
import Solution.Machines.FrameOperations
import Solution.Machines.WordTransforms
import Solution.Machines.Composition
import Mathlib.Tactic

/-! Enumerate the finitely many price breakpoints. Positions outside the
phase interval emit the endpoint phase one. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

@[expose] def Graph.phaseCandidate (G : Graph) (d : Guide G) (e : E G) (i : ℕ) : ℚ :=
  let r := d e/G.phaseScale i
  if 1 ≤ r ∧ r < qGrid then r else 1

@[expose] def Graph.phaseCandidates (G : Graph) (d : Guide G) : List ℚ :=
  1 :: (List.finRange G.m).flatMap fun e => List.ofFn fun i : Fin (G.phaseBandCount+1) => G.phaseCandidate d e i.val

theorem Graph.phaseCandidates_mem (G : Graph) (d : Guide G) (b : ℚ) :
    b ∈ G.phaseCandidates d ↔ b ∈ G.phaseBreakpoints d G.phaseScales := by
  constructor
  · intro hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact mem_insert_self _ _
    · obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hb
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
      unfold Graph.phaseCandidate
      dsimp only
      split
      · rename_i h
        exact mem_insert_of_mem (mem_filter.mpr ⟨mem_image.mpr ⟨(e,G.phaseScale i.val),
          mem_product.mpr ⟨mem_univ _,mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,rfl⟩⟩,rfl⟩,h⟩)
      · exact mem_insert_self _ _
  · intro hb
    obtain ⟨hl,hu,h⟩ := G.phaseBreakpoints_mem hb
    rcases h with h | ⟨e,t,ht,hb⟩
    · rw [h]
      exact List.mem_cons_self
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e,List.mem_finRange e,?_⟩)
      refine List.mem_ofFn.mpr ⟨⟨i,mem_range.mp hi⟩,?_⟩
      simp only [Graph.phaseCandidate,← hb,ite_eq_left (show 1 ≤ b ∧ b < qGrid from ⟨hl,hu⟩)]

private theorem constant_runs (w out : Word) : (Machine.mapWord (fun _ => []) out).runs w out := by
  have hw : w.flatMap (fun _ => ([] : Word)) = [] := by simp
  simpa only [hw,List.nil_append] using Machine.runs_mapWord (fun _ => []) out w

private noncomputable def emitPhaseCandidate : Machine :=
  let d := ((Machine.frameField 1).pairOutput (Machine.frameField 8)).compose Machine.ratWordAt
  let r := (d.pairOutput (Machine.gridScaleAt 0)).compose Machine.divideRat
  let c₁ := Machine.mapWord (fun _ => []) (ratWord 1)
  let cQ := Machine.mapWord (fun _ => []) (ratWord qGrid)
  let belowOne := (r.concatOutput c₁).compose Machine.lessRat
  let belowQ := (r.concatOutput cQ).compose Machine.lessRat
  let ok := ((belowOne.compose (Machine.mapWord (fun b => [!b]) [])).concatOutput belowQ).compose Machine.allBits
  (ok.chooseQuery r c₁).compose Machine.frameEntry

private theorem runs_emitPhaseCandidate (G : Graph) (g d : Guide G) (e : E G) (i : ℕ) :
    emitPhaseCandidate.runs (frameWord (List.replicate i true) (frameWord (List.replicate e.val true) (gridData G g d)))
      (batchEntryWord (ratWord (G.phaseCandidate d e i))) := by
  let fields := List.replicate i true :: List.replicate e.val true :: gridDataFields G g d
  let w := frameFields fields
  let r := d e / G.phaseScale i
  have hE : (Machine.frameField 1).runs w (List.replicate e.val true) :=
    Machine.runs_frameField fields [] 1 (by simp [fields])
  have hd : (Machine.frameField 8).runs w (guideWord d) := Machine.runs_frameField fields [] 8 (by simp [fields,gridDataFields])
  have hAt := Machine.runs_ratWordAt (List.ofFn d) [] e.val (by simp)
  simp only [← guideWord_flatMap,List.append_nil,List.getElem_ofFn,Fin.eta] at hAt
  have hv := Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hE hd) hAt
  have hs := Machine.runs_gridScaleAt G g d (List.replicate e.val true) i 0
  simp only [Nat.add_zero] at hs
  have hrat := Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hv hs)
    (Machine.runs_divideRat (d e) (G.phaseScale i) (G.phaseScale_pos i).ne')
  have hconst₁ := constant_runs w (ratWord 1)
  have hconstQ := constant_runs w (ratWord qGrid)
  have ht₁ := Machine.runs_compose _ _ w _ _ (Machine.runs_concatOutput _ _ w _ _ hrat hconst₁) (Machine.runs_lessRat r 1)
  have htQ := Machine.runs_compose _ _ w _ _ (Machine.runs_concatOutput _ _ w _ _ hrat hconstQ) (Machine.runs_lessRat r qGrid)
  have ht₁' := Machine.runs_mapWord (fun b => [!b]) [] [decide (r < 1)]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at ht₁'
  have hge : (!decide (r < 1)) = decide (1 ≤ r) := by by_cases h : r < 1 <;> simp [h,le_of_not_gt]
  rw [hge] at ht₁'
  have hbits := Machine.runs_concatOutput _ _ w _ _ (Machine.runs_compose _ _ w _ _ ht₁ ht₁') htQ
  have hall := Machine.runs_allBits [decide (1 ≤ r), decide (r < qGrid)]
  simp only [List.all_cons,List.all_nil,Bool.and_true,id_eq] at hall
  have he : (decide (1 ≤ r) && decide (r < qGrid)) = decide (1 ≤ r ∧ r < qGrid) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
  rw [he] at hall
  have htest := Machine.runs_compose _ _ w _ _ hbits hall
  apply Machine.runs_compose _ _ w (ratWord (G.phaseCandidate d e i)) _ _
    (by simpa only [batchEntryWord,frameWord,List.append_nil] using
      Machine.runs_frameEntry (ratWord (G.phaseCandidate d e i)))
  have hout : G.phaseCandidate d e i = (if 1 ≤ r ∧ r < qGrid then r else 1) := rfl
  apply Machine.runs_chooseQuery _ _ _ htest
  · intro h
    rw [hout,ite_eq_left (of_decide_eq_true h)]
    exact hrat
  · intro h
    rw [hout,ite_eq_right (of_decide_eq_false h)]
    exact hconst₁

private noncomputable def candidatesAtLabel : Machine :=
  let count := (Machine.frameField 2).compose (Machine.unaryLengthAffine 1 1)
  (count.pairOutput Machine.identityWord).compose (Machine.indexedBatch emitPhaseCandidate)

private theorem runs_candidatesAtLabel (G : Graph) (g d : Guide G) (e : E G) :
    candidatesAtLabel.runs (frameWord (List.replicate e.val true) (gridData G g d))
      (wordBatch ((List.ofFn fun i : Fin (G.phaseBandCount+1) => G.phaseCandidate d e i.val).map ratWord)) := by
  let fields := List.replicate e.val true :: gridDataFields G g d
  let w := frameFields fields
  have hcount : (Machine.frameField 2).runs w (List.replicate G.phaseBandCount true) :=
    Machine.runs_frameField fields [] 2 (by simp [fields,gridDataFields])
  have hlen := Machine.runs_unaryLengthAffine 1 1 (List.replicate G.phaseBandCount true)
  simp only [List.length_replicate,mul_one] at hlen
  have hu := Machine.runs_compose _ _ w _ _ hcount hlen
  have h := Machine.runs_indexedBatch emitPhaseCandidate (G.phaseBandCount+1) w
    (fun i => batchEntryWord (ratWord (G.phaseCandidate d e i.val)))
    (fun i => runs_emitPhaseCandidate G g d e i.val)
  simpa only [candidatesAtLabel,wordBatch,List.map_ofFn,List.flatMap_def,Function.comp_def,w,fields,
    gridData,frameFields,List.foldr_cons] using
    Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hu (Machine.runs_identityWord w)) h

noncomputable def Machine.gridCandidates : Machine :=
  let entries := ((Machine.frameField 0).pairOutput Machine.identityWord).compose (Machine.indexedBatch candidatesAtLabel)
  (Machine.mapWord (fun _ => []) (wordBatch [ratWord 1])).concatOutput entries

private theorem batches_of_rows {α : Type} (xs : List α) (row : α → List ℚ) :
    (xs.map (fun e => wordBatch ((row e).map ratWord))).flatten = wordBatch ((xs.flatMap row).map ratWord) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.flatten_cons,List.flatMap_cons,List.map_append,wordBatch,
      List.flatMap_append] at *; rw [ih]

theorem Machine.runs_gridCandidates (G : Graph) (g d : Guide G) :
    Machine.gridCandidates.runs (gridData G g d) (wordBatch ((G.phaseCandidates d).map ratWord)) := by
  let w := gridData G g d
  let entries (e : E G) := List.ofFn fun i : Fin (G.phaseBandCount+1) => G.phaseCandidate d e i.val
  have hcount : (Machine.frameField 0).runs w (List.replicate G.m true) :=
    Machine.runs_frameField (gridDataFields G g d) [] 0 (by simp [gridDataFields])
  have hb := Machine.runs_indexedBatch candidatesAtLabel G.m w
    (fun e => wordBatch ((entries e).map ratWord)) (runs_candidatesAtLabel G g d)
  have h := Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hcount (Machine.runs_identityWord w)) hb
  have he : (List.ofFn (fun e => wordBatch ((entries e).map ratWord))).flatten =
      wordBatch (((List.finRange G.m).flatMap entries).map ratWord) := by
    rw [show (List.ofFn (fun e => wordBatch ((entries e).map ratWord))) =
      (List.finRange G.m).map (fun e => wordBatch ((entries e).map ratWord)) by
        simp only [← List.ofFn_id,List.map_ofFn,Function.comp_def,id_eq]]
    exact batches_of_rows _ entries
  rw [he] at h
  have hr := Machine.runs_concatOutput _ _ w _ _ (constant_runs w (wordBatch [ratWord 1])) h
  have hout : wordBatch [ratWord 1] ++ wordBatch (((List.finRange G.m).flatMap entries).map ratWord) =
      wordBatch ((G.phaseCandidates d).map ratWord) := by
    simp only [Graph.phaseCandidates,entries,wordBatch,List.map_cons,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [hout] at hr
  exact hr

end WeightedECSS
