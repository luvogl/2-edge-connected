module

public import Solution.Ascending.ResetInput
import Solution.Optimization.RationalArithmetic
import Solution.Machines.BitFolds
import Solution.Machines.Conditional
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedBatches
import Solution.Machines.RationalComparison
import Solution.Machines.UnaryArithmetic
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Read a guide below a rational threshold and sum the entries selected
by a fixed-length label mask. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace WeightedECSS
open Graph

private noncomputable def thresholdBit : Machine :=
  let first := Machine.keepFrameContext
  let rest := Machine.takeFramePayload
  let value := (first.pairOutput (rest.compose rest)).compose Machine.ratWordAt
  let threshold := rest.compose first
  (threshold.concatOutput value).compose (Machine.lessRat.compose (Machine.mapWord (fun b => [!b]) []))

private theorem runs_thresholdBit {G : Graph} (d : Guide G) (q : ℚ) (e : E G) :
    thresholdBit.runs (frameWord (List.replicate e.val true) (frameWord (ratWord q) (guideWord d)))
      [decide (d e ≤ q)] := by
  let i := List.replicate e.val true
  let c := frameWord (ratWord q) (guideWord d)
  let w := frameWord i c
  have h₀ := Machine.runs_takeFramePayload i c
  have hI := Machine.runs_keepFrameContext i c
  have hD := Machine.runs_compose _ _ w _ _ h₀ (Machine.runs_takeFramePayload (ratWord q) (guideWord d))
  have hq := Machine.runs_compose _ _ w _ _ h₀ (Machine.runs_keepFrameContext (ratWord q) (guideWord d))
  have hAt := Machine.runs_ratWordAt (List.ofFn d) [] e.val (by simp)
  simp only [← guideWord_flatMap,List.append_nil,List.getElem_ofFn] at hAt
  have hval := Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hI hD) hAt
  have hc := Machine.runs_lessRat q (d e)
  have hn := Machine.runs_mapWord (fun b => [!b]) [] [decide (q < d e)]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at hn
  have he : (!decide (q < d e)) = decide (d e ≤ q) := by by_cases h : q < d e <;> simp [h,le_of_not_gt]
  rw [he] at hn
  exact Machine.runs_compose _ _ w _ _ (Machine.runs_concatOutput _ _ w _ _ hq hval)
    (Machine.runs_compose _ _ _ _ _ hc hn)

noncomputable def Machine.guideThresholdMask : Machine := Machine.indexedBatch thresholdBit

theorem Machine.runs_guideThresholdMask {G : Graph} (d : Guide G) (q : ℚ) :
    Machine.guideThresholdMask.runs (frameWord (List.replicate G.m true) (frameWord (ratWord q) (guideWord d)))
      (setWord ((univ : Edges G).filter (fun e => d e ≤ q))) := by
  have h := Machine.runs_indexedBatch thresholdBit G.m (frameWord (ratWord q) (guideWord d))
    (fun e => [decide (d e ≤ q)]) (runs_thresholdBit d q)
  rw [flatten_ofFn_singleton] at h
  have he : (List.ofFn fun e : E G => decide (d e ≤ q)) = setWord ((univ : Edges G).filter (fun e => d e ≤ q)) := by
    simp only [setWord,mem_filter,mem_univ,true_and]
  rwa [he] at h

private noncomputable def selectGuideEntry : Machine :=
  let first := Machine.keepFrameContext
  let rest := Machine.takeFramePayload
  let mask := rest.compose first
  let guide := rest.compose rest
  let value := (first.pairOutput guide).compose Machine.ratWordAt
  let test := (first.pairOutput mask).compose Machine.bitAt
  let zero := Machine.mapWord (fun _ => []) (ratWord 0)
  (test.chooseQuery value zero).compose Machine.frameEntry

private theorem runs_selectGuideEntry {G : Graph} (g : Guide G) (A : Edges G) (e : E G) :
    selectGuideEntry.runs (frameWord (List.replicate e.val true) (frameWord (setWord A) (guideWord g)))
      (batchEntryWord (ratWord (if e ∈ A then g e else 0))) := by
  let i := List.replicate e.val true
  let c := frameWord (setWord A) (guideWord g)
  let w := frameWord i c
  have h₀ := Machine.runs_takeFramePayload i c
  have hi := Machine.runs_keepFrameContext i c
  have hm := Machine.runs_compose _ _ w _ _ h₀ (Machine.runs_keepFrameContext (setWord A) (guideWord g))
  have hg := Machine.runs_compose _ _ w _ _ h₀ (Machine.runs_takeFramePayload (setWord A) (guideWord g))
  have he : e.val < (setWord A).length := by simp [setWord]
  have hbit := Machine.runs_bitAt (setWord A) e.val he
  have hval := Machine.runs_ratWordAt (List.ofFn g) [] e.val (by simp)
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hbit
  simp only [← guideWord_flatMap,List.append_nil,List.getElem_ofFn,Fin.eta] at hval
  have htest := Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hi hm) hbit
  have hread := Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hi hg) hval
  have hzero := Machine.runs_mapWord (fun _ => []) (ratWord 0) w
  have hz : w.flatMap (fun _ => ([] : Word)) = [] := by simp
  rw [hz,List.nil_append] at hzero
  apply Machine.runs_compose _ _ w (ratWord (if e ∈ A then g e else 0)) _ _
    (by simpa only [batchEntryWord,frameWord,List.append_nil] using
      Machine.runs_frameEntry (ratWord (if e ∈ A then g e else 0)))
  exact Machine.runs_chooseQuery _ _ _ htest
    (fun h => by simpa only [ite_eq_left (of_decide_eq_true h)] using hread)
    (fun h => by simpa only [ite_eq_right (of_decide_eq_false h)] using hzero)

noncomputable def Machine.maskedGuideSum : Machine :=
  let count := Machine.keepFrameContext.compose (Machine.unaryLengthAffine 1 0)
  (count.pairOutput Machine.identityWord).compose ((Machine.indexedBatch selectGuideEntry).compose Machine.sumRat)

theorem Machine.runs_maskedGuideSum {G : Graph} (g : Guide G) (A : Edges G) :
    Machine.maskedGuideSum.runs (frameWord (setWord A) (guideWord g)) (ratWord (G.cost g A)) := by
  let c := frameWord (setWord A) (guideWord g)
  let v (e : E G) := if e ∈ A then g e else 0
  let rows := List.ofFn v
  have hw : (setWord A).length = G.m := by simp [setWord]
  have hm := Machine.runs_unaryLengthAffine 1 0 (setWord A)
  simp only [hw,mul_one,add_zero] at hm
  have hcount := Machine.runs_compose _ _ c _ _ (Machine.runs_keepFrameContext (setWord A) (guideWord g)) hm
  have hparams := Machine.runs_pairOutput _ _ c _ _ hcount (Machine.runs_identityWord c)
  have h := Machine.runs_indexedBatch selectGuideEntry G.m c (fun e => batchEntryWord (ratWord (v e)))
    (runs_selectGuideEntry g A)
  have he : (List.ofFn (fun e => batchEntryWord (ratWord (v e)))).flatten = wordBatch (rows.map ratWord) := by
    simp only [wordBatch,rows,List.map_ofFn,List.flatMap_def,Function.comp_def]
  rw [he] at h
  have hs := Machine.runs_sumRat rows
  have hsum : rows.sum = G.cost g A := by
    rw [show rows = List.ofFn v from rfl,List.sum_ofFn,Graph.cost]
    simp only [v,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [hsum] at hs
  exact Machine.runs_compose _ _ c _ _ hparams (Machine.runs_compose _ _ _ _ _ h hs)

end WeightedECSS
