module

public import Solution.Machines.MaskRadixSort
public import Solution.Machines.RecordProducts
import Solution.Machines.Composition
import Solution.Machines.BitQueries
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedBatches
import Solution.Machines.UnaryLookups
import all Solution.Machines.WordFolds
import Solution.Machines.WordTransforms

/-! Run one stable partition per mask bit, starting with the last bit. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

private noncomputable def keepSortBit (one : Bool) : Machine :=
  let mask := Machine.keepFrameContext
  let index := Machine.takeFramePayload
  let flip := mask.compose (Machine.reverseAppend [])
  let bit := (index.pairOutput flip).compose Machine.bitAt
  let test := if one then bit else bit.negateBit
  test.runWhen (mask.compose Machine.frameEntry)

private lemma runs_keepSortBit (one : Bool) (i : ℕ) (w : Word) (hi : i < w.length) :
    (keepSortBit one).runs (frameWord w (List.replicate i true))
      (if maskSortBit i w = one then batchEntryWord w else []) := by
  let pos := List.replicate i true
  let input := frameWord w pos
  have hm := Machine.runs_keepFrameContext w pos
  have hi' : i < w.reverse.length := by simpa only [List.length_reverse] using hi
  have hr := Machine.runs_reverseAppend [] w
  simp only [List.append_nil] at hr
  have hb := Machine.runs_bitAt w.reverse i hi'
  rw [show w.reverse[i] = maskSortBit i w by simp only [maskSortBit,List.getElem?_eq_getElem hi',Option.getD_some]] at hb
  have hBit := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _
    (Machine.runs_takeFramePayload w pos) (Machine.runs_compose _ _ _ _ _ hm hr)) hb
  have hOut := Machine.runs_compose _ _ _ _ _ hm (Machine.runs_frameEntry w)
  cases one
  · simpa only [keepSortBit,Bool.false_eq_true,ite_false,Bool.not_eq_true',frameWord,batchEntryWord,List.append_nil,input,pos] using
      Machine.runs_runWhen _ _ (Machine.runs_negateBit _ hBit) (fun _ => hOut)
  · simpa only [keepSortBit,ite_true,frameWord,batchEntryWord,List.append_nil,input,pos] using
      Machine.runs_runWhen _ _ hBit (fun _ => hOut)

private noncomputable def maskSortTick : Machine :=
  Machine.swapFrame.compose ((Machine.mapSharedRecords (keepSortBit false)).concatOutput
    (Machine.mapSharedRecords (keepSortBit true)))

private lemma runs_maskSortTick (i : ℕ) (xs : List Word) (hWidth : ∀ w ∈ xs, i < w.length) :
    maskSortTick.runs (frameWord (wordBatch xs) (List.replicate i true)) (wordBatch (maskSortPass i xs)) := by
  have hs (one : Bool) :
      (Machine.mapSharedRecords (keepSortBit one)).runs (frameWord (List.replicate i true) (wordBatch xs))
        (wordBatch (xs.filter (fun w => maskSortBit i w == one))) := by
    have h := Machine.runs_mapSharedRecords _ (List.replicate i true) xs id
      (fun w => if maskSortBit i w = one then batchEntryWord w else []) (fun w hw => runs_keepSortBit one i w (hWidth w hw))
    have he (ys : List Word) : ys.flatMap (fun w => if maskSortBit i w = one then batchEntryWord w else []) =
        wordBatch (ys.filter (fun w => maskSortBit i w == one)) := by
      induction ys with
      | nil => rfl
      | cons w ys ih => by_cases hw : maskSortBit i w = one <;> simp [hw,ih,wordBatch]
    simpa only [List.map_id,he] using h
  have h0 := hs false
  have h1 := hs true
  have hOut := Machine.runs_concatOutput _ _ _ _ _ h0 h1
  have hEq : wordBatch (maskSortPass i xs) =
      wordBatch (xs.filter (fun w => maskSortBit i w == false)) ++ wordBatch (xs.filter (fun w => maskSortBit i w == true)) := by
    simp [maskSortPass,wordBatch]
  rw [hEq]
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_swapFrame (wordBatch xs) _) hOut

private noncomputable def maskSortJobs : Machine :=
  (Machine.keepFrameContext.pairOutput (Machine.constantWord [])).compose
    (Machine.indexedBatch (Machine.keepFrameContext.compose Machine.frameEntry))

private lemma runs_maskSortJobs (n : ℕ) (input : Word) :
    maskSortJobs.runs (frameWord (List.replicate n true) input)
      (wordBatch (List.ofFn fun i : Fin n => List.replicate i.val true)) := by
  let w := frameWord (List.replicate n true) input
  have hStart := Machine.runs_pairOutput _ _ w _ _ (Machine.runs_keepFrameContext _ _) (Machine.runs_constantWord _ [])
  have hBatch := Machine.runs_indexedBatch _ n [] (fun i => batchEntryWord (List.replicate i.val true)) (fun i =>
    Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext _ _) (by
      simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry (List.replicate i.val true)))
  simpa only [maskSortJobs,wordBatch,List.flatMap_def,List.map_ofFn,Function.comp_def] using
    Machine.runs_compose _ _ _ _ _ hStart hBatch

noncomputable def Machine.sortMasks : Machine :=
  (Machine.takeFramePayload.pairOutput maskSortJobs).compose (Machine.foldWords maskSortTick)

theorem Machine.runs_sortMasks (width : ℕ) (xs : List Word) (hw : ∀ w ∈ xs, w.length = width) :
    Machine.sortMasks.runs (frameWord (List.replicate width true) (wordBatch xs))
      (wordBatch (maskSortSteps width xs)) := by
  have hLength {ys zs : List Word} (h : ys.Perm zs) : (wordBatch ys).length = (wordBatch zs).length := by
    have hf := h.flatMap (f := batchEntryWord) (g := batchEntryWord) (fun _ _ => List.Perm.refl _)
    exact hf.length_eq
  have hTrace (i k : ℕ) (hik : i+k ≤ width) :
      NonincreasingWordFold maskSortTick (wordBatch (maskSortSteps i xs))
        (List.ofFn fun j : Fin k => List.replicate (i+j.val) true) (wordBatch (maskSortSteps (i+k) xs)) := by
    induction k generalizing i with
    | zero => exact .nil _
    | succ k ih =>
      rw [List.ofFn_succ,Fin.val_zero,add_zero,show i+(k+1) = (i+1)+k by omega]
      refine .cons (next := wordBatch (maskSortSteps (i+1) xs))
        (runs_maskSortTick i (maskSortSteps i xs) (fun w h => by
          rw [hw w ((maskSortSteps_perm i xs).mem_iff.mp h)]
          omega)) ?_ ?_
      · exact (hLength (maskSortPass_perm _ _)).le
      · have he : (fun j : Fin k => List.replicate (i+j.succ.val) true) =
            (fun j => List.replicate ((i+1)+j.val) true) := by funext j; congr 1; simp only [Fin.val_succ]; omega
        rw [he]
        exact ih (i+1) (by omega)
  have hRun := Machine.runs_foldWords_nonincreasing maskSortTick _ _ _ (hTrace 0 width (by simp))
  simp only [zero_add,maskSortSteps] at hRun
  exact Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_takeFramePayload _ _) (runs_maskSortJobs width (wordBatch xs))) hRun

end BoundedWeights
