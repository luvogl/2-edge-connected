module

public import Solution.Machines.Framing
import Solution.Machines.Composition
import Solution.Machines.CountedWords
import Solution.Machines.FrameOperations
import Solution.Machines.UnaryArithmetic

/-! Look up a record in an unframed table of equal-width words. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

noncomputable def Machine.fixedRecordAt : Machine :=
  let i := Machine.keepFrameContext
  let rest := Machine.takeFramePayload
  let width := rest.compose Machine.keepFrameContext
  let dataWord := rest.compose Machine.takeFramePayload
  let offset := (i.pairOutput width).compose Machine.repeatWord
  let suffix := (offset.pairOutput dataWord).compose Machine.dropCountedPrefix
  (width.pairOutput suffix).compose Machine.takeCountedPrefix

theorem Machine.runs_fixedRecordAt (xs : List Word) (i width : ℕ) (hi : i < xs.length)
    (hWidth : ∀ w ∈ xs, w.length = width) :
    Machine.fixedRecordAt.runs
      (frameWord (List.replicate i true) (frameWord (List.replicate width true) xs.flatten)) xs[i] := by
  let front := (xs.take i).flatten
  let suffix := (xs.drop (i+1)).flatten
  let idx := List.replicate i true
  let size := List.replicate width true
  let dataWord := frameWord size xs.flatten
  let input := frameWord idx dataWord
  have hSplit : xs.flatten = front ++ (xs[i] ++ suffix) := by
    nth_rw 1 [← List.take_append_drop i xs]
    rw [List.flatten_append,List.drop_eq_getElem_cons hi,List.flatten_cons]
  have hPrefix : front.length = i*width := by
    have he : (xs.take i).map List.length = List.replicate i width := by
      apply List.ext_getElem
      · simp [min_eq_left hi.le]
      · intro j hj hk
        rw [List.getElem_map,List.getElem_replicate]
        exact hWidth _ (List.mem_of_mem_take (List.getElem_mem _))
    simp only [front,List.length_flatten,he,List.sum_replicate,Nat.nsmul_eq_mul]
  have hRepeated (k : ℕ) : (List.replicate k size).flatten = List.replicate (k*width) true := by
    induction k with
    | zero => simp
    | succ k ih => rw [List.replicate_succ,List.flatten_cons,ih,Nat.succ_mul,Nat.add_comm,List.replicate_add]
  have hI := Machine.runs_keepFrameContext idx dataWord
  have hRest := Machine.runs_takeFramePayload idx dataWord
  have hSize := Machine.runs_compose _ _ _ _ _ hRest (Machine.runs_keepFrameContext size xs.flatten)
  have hData := Machine.runs_compose _ _ _ _ _ hRest (Machine.runs_takeFramePayload size xs.flatten)
  have hTimes := Machine.runs_repeatWord i size
  rw [hRepeated i,← hPrefix] at hTimes
  have hOffset := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hI hSize) hTimes
  have hDrop := Machine.runs_dropCountedPrefix front (xs[i] ++ suffix)
  rw [← hSplit] at hDrop
  have hSuffix := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hOffset hData) hDrop
  have hX := hWidth xs[i] (List.getElem_mem _)
  have hTake := Machine.runs_takeCountedPrefix xs[i] suffix
  rw [hX] at hTake
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hSize hSuffix) hTake

end BoundedWeights
