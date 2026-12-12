module

public import Solution.Machines.IndexedBatches
import Solution.Machines.BitQueries
import Solution.Machines.BinaryCanonical
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.FlagCounts
import Solution.Machines.FrameOperations
import Solution.Machines.NaturalComparison
import Solution.Machines.UnaryArithmetic
import Solution.Machines.UnaryLookups

/-! Unary lengths bounded by the size of the input, with binary comparisons. -/

public section
set_option autoImplicit false

namespace BoundedWeights

noncomputable def Machine.unaryToNat : Machine := Machine.countFlags

theorem Machine.runs_unaryToNat (n : ℕ) :
    Machine.unaryToNat.runs (List.replicate n true) (natWord n) := by
  simpa only [Machine.unaryToNat,List.countP_replicate,id_eq,ite_true] using Machine.runs_countFlags (List.replicate n true)

noncomputable def Machine.wordLength : Machine := Machine.unaryLengthAffine 1 0

theorem Machine.runs_wordLength (w : Word) :
    Machine.wordLength.runs w (List.replicate w.length true) := by
  simpa only [Machine.wordLength,Nat.mul_one,Nat.add_zero] using Machine.runs_unaryLengthAffine 1 0 w

private noncomputable def belowBound (stride : ℕ) : Machine :=
  let index := (Machine.keepFrameContext.compose (Machine.unaryLengthAffine stride 0)).compose Machine.unaryToNat
  ((index.pairOutput Machine.takeFramePayload).compose Machine.lessNat).runWhen (Machine.constantWord [true])

private lemma runs_belowBound (stride j bound : ℕ) :
    (belowBound stride).runs (frameWord (List.replicate j true) (natWord bound))
      (if j*stride < bound then [true] else []) := by
  let i := List.replicate j true
  let b := natWord bound
  let w := frameWord i b
  have hSize := Machine.runs_unaryLengthAffine stride 0 i
  simp only [i,List.length_replicate,Nat.add_zero] at hSize
  have hIndex := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext i b) hSize
  have hRank := Machine.runs_compose _ _ _ _ _ hIndex (Machine.runs_unaryToNat (j*stride))
  have hArgs := Machine.runs_pairOutput _ _ w _ _ hRank (Machine.runs_takeFramePayload i b)
  have test := Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_lessNat (j*stride) bound)
  have output := Machine.runs_runWhen _ _ test (fun _ => Machine.runs_constantWord w [true])
  simpa only [belowBound,decide_eq_true_eq] using output

private lemma flags_below (n a : ℕ) (ha : a ≤ n) :
    (List.ofFn fun i : Fin n => if i.val < a then [true] else []).flatten = List.replicate a true := by
  induction n generalizing a with
  | zero => have : a = 0 := by omega
            subst a
            rfl
  | succ n ih =>
    cases a with
    | zero => simp
    | succ a =>
      simp only [List.ofFn_succ,Fin.val_zero,Nat.zero_lt_succ,ite_true,Fin.val_succ,Nat.succ_lt_succ_iff,
        List.flatten_cons, ih a (by omega),List.replicate_succ,List.singleton_append]

/-- Write a unary counter by retaining the indices whose stride-multiple is below a binary bound. -/
noncomputable def Machine.unaryBelow (stride : ℕ) : Machine := Machine.indexedBatch (belowBound stride)

theorem Machine.runs_unaryBelow (stride bound count a : ℕ) (ha : a ≤ count)
    (h : ∀ i : Fin count, i.val * stride < bound ↔ i.val < a) :
    (Machine.unaryBelow stride).runs
      (frameWord (List.replicate count true) (natWord bound)) (List.replicate a true) := by
  have hr := Machine.runs_indexedBatch (belowBound stride) count (natWord bound) _
    (fun i => runs_belowBound stride i.val bound)
  simpa only [Machine.unaryBelow,h,flags_below count a ha] using hr

end BoundedWeights
