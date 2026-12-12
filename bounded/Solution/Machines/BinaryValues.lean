module

public import Model
import all Solution.Machines.BoundedIndices

/-! Interpret little-endian binary words as naturals.

Adapted from `forest-augmentation/Solution/Machines/BinaryArithmetic.lean` at revision `ff10561`.
-/

public section
set_option autoImplicit false

namespace BoundedWeights

open Function Turing

@[expose] def binaryValue : Word → ℕ
  | [] => 0
  | b :: w => 2 * binaryValue w + b.toNat

lemma binaryValue_cons (b : Bool) (w : Word) :
    binaryValue (b :: w) = 2 * binaryValue w + b.toNat := rfl

private lemma binaryValue_eq_fold (bits : Word) :
    binaryValue bits = bits.foldr (fun bit acc => binaryIndexStep acc bit) 0 := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp only [binaryValue_cons,List.foldr_cons,binaryIndexStep,ih]

theorem binaryValue_encode (n : ℕ) : binaryValue (Computability.encodeNat n) = n := by
  rw [binaryValue_eq_fold,← List.foldl_reverse]
  exact binary_index_fold_nat n

end BoundedWeights
