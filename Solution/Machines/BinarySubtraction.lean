module

public import Solution.Machines.BinaryPairs
import Solution.Machines.BinaryFields
import Solution.Machines.Composition
import Solution.Machines.WordTransforms

/-! Subtract binary natural numbers of a common width using a carry scan.

Adapted from `forest-augmentation/Solution/Machines/BinarySubtraction.lean` at revision `ff10561`.
-/

public section
set_option autoImplicit false

namespace BoundedWeights

private noncomputable def prependWord (s : Word) : Machine :=
  (Machine.reverseAppend s.reverse).compose (Machine.reverseAppend [])

private lemma runs_prependWord (s w : Word) : (prependWord s).runs w (s ++ w) := by
  have h := Machine.runs_reverseAppend s.reverse w
  have h' := Machine.runs_reverseAppend [] (w.reverse ++ s.reverse)
  rw [List.reverse_append,List.reverse_reverse,List.reverse_reverse,List.append_nil] at h'
  exact Machine.runs_compose _ _ _ _ _ h h'

private theorem binary_word_complement_value (bits : Word) :
    binaryValue bits + binaryValue (bits.map Bool.not) + 1 = 2 ^ bits.length := by
  induction bits with
  | nil => decide
  | cons bit tail ih =>
    simp only [List.map_cons, binaryValue_cons, List.length_cons, pow_succ']
    cases bit <;> simp only [Bool.not_false, Bool.not_true, Bool.toNat_false, Bool.toNat_true, Nat.add_zero] <;> omega

private def binaryCarrySum (pairs : List (Bool × Bool)) : Word :=
  (multiplyBitPairs true true true pairs).map Prod.fst

private noncomputable def binaryCarryAdditionMachine : Machine :=
  let prepare := prependWord [true, true, true]
  let add := Machine.compose prepare (binaryPairMachine false)
  Machine.compose (Machine.compose add (binaryPairMachine true)) Machine.dropBit

private theorem binary_carry_sum_length (pairs : List (Bool × Bool)) :
    (binaryCarrySum pairs).length = pairs.length := by
  simp only [binaryCarrySum, List.length_map, multiply_bit_pairs_length]

private theorem binary_carry_addition_machine_computes (pairs : List (Bool × Bool)) :
    binaryCarryAdditionMachine.runs (binaryPairWord pairs) (binaryCarrySum pairs) := by
  let augmented := (true, true) :: pairs
  have hPrep := runs_prependWord [true, true, true] (binaryPairWord pairs)
  have hAdd := Machine.runs_compose _ _ _ _ _ hPrep (binary_pair_machine_computes false true augmented)
  have hDigits := Machine.runs_compose _ _ _ _ _ hAdd
    (extract_binary_pairs_computes (multiplyBitPairs true false false augmented))
  have hDrop : Machine.dropBit.runs
      ((multiplyBitPairs true false false augmented).map Prod.fst) (binaryCarrySum pairs) :=
    Machine.runs_dropBit false (binaryCarrySum pairs)
  exact Machine.runs_compose _ _ _ _ _ hDigits hDrop

private theorem binary_carry_sum_subtraction_value (pairs : List (Bool × Bool)) (b : Word)
    (hb : pairs.map Prod.snd = b.map Bool.not)
    (hLe : binaryValue b ≤ binaryValue (pairs.map Prod.fst)) :
    binaryValue (binaryCarrySum pairs) = binaryValue (pairs.map Prod.fst) - binaryValue b := by
  obtain ⟨carry, _, hAdd, _⟩ := multiply_bit_pairs_values true true true pairs
  have hSize := congrArg List.length hb
  simp only [List.length_map] at hSize
  have hComp := binary_word_complement_value b
  rw [← hSize, ← hb] at hComp
  have hlt := binary_word_value_lt_pow (binaryCarrySum pairs)
  rw [binary_carry_sum_length] at hlt
  change binaryValue (binaryCarrySum pairs) + 2 ^ pairs.length * carry.toNat =
    binaryValue (pairs.map Prod.fst) + binaryValue (pairs.map Prod.snd) + 1 at hAdd
  cases carry <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at hAdd <;>
    omega

/-- Subtract words of the same width, discarding the final borrow. -/
noncomputable def Machine.subtractBinary : Machine := (Machine.pairBinary true).compose binaryCarryAdditionMachine

theorem Machine.runs_subtractBinary (a b : Word) (h : a.length = b.length) :
    ∃ out : Word, out.length = a.length ∧
      (binaryValue b ≤ binaryValue a → binaryValue out = binaryValue a - binaryValue b) ∧
      Machine.subtractBinary.runs (frameWord a b) out := by
  let pairs := a.zip (b.map Bool.not)
  have hLen : a.length = (b.map Bool.not).length := by simpa only [List.length_map] using h
  have ha : pairs.map Prod.fst = a := by simp [pairs,List.map_fst_zip,hLen]
  have hb : pairs.map Prod.snd = b.map Bool.not := by simp [pairs,List.map_snd_zip,hLen]
  refine ⟨binaryCarrySum pairs,?_,?_,Machine.runs_compose _ _ _ _ _ (Machine.runs_pairBinary true a b h)
    (binary_carry_addition_machine_computes pairs)⟩
  · simp only [binary_carry_sum_length,pairs,List.length_zip,List.length_map,h,min_self]
  · intro he
    have ht : binaryValue b ≤ binaryValue (pairs.map Prod.fst) := ha.symm ▸ he
    simpa only [ha] using binary_carry_sum_subtraction_value pairs b hb ht

end BoundedWeights
