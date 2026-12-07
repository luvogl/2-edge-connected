module

public import Solution.Optimization.ExactLP.Machines.BinaryAddition
import all Solution.Optimization.ExactLP.Machines.BinaryAddition
import Solution.Optimization.ExactLP.Imports

/-! # Binary subtraction through a two's-complement addition -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private theorem binary_word_complement_value (bits : Word) :
    binaryWordValue bits + binaryWordValue (bits.map Bool.not) + 1 = 2 ^ bits.length := by
  induction bits with
  | nil => decide
  | cons bit tail ih =>
    simp only [List.map_cons, binary_word_value_cons, List.length_cons, pow_succ']
    cases bit <;> simp only [Bool.not_false, Bool.not_true, Bool.toNat_false, Bool.toNat_true, Nat.add_zero] <;> omega

private def binaryCarrySum (pairs : List (Bool × Bool)) : Word :=
  (multiplyBitPairs true true true pairs).map Prod.fst

private noncomputable def binaryCarryAdditionMachine : PolyMachine :=
  let prepare := addWordPrefixMachine [true, true, true]
  let add := composePolyMachines prepare (binaryPairMachine false)
  composePolyMachines (composePolyMachines add (binaryPairMachine true)) dropHeadMachine

private theorem binary_carry_sum_length (pairs : List (Bool × Bool)) :
    (binaryCarrySum pairs).length = pairs.length := by
  simp only [binaryCarrySum, List.length_map, multiply_bit_pairs_length]

private theorem binary_carry_addition_machine_computes (pairs : List (Bool × Bool)) :
    binaryCarryAdditionMachine.computes (binaryPairWord pairs) (binaryCarrySum pairs) := by
  let augmented := (true, true) :: pairs
  have hPrep := add_word_prefix_machine_computes [true, true, true] (binaryPairWord pairs)
  have hAdd := compose_poly_machines_computes _ _ _ _ _ hPrep (binary_pair_machine_computes false true augmented)
  have hDigits := compose_poly_machines_computes _ _ _ _ _ hAdd
    (extract_binary_pairs_computes (multiplyBitPairs true false false augmented))
  have hDrop : dropHeadMachine.computes
      ((multiplyBitPairs true false false augmented).map Prod.fst) (binaryCarrySum pairs) :=
    drop_head_machine_computes (false :: binaryCarrySum pairs)
  exact compose_poly_machines_computes _ _ _ _ _ hDigits hDrop

private theorem binary_carry_sum_subtraction_value (pairs : List (Bool × Bool)) (b : Word)
    (hb : pairs.map Prod.snd = b.map Bool.not)
    (hLe : binaryWordValue b ≤ binaryWordValue (pairs.map Prod.fst)) :
    binaryWordValue (binaryCarrySum pairs) = binaryWordValue (pairs.map Prod.fst) - binaryWordValue b := by
  obtain ⟨carry, _, hAdd, _⟩ := multiply_bit_pairs_values true true true pairs
  have hSize := congrArg List.length hb
  simp only [List.length_map] at hSize
  have hComp := binary_word_complement_value b
  rw [← hSize, ← hb] at hComp
  have hlt := binary_word_value_lt_pow (binaryCarrySum pairs)
  rw [binary_carry_sum_length] at hlt
  change binaryWordValue (binaryCarrySum pairs) + 2 ^ pairs.length * carry.toNat =
    binaryWordValue (pairs.map Prod.fst) + binaryWordValue (pairs.map Prod.snd) + 1 at hAdd
  cases carry <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at hAdd <;>
    omega

end BoundedWeights.ExactLP
