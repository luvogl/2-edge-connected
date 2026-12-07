module

public import Solution.Optimization.ExactLP.Machines.BinaryArithmetic
import all Solution.Optimization.ExactLP.Machines.BinaryArithmetic
import Solution.Optimization.ExactLP.Imports

/-! # Exact binary addition with an explicit carry slot -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def binaryPairedSum (pairs : List (Bool × Bool)) : Word :=
  (multiplyBitPairs true false false (pairs ++ [(false, false)])).map Prod.fst

private noncomputable def binaryPairedAdditionMachine : PolyMachine :=
  let pad := mapWordMachine (fun b => [b]) [false, false]
  let active := composePolyMachines pad (addWordPrefixMachine [true])
  let add := composePolyMachines active (binaryPairMachine false)
  composePolyMachines add (binaryPairMachine true)

private theorem binary_paired_sum_length (pairs : List (Bool × Bool)) :
    (binaryPairedSum pairs).length = pairs.length + 1 := by
  simp only [binaryPairedSum, List.length_map, multiply_bit_pairs_length, List.length_append, List.length_cons,
    List.length_nil, Nat.zero_add]

private theorem binary_paired_sum_value (pairs : List (Bool × Bool)) :
    binaryWordValue (binaryPairedSum pairs) =
      binaryWordValue (pairs.map Prod.fst) + binaryWordValue (pairs.map Prod.snd) := by
  let padded := pairs ++ [(false, false)]
  obtain ⟨carry, _, hAdd, _⟩ := multiply_bit_pairs_values true false false padded
  have hFst : binaryWordValue (padded.map Prod.fst) = binaryWordValue (pairs.map Prod.fst) := by
    simpa only [padded, List.map_append, List.map_cons, List.map_nil, Prod.fst,
      List.replicate_succ, List.replicate_zero] using binary_word_value_padding (pairs.map Prod.fst) 1
  have hSnd : binaryWordValue (padded.map Prod.snd) = binaryWordValue (pairs.map Prod.snd) := by
    simpa only [padded, List.map_append, List.map_cons, List.map_nil, Prod.snd,
      List.replicate_succ, List.replicate_zero] using binary_word_value_padding (pairs.map Prod.snd) 1
  have hSmall : binaryWordValue (pairs.map Prod.fst) + binaryWordValue (pairs.map Prod.snd) <
      2 ^ padded.length := by
    have hL := binary_word_value_lt_pow (pairs.map Prod.fst)
    have hR := binary_word_value_lt_pow (pairs.map Prod.snd)
    simp only [List.length_map] at hL hR
    simp only [padded, List.length_append, List.length_cons, List.length_nil, Nat.zero_add, pow_succ']
    omega
  change binaryWordValue (binaryPairedSum pairs) + 2 ^ padded.length * carry.toNat =
    (binaryWordValue (padded.map Prod.fst) + (if true then binaryWordValue (padded.map Prod.snd) else 0)) +
      false.toNat at hAdd
  simp only [hFst, hSnd, ite_true, Bool.toNat_false, Nat.add_zero] at hAdd
  cases carry <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at hAdd
  · exact hAdd
  · omega

/-- Both operands occupy the paired input slots. The extra output slot
records any carry from the most significant input pair. -/
private theorem binary_paired_addition_machine_computes (pairs : List (Bool × Bool)) :
    binaryPairedAdditionMachine.computes (binaryPairWord pairs) (binaryPairedSum pairs) := by
  let padded := pairs ++ [(false, false)]
  have hPad := map_word_machine_computes (fun b => [b]) [false, false] (binaryPairWord pairs)
  have hEncoded : binaryPairWord padded = binaryPairWord pairs ++ [false, false] := by
    simp [padded, binaryPairWord]
  rw [List.flatMap_singleton', ← hEncoded] at hPad
  have hActive := compose_poly_machines_computes _ _ _ _ _ hPad
    (add_word_prefix_machine_computes [true] (binaryPairWord padded))
  have hAdd := compose_poly_machines_computes _ _ _ _ _ hActive (binary_pair_machine_computes false true padded)
  exact compose_poly_machines_computes _ _ _ _ _ hAdd
    (extract_binary_pairs_computes (multiplyBitPairs true false false padded))

end BoundedWeights.ExactLP
