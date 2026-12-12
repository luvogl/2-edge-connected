module

public import Solution.Optimization.ExactLP.Slack.BinaryCanonicalWords
public import Solution.Optimization.ExactLP.Slack.SignedBinaryWordArithmetic
import all Solution.Optimization.ExactLP.Machines.BinaryArithmetic
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Slack.BinaryCanonicalWords
import all Solution.Optimization.ExactLP.Slack.ResidualQueries
import all Solution.Optimization.ExactLP.Slack.SignedBinaryWordArithmetic

/-! # Canonical binary encoding for the path objective coefficient q − 1 -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private theorem rat_sub_one_fields (q : ℚ) :
    (q - 1).num = q.num - (q.den : ℤ) ∧ (q - 1).den = q.den := by
  have hGcd : Nat.gcd (q.num - (q.den : ℤ)).natAbs q.den = 1 := by
    have h : (q.num - (q.den : ℤ)).gcd q.den = q.num.gcd q.den :=
      Int.gcd_sub_self_left (q.den : ℤ) q.num
    simpa only [Int.gcd, Int.natAbs_natCast, q.reduced] using h
  have hEq : mkRat (q.num - (q.den : ℤ)) q.den = q - 1 := by
    rw [Rat.mkRat_eq_div, Int.cast_sub, Int.cast_natCast, sub_div, div_self (by exact_mod_cast q.den_nz)]
    rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  have hNorm : mkRat (q.num - (q.den : ℤ)) q.den =
      Rat.normalize (q.num - (q.den : ℤ)) q.den q.den_nz := by
    simp [mkRat, q.den_nz]
  rw [hNorm, Rat.normalize_eq q.den_nz] at hEq
  constructor
  · have h := congrArg Rat.num hEq
    change (q.num - (q.den : ℤ)) / ((Nat.gcd (q.num - (q.den : ℤ)).natAbs q.den) : ℤ) = _ at h
    simpa only [hGcd, Nat.cast_one, Int.ediv_one] using h.symm
  · have h := congrArg Rat.den hEq
    change q.den / (Nat.gcd (q.num - (q.den : ℤ)).natAbs q.den) = _ at h
    simpa only [hGcd, Nat.div_one] using h.symm

private noncomputable def canonicalSignedIntWordMachine : PolyMachine :=
  let mag := composePolyMachines (composePolyMachines dropHeadMachine canonicalBinaryDigitsMachine) batchEntryMachine
  concatenateOutputsMachine headBitMachine mag

private theorem canonical_signed_int_word_machine_computes (w : Word) (z : ℤ)
    (hz : signedBinaryWordValue w = z) (hSign : w.head? = some (decide (z < 0))) :
    canonicalSignedIntWordMachine.computes w (intWord z) := by
  have hn : w ≠ [] := by
    intro h
    simp [h] at hSign
  obtain ⟨sign, bits, rfl⟩ := List.exists_cons_of_ne_nil hn
  have hMag : binaryWordValue bits = z.natAbs := by
    rw [← hz]
    cases sign <;> simp [signedBinaryWordValue, Int.natAbs_neg]
  have hs : sign = decide (z < 0) := Option.some.inj hSign
  have hBits := canonical_binary_digits_machine_computes bits
  rw [hMag] at hBits
  have hDigits := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (drop_head_machine_computes (sign :: bits)) hBits)
    (batch_entry_machine_computes (Computability.encodeNat z.natAbs))
  have hWord : [sign] ++ batchEntryWord (Computability.encodeNat z.natAbs) = intWord z := by
    simp only [hs, batchEntryWord, intWord, natWord, List.append_assoc, List.cons_append,
      List.nil_append]
  rw [← hWord]
  exact concatenate_outputs_machine_computes (head_bit_machine_computes sign bits) hDigits

private noncomputable def ratWordMinusOneMachine : PolyMachine :=
  let numerator := concatenateOutputsMachine headBitMachine rationalNumeratorMachine
  let denominator := composePolyMachines rationalDenominatorMachine (addWordPrefixMachine [false])
  let difference := composePolyMachines (pairOutputMachine numerator denominator) signedBinaryWordSubtractionMachine
  let canonical := composePolyMachines difference canonicalSignedIntWordMachine
  concatenateOutputsMachine canonical (composePolyMachines rationalDenominatorMachine batchEntryMachine)

private theorem rat_word_minus_one_machine_computes (q : ℚ) :
    ratWordMinusOneMachine.computes (ratWord q) (ratWord (q - 1)) := by
  let s := decide (q.num < 0)
  let n := rationalNumeratorBits q
  let d := rationalDenominatorBits q
  have hNum : signedBinaryWordValue (s :: n) = q.num := by
    simp only [signedBinaryWordValue, n, rationalNumeratorBits, binary_word_value_encode]
    by_cases h : q.num < 0
    · simp only [s, h, decide_true, ite_true, Int.ofNat_natAbs_of_nonpos h.le, neg_neg]
    · simp only [s, h, decide_false, Bool.false_eq_true, ite_false, Int.ofNat_natAbs_of_nonneg (le_of_not_gt h)]
  have hDen : signedBinaryWordValue (false :: d) = (q.den : ℤ) := by
    simp only [signedBinaryWordValue, d, rationalDenominatorBits, binary_word_value_encode, Bool.false_eq_true, ite_false]
  have hSign : headBitMachine.computes (ratWord q) [s] := by
    simp only [ratWord, intWord, List.cons_append]
    exact head_bit_machine_computes s _
  have hN := rational_numerator_machine_computes q []
  have hD := rational_denominator_machine_computes q []
  simp only [List.append_nil] at hN hD
  have hSigned := concatenate_outputs_machine_computes hSign hN
  have hUnsigned := compose_poly_machines_computes _ _ _ _ _ hD (add_word_prefix_machine_computes [false] d)
  obtain ⟨bits, hValue, _, hs, hRun⟩ := signed_binary_word_subtraction_machine_computes s false n d
  obtain ⟨hQNum, hQDen⟩ := rat_sub_one_fields q
  rw [hNum, hDen, ← hQNum] at hValue
  rw [hValue] at hs
  have hDifference := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hSigned hUnsigned) hRun
  have hNumerator := compose_poly_machines_computes _ _ _ _ _ hDifference
    (canonical_signed_int_word_machine_computes bits (q - 1).num hValue hs)
  have hDenominator := compose_poly_machines_computes _ _ _ _ _ hD (batch_entry_machine_computes d)
  have h := concatenate_outputs_machine_computes hNumerator hDenominator
  have hWord : intWord (q - 1).num ++ batchEntryWord d = ratWord (q - 1) := by
    simp only [d, rationalDenominatorBits, ratWord, hQDen, batchEntryWord, natWord,
      List.append_assoc, List.singleton_append]
  rwa [hWord] at h

end BoundedWeights.ExactLP
