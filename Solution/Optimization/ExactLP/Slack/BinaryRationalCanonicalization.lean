module

public import Solution.Optimization.ExactLP.Slack.BinaryLPObjectiveValue
public import Solution.Optimization.ExactLP.Slack.BinaryRationalArithmetic
import all Solution.Optimization.ExactLP.Slack.BinaryLPObjectiveValue
import all Solution.Optimization.ExactLP.Slack.BinaryRationalArithmetic
import all Solution.Optimization.ExactLP.Slack.LPObjectiveReconstruction
import all Solution.Optimization.ExactLP.Slack.RationalIntervalRecovery
import all Solution.Optimization.ExactLP.Slack.SignedBinaryWordArithmetic
import Solution.Optimization.ExactLP.Imports

/-! # Canonical rational words from binary arithmetic results -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private noncomputable def canonicalBinaryRationalMachine : PolyMachine :=
  let numerator := keepFrameContextMachine
  let sign := composePolyMachines (composePolyMachines numerator normalizeSignedBinaryWordMachine) headBitMachine
  let magnitude := composePolyMachines (composePolyMachines numerator dropHeadMachine) canonicalBinaryDigitsMachine
  let denominator := composePolyMachines takeFramePayloadMachine canonicalBinaryDigitsMachine
  let fraction := pairOutputMachine magnitude denominator
  let recovered := composePolyMachines (pairOutputMachine fraction fraction) binaryIntervalRecoverMachine
  composePolyMachines (pairOutputMachine sign recovered) binaryRecoveredRationalWordMachine

/-- Recover a canonical rational from a signed binary numerator and a positive
binary denominator. The Euclidean reconstruction uses a singleton interval. -/
private theorem canonical_binary_rational_machine_computes (q : BinaryRationalWord) (hq : q.valid) :
    canonicalBinaryRationalMachine.computes q.wire (ratWord q.value) := by
  obtain ⟨sign, digits, hNum⟩ := List.exists_cons_of_ne_nil hq.1
  let f : IntervalFraction := ⟨binaryWordValue digits, binaryWordValue q.denominator⟩
  have hPos : 0 < f.den := hq.2
  have hValue : f.value = |q.value| := by
    have hNonneg : 0 ≤ f.value := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [BinaryRationalWord.value, hNum, signedBinaryWordValue]
    cases sign
    · simpa only [Bool.false_eq_true, ite_false, Int.cast_natCast, f, IntervalFraction.value]
        using (abs_of_nonneg hNonneg).symm
    · simpa only [ite_true, Int.cast_neg, Int.cast_natCast, neg_div, abs_neg, f, IntervalFraction.value]
        using (abs_of_nonneg hNonneg).symm
  obtain ⟨_, result, _, hTrace, hCorrect⟩ := interval_fraction_recovery f f hPos hPos le_rfl
  have hRecovered : result.value = |q.value| := (hCorrect.upper.antisymm hCorrect.lower).trans hValue
  obtain ⟨hNumResult, hDenResult⟩ := interval_fraction_reduced_components result hCorrect.positive hCorrect.reduced
  rw [hRecovered] at hNumResult hDenResult
  have hAbs : (|q.value| : ℚ).num.natAbs = q.value.num.natAbs ∧ (|q.value| : ℚ).den = q.value.den := by
    rcases lt_or_ge q.value 0 with h | h
    · simp only [abs_of_neg h, Rat.num_neg_eq_neg_num, Int.natAbs_neg, Rat.den_neg_eq_den, and_self]
    · simp only [abs_of_nonneg h, and_self]
  let outSign := decide (q.value < 0)
  have hDenPos : 0 < (binaryWordValue q.denominator : ℚ) := by exact_mod_cast hq.2
  have hSignEq : decide (signedBinaryWordValue (sign :: digits) < 0) = outSign := by
    apply Bool.eq_iff_iff.mpr
    simp only [outSign, decide_eq_true_eq, BinaryRationalWord.value, hNum, div_lt_iff₀ hDenPos, zero_mul]
    norm_cast
  have hNormalized := normalize_signed_binary_word_machine_computes sign digits
  have hCanon := normalized_signed_binary_word_sign sign digits
  rw [normalized_signed_binary_word_value, hSignEq] at hCanon
  have hHead : headBitMachine.computes (normalizedSignedBinaryWord sign digits) [outSign] := by
    unfold normalizedSignedBinaryWord at hCanon ⊢
    simp only [List.head?_cons, Option.some.injEq] at hCanon
    rw [hCanon]
    exact head_bit_machine_computes _ digits
  have hNumerator := keep_frame_context_machine_computes q.numerator q.denominator
  have hDenominator := take_frame_payload_computes q.numerator q.denominator
  have hNormInput := hNormalized
  rw [← hNum] at hNormInput
  have hSign := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hNumerator hNormInput) hHead
  have hDrop : dropHeadMachine.computes q.numerator digits := by
    rw [hNum]
    exact drop_head_machine_computes (sign :: digits)
  have hMag := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hNumerator hDrop) (canonical_binary_digits_machine_computes digits)
  have hDen := compose_poly_machines_computes _ _ _ _ _ hDenominator
    (canonical_binary_digits_machine_computes q.denominator)
  have hFraction := pair_output_machine_computes _ _ _ _ _ hMag hDen
  have hEuclidean := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hFraction hFraction)
    (binary_interval_recover_machine_computes f f hPos hPos le_rfl hTrace)
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hSign hEuclidean)
    (binary_recovered_rational_word_machine_computes q.value result outSign rfl
      (hNumResult.symm.trans hAbs.1) (hDenResult.symm.trans hAbs.2))

private noncomputable def canonicalRationalPairMachine : PolyMachine :=
  pairOutputMachine (composePolyMachines keepFrameContextMachine binaryRationalWordOfRatMachine)
    (composePolyMachines takeFramePayloadMachine binaryRationalWordOfRatMachine)

private theorem canonical_rational_pair_machine_computes (a b : ℚ) :
    canonicalRationalPairMachine.computes (slackContextWord (ratWord a) (ratWord b))
      (slackContextWord (binaryRationalWordOfRat a).wire (binaryRationalWordOfRat b).wire) := by
  have ha := binary_rational_word_of_rat_machine_computes a []
  have hb := binary_rational_word_of_rat_machine_computes b []
  simp only [List.append_nil] at ha hb
  exact pair_output_machine_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes (ratWord a) (ratWord b)) ha)
    (compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes (ratWord a) (ratWord b)) hb)

private noncomputable def canonicalRationalAddSubMachine (subtract : Bool) : PolyMachine :=
  composePolyMachines (composePolyMachines canonicalRationalPairMachine (binaryRationalAddSubMachine subtract))
    canonicalBinaryRationalMachine

private theorem canonical_rational_add_sub_machine_computes (subtract : Bool) (a b : ℚ) :
    (canonicalRationalAddSubMachine subtract).computes (slackContextWord (ratWord a) (ratWord b))
      (ratWord (if subtract then a - b else a + b)) := by
  obtain ⟨result, hValid, _, hValue, _, _, hArith⟩ := binary_rational_add_sub_machine_computes subtract
    (binaryRationalWordOfRat a) (binaryRationalWordOfRat b)
    (binary_rational_word_of_rat_valid a) (binary_rational_word_of_rat_valid b)
  simp only [binary_rational_word_of_rat_value] at hValue
  have hCanonical := canonical_binary_rational_machine_computes result hValid
  rw [hValue] at hCanonical
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (canonical_rational_pair_machine_computes a b) hArith) hCanonical

private noncomputable def canonicalRationalMultiplyMachine : PolyMachine :=
  composePolyMachines (composePolyMachines canonicalRationalPairMachine binaryRationalMultiplicationMachine)
    canonicalBinaryRationalMachine

private theorem canonical_rational_multiply_machine_computes (a b : ℚ) :
    canonicalRationalMultiplyMachine.computes (slackContextWord (ratWord a) (ratWord b)) (ratWord (a * b)) := by
  obtain ⟨result, hValid, _, hValue, _, _, hArith⟩ := binary_rational_multiplication_machine_computes
    (binaryRationalWordOfRat a) (binaryRationalWordOfRat b)
    (binary_rational_word_of_rat_valid a) (binary_rational_word_of_rat_valid b)
  simp only [binary_rational_word_of_rat_value] at hValue
  have hCanonical := canonical_binary_rational_machine_computes result hValid
  rw [hValue] at hCanonical
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (canonical_rational_pair_machine_computes a b) hArith) hCanonical

private noncomputable def canonicalRationalDivideMachine : PolyMachine :=
  composePolyMachines (composePolyMachines canonicalRationalPairMachine binaryRationalDivisionMachine)
    canonicalBinaryRationalMachine

private theorem canonical_rational_divide_machine_computes (a b : ℚ) (hb : b ≠ 0) :
    canonicalRationalDivideMachine.computes (slackContextWord (ratWord a) (ratWord b)) (ratWord (a / b)) := by
  obtain ⟨result, hValid, _, hValue, _, _, hArith⟩ := binary_rational_division_machine_computes
    (binaryRationalWordOfRat a) (binaryRationalWordOfRat b)
    (binary_rational_word_of_rat_valid a) (binary_rational_word_of_rat_valid b)
    (by rwa [binary_rational_word_of_rat_value])
  simp only [binary_rational_word_of_rat_value] at hValue
  have hCanonical := canonical_binary_rational_machine_computes result hValid
  rw [hValue] at hCanonical
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (canonical_rational_pair_machine_computes a b) hArith) hCanonical

end BoundedWeights.ExactLP
