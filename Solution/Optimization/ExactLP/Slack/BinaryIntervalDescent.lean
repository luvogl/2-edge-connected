module

public import Solution.Optimization.ExactLP.Slack.BinaryDivMod
public import Solution.Optimization.ExactLP.Slack.RationalIntervalRecovery
import all Solution.Optimization.ExactLP.Slack.BinaryDivMod
import all Solution.Optimization.ExactLP.Slack.RationalIntervalRecovery
import Solution.Optimization.ExactLP.Imports

/-! # Euclidean operations on encoded interval fractions -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def IntervalFraction.wire (q : IntervalFraction) : Word :=
  slackContextWord (Computability.encodeNat q.num) (Computability.encodeNat q.den)

private def intervalQuotientWord (q : IntervalFraction) : Word :=
  slackContextWord (Computability.encodeNat q.whole) q.invertRemainder.wire

private noncomputable def binaryIntervalQuotientMachine : PolyMachine :=
  let whole := composePolyMachines binaryDivModMachine keepFrameContextMachine
  let remainder := composePolyMachines binaryDivModMachine takeFramePayloadMachine
  let flipped := pairOutputMachine takeFramePayloadMachine remainder
  pairOutputMachine whole flipped

private theorem binary_interval_quotient_machine_computes (q : IntervalFraction) (hq : 0 < q.den) :
    binaryIntervalQuotientMachine.computes q.wire (intervalQuotientWord q) := by
  have hDen : 0 < binaryWordValue (Computability.encodeNat q.den) := by rwa [binary_word_value_encode]
  have hCompute := binary_div_mod_machine_computes (Computability.encodeNat q.num) (Computability.encodeNat q.den) hDen
  rw [binary_word_value_encode, binary_word_value_encode] at hCompute
  let whole := Computability.encodeNat q.whole
  let rem := Computability.encodeNat q.remainder
  let den := Computability.encodeNat q.den
  have hWhole := compose_poly_machines_computes _ _ _ _ _ hCompute (keep_frame_context_machine_computes whole rem)
  have hRemainder := compose_poly_machines_computes _ _ _ _ _ hCompute (take_frame_payload_computes whole rem)
  exact pair_output_machine_computes _ _ _ _ _ hWhole (pair_output_machine_computes _ _ _ _ _
    (take_frame_payload_computes (Computability.encodeNat q.num) den) hRemainder)

private def intervalDescentStop (lo hi : IntervalFraction) : Bool :=
  if lo.remainder = 0 then true else decide (lo.whole < hi.whole)

private def intervalDescentInteger (lo hi : IntervalFraction) : ℕ :=
  if lo.remainder ≠ 0 ∧ lo.whole < hi.whole then lo.whole + 1 else lo.whole

private def intervalDescentWord (lo hi : IntervalFraction) : Word :=
  slackContextWord [intervalDescentStop lo hi]
    (slackContextWord (Computability.encodeNat (intervalDescentInteger lo hi))
      (slackContextWord hi.invertRemainder.wire lo.invertRemainder.wire))

private noncomputable def binaryIntervalDescentFieldsMachine : PolyMachine :=
  let lower := keepFrameContextMachine
  let upper := takeFramePayloadMachine
  let lo := composePolyMachines lower keepFrameContextMachine
  let hi := composePolyMachines upper keepFrameContextMachine
  let loInverse := composePolyMachines lower takeFramePayloadMachine
  let hiInverse := composePolyMachines upper takeFramePayloadMachine
  let rem := composePolyMachines loInverse takeFramePayloadMachine
  let zero := mapWordMachine (fun _ => []) []
  let hasRemainder := composePolyMachines (pairOutputMachine zero rem) binaryLessMachine
  let different := composePolyMachines (pairOutputMachine lo hi) binaryLessMachine
  let yes := mapWordMachine (fun _ => []) [true]
  let stop := composePolyMachines (pairOutputMachine hasRemainder (pairOutputMachine different yes)) selectFramedWordMachine
  let increment := composePolyMachines (concatenateOutputsMachine hasRemainder different) allWordMachine
  let plus := composePolyMachines (pairOutputMachine lo yes)
    (composePolyMachines binaryWordAdditionMachine canonicalBinaryDigitsMachine)
  let whole := composePolyMachines (pairOutputMachine increment (pairOutputMachine plus lo)) selectFramedWordMachine
  pairOutputMachine stop (pairOutputMachine whole (pairOutputMachine hiInverse loInverse))

set_option maxHeartbeats 550000 in
private theorem binary_interval_descent_fields_machine_computes (lo hi : IntervalFraction) :
    binaryIntervalDescentFieldsMachine.computes
      (slackContextWord (intervalQuotientWord lo) (intervalQuotientWord hi)) (intervalDescentWord lo hi) := by
  let lw := intervalQuotientWord lo
  let hw := intervalQuotientWord hi
  let input := slackContextWord lw hw
  let low := Computability.encodeNat lo.whole
  let high := Computability.encodeNat hi.whole
  let lowInv := lo.invertRemainder.wire
  let highInv := hi.invertRemainder.wire
  let remainder := Computability.encodeNat lo.remainder
  let r := decide (0 < lo.remainder)
  let different := decide (lo.whole < hi.whole)
  have hLo := keep_frame_context_machine_computes lw hw
  have hHi := take_frame_payload_computes lw hw
  have hLow := compose_poly_machines_computes _ _ _ _ _ hLo (keep_frame_context_machine_computes low lowInv)
  have hHigh := compose_poly_machines_computes _ _ _ _ _ hHi (keep_frame_context_machine_computes high highInv)
  have hLowInv := compose_poly_machines_computes _ _ _ _ _ hLo (take_frame_payload_computes low lowInv)
  have hHighInv := compose_poly_machines_computes _ _ _ _ _ hHi (take_frame_payload_computes high highInv)
  have hRem := compose_poly_machines_computes _ _ _ _ _ hLowInv
    (take_frame_payload_computes (Computability.encodeNat lo.den) remainder)
  have hRemTest := binary_less_machine_computes [] remainder
  change binaryLessMachine.computes (slackContextWord [] remainder) [decide (0 < binaryWordValue remainder)] at hRemTest
  rw [show binaryWordValue remainder = lo.remainder from binary_word_value_encode _] at hRemTest
  have hHasRemainder := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (constant_word_machine_computes input []) hRem) hRemTest
  have hCompare := binary_less_machine_computes low high
  rw [show binaryWordValue low = lo.whole from binary_word_value_encode _,
    show binaryWordValue high = hi.whole from binary_word_value_encode _] at hCompare
  have hDifferent := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hLow hHigh) hCompare
  have hTrue := constant_word_machine_computes input [true]
  have hStopTest := select_framed_word_machine_computes r [different] [true]
  have hStop : (if r then [different] else [true]) = [intervalDescentStop lo hi] := by
    by_cases h : lo.remainder = 0
    · simp only [r, h, lt_irrefl, decide_false, Bool.false_eq_true, ite_false, intervalDescentStop, ite_true]
    · simp only [r, Nat.pos_of_ne_zero h, decide_true, ite_true, intervalDescentStop, h, ite_false, different]
  rw [hStop] at hStopTest
  have hStopRun := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hHasRemainder
    (pair_output_machine_computes _ _ _ _ _ hDifferent hTrue)) hStopTest
  have hBoth := all_word_machine_computes [r, different]
  have hBothFlags := concatenate_outputs_machine_computes hHasRemainder hDifferent
  have hIncrement := compose_poly_machines_computes _ _ _ _ _ hBothFlags hBoth
  obtain ⟨successor, _, hSucc, hAdd⟩ := binary_word_addition_machine_computes low [true]
  change binaryWordValue successor = binaryWordValue low + 1 at hSucc
  rw [show binaryWordValue low = lo.whole from binary_word_value_encode _] at hSucc
  have hCanonical := canonical_binary_digits_machine_computes successor
  rw [hSucc] at hCanonical
  have hPlus := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hLow hTrue)
    (compose_poly_machines_computes _ _ _ _ _ hAdd hCanonical)
  have hSelect := select_framed_word_machine_computes ([r, different].all id) (Computability.encodeNat (lo.whole + 1)) low
  have hWhole : (if [r, different].all id then Computability.encodeNat (lo.whole + 1) else low) =
      Computability.encodeNat (intervalDescentInteger lo hi) := by
    by_cases hr : lo.remainder = 0 <;> by_cases hf : lo.whole < hi.whole <;>
      simp [intervalDescentInteger, hr, hf, low, r, different, Nat.pos_iff_ne_zero]
  rw [hWhole] at hSelect
  have hWholeRun := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hIncrement
    (pair_output_machine_computes _ _ _ _ _ hPlus hLow)) hSelect
  exact pair_output_machine_computes _ _ _ _ _ hStopRun
    (pair_output_machine_computes _ _ _ _ _ hWholeRun (pair_output_machine_computes _ _ _ _ _ hHighInv hLowInv))

private noncomputable def binaryIntervalDescentMachine : PolyMachine :=
  let lower := composePolyMachines keepFrameContextMachine binaryIntervalQuotientMachine
  let upper := composePolyMachines takeFramePayloadMachine binaryIntervalQuotientMachine
  composePolyMachines (pairOutputMachine lower upper) binaryIntervalDescentFieldsMachine

/-- Select the terminating integer or the common quotient and the two
inverted remainders. The output uses canonical integer fields. -/
private theorem binary_interval_descent_machine_computes (lo hi : IntervalFraction)
    (hLo : 0 < lo.den) (hHi : 0 < hi.den) :
    binaryIntervalDescentMachine.computes (slackContextWord lo.wire hi.wire) (intervalDescentWord lo hi) := by
  have hLower := compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes lo.wire hi.wire)
    (binary_interval_quotient_machine_computes lo hLo)
  have hUpper := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes lo.wire hi.wire)
    (binary_interval_quotient_machine_computes hi hHi)
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hLower hUpper)
    (binary_interval_descent_fields_machine_computes lo hi)

private noncomputable def binaryIntervalPrependMachine : PolyMachine :=
  let whole := keepFrameContextMachine
  let fraction := takeFramePayloadMachine
  let numerator := composePolyMachines fraction keepFrameContextMachine
  let denominator := composePolyMachines fraction takeFramePayloadMachine
  let product := composePolyMachines (pairOutputMachine whole numerator) binaryMultiplicationMachine
  let sum := composePolyMachines (pairOutputMachine product denominator) binaryWordAdditionMachine
  let newNumerator := composePolyMachines sum canonicalBinaryDigitsMachine
  pairOutputMachine newNumerator numerator

/-- Restore a removed integer part after reconstructing the inverted
remainder, using the exact map `x ↦ whole + 1 / x`. -/
private theorem binary_interval_prepend_machine_computes (q : IntervalFraction) (whole : ℕ) :
    binaryIntervalPrependMachine.computes (slackContextWord (Computability.encodeNat whole) q.wire)
      (q.prepend whole).wire := by
  let integer := Computability.encodeNat whole
  let num := Computability.encodeNat q.num
  let den := Computability.encodeNat q.den
  have hWhole := keep_frame_context_machine_computes integer q.wire
  have hFraction := take_frame_payload_computes integer q.wire
  have hNum := compose_poly_machines_computes _ _ _ _ _ hFraction (keep_frame_context_machine_computes num den)
  have hDen := compose_poly_machines_computes _ _ _ _ _ hFraction (take_frame_payload_computes num den)
  obtain ⟨product, _, hProdValue, hProd⟩ := binary_multiplication_machine_computes integer num
  have hProduct := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hWhole hNum) hProd
  obtain ⟨sum, _, hSumVal, hSum⟩ := binary_word_addition_machine_computes product den
  have hValue : binaryWordValue sum = whole * q.num + q.den := by
    simp only [hSumVal, hProdValue, integer, num, den, binary_word_value_encode]
  have hAdd := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hProduct hDen) hSum
  have hCanonical := canonical_binary_digits_machine_computes sum
  rw [hValue] at hCanonical
  exact pair_output_machine_computes _ _ _ _ _ (compose_poly_machines_computes _ _ _ _ _ hAdd hCanonical) hNum

end BoundedWeights.ExactLP
