module

public import Solution.Optimization.ExactLP.Slack.BinaryRationalFloor
public import Solution.Optimization.ExactLP.Slack.EllipsoidDyadicRounding
import all Solution.Optimization.ExactLP.Slack.BinaryRationalFloor
import all Solution.Optimization.ExactLP.Slack.EllipsoidDyadicRounding
import Solution.Optimization.ExactLP.Imports

/-! # Binary machines for the ellipsoid's dyadic rounding operations -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def binaryDyadicScaleExponent (square : Bool) (k : ℕ) : ℕ :=
  if square then 2 * k else k

private noncomputable def binaryDyadicZerosMachine (square : Bool) : PolyMachine :=
  mapWordMachine (fun _ => if square then [false, false] else [false]) []

private theorem binary_dyadic_zeros_machine_computes (square : Bool) (ticks : Word) :
    (binaryDyadicZerosMachine square).computes ticks (List.replicate (binaryDyadicScaleExponent square ticks.length) false) := by
  have hMap (w : Word) :
      w.flatMap (fun _ => if square then [false, false] else [false]) =
        List.replicate (binaryDyadicScaleExponent square w.length) false := by
    cases square
    · induction w with
      | nil => rfl
      | cons b w ih =>
        change w.flatMap (fun _ => [false]) = List.replicate w.length false at ih
        simp only [Bool.false_eq_true, ite_false, List.flatMap_cons, List.singleton_append, ih,
          binaryDyadicScaleExponent, List.length_cons, List.replicate_succ]
    · induction w with
      | nil => rfl
      | cons b w ih =>
        change w.flatMap (fun _ => [false, false]) = List.replicate (2 * w.length) false at ih
        simp only [ite_true, List.flatMap_cons, List.cons_append, List.nil_append, ih,
          binaryDyadicScaleExponent, List.length_cons, Nat.mul_succ, List.replicate_succ]
  have h := map_word_machine_computes (fun _ => if square then [false, false] else [false]) [] ticks
  rw [List.append_nil, hMap] at h
  exact h

private noncomputable def binaryDyadicScaleMachine (square : Bool) : PolyMachine :=
  let body := takeFramePayloadMachine
  let signed := composePolyMachines body keepFrameContextMachine
  let sign := composePolyMachines signed headBitMachine
  let digits := composePolyMachines signed dropHeadMachine
  let zeros := composePolyMachines keepFrameContextMachine (binaryDyadicZerosMachine square)
  let numerator := concatenateOutputsMachine sign (concatenateOutputsMachine zeros digits)
  pairOutputMachine numerator (composePolyMachines body takeFramePayloadMachine)

private theorem binary_dyadic_scale_machine_computes (square : Bool) (k : ℕ) (a : BinaryRationalWord)
    (ha : a.valid) :
    ∃ scaled : BinaryRationalWord, scaled.valid ∧
      scaled.value = (if square then dyadicGrid k ^ 2 else dyadicGrid k) * a.value ∧
      scaled.numerator.length = binaryDyadicScaleExponent square k + a.numerator.length ∧
      scaled.denominator = a.denominator ∧
      (binaryDyadicScaleMachine square).computes (slackContextWord (unaryNatWord k) a.wire) scaled.wire := by
  obtain ⟨sign, bits, hNum⟩ := List.exists_cons_of_ne_nil ha.1
  let exponent := binaryDyadicScaleExponent square k
  let zeros := List.replicate exponent false
  let output : BinaryRationalWord := ⟨sign :: (zeros ++ bits), a.denominator⟩
  have ht : (unaryNatWord k).length = k := by simp only [unaryNatWord, List.length_replicate]
  have hZeroMap := binary_dyadic_zeros_machine_computes square (unaryNatWord k)
  rw [ht] at hZeroMap
  have hTicks := keep_frame_context_machine_computes (unaryNatWord k) a.wire
  have hBody := take_frame_payload_computes (unaryNatWord k) a.wire
  have hSigned := compose_poly_machines_computes _ _ _ _ _ hBody
    (keep_frame_context_machine_computes a.numerator a.denominator)
  have hSign : headBitMachine.computes a.numerator [sign] := by rw [hNum]; exact head_bit_machine_computes sign bits
  have hBits : dropHeadMachine.computes a.numerator bits := by rw [hNum]; exact drop_head_machine_computes (sign :: bits)
  have hNumRun := concatenate_outputs_machine_computes (compose_poly_machines_computes _ _ _ _ _ hSigned hSign)
    (concatenate_outputs_machine_computes (compose_poly_machines_computes _ _ _ _ _ hTicks hZeroMap)
      (compose_poly_machines_computes _ _ _ _ _ hSigned hBits))
  have hDenRun := compose_poly_machines_computes _ _ _ _ _ hBody
    (take_frame_payload_computes a.numerator a.denominator)
  refine ⟨output, ⟨List.cons_ne_nil _ _, ha.2⟩, ?_, ?_, rfl, pair_output_machine_computes _ _ _ _ _ hNumRun hDenRun⟩
  · have hFactor : (2 : ℚ) ^ exponent = if square then dyadicGrid k ^ 2 else dyadicGrid k := by
      cases square
      · rfl
      · simp only [exponent, binaryDyadicScaleExponent, ite_true, dyadicGrid]
        rw [Nat.mul_comm 2, pow_mul]
    have hMagnitude : binaryWordValue (zeros ++ bits) = 2 ^ exponent * binaryWordValue bits :=
      binary_word_value_zero_prefix exponent bits
    have hSignedInt : signedBinaryWordValue output.numerator =
        (2 : ℤ) ^ exponent * signedBinaryWordValue a.numerator := by
      rw [hNum]
      cases sign <;>
        simp only [output, signedBinaryWordValue, Bool.false_eq_true, ite_false, ite_true, hMagnitude] <;>
        push_cast <;> ring
    have hSignedScale : (signedBinaryWordValue output.numerator : ℚ) =
        (2 : ℚ) ^ exponent * (signedBinaryWordValue a.numerator : ℚ) := by exact_mod_cast hSignedInt
    change (signedBinaryWordValue output.numerator : ℚ) / (binaryWordValue a.denominator : ℚ) = _
    rw [hSignedScale, hFactor, BinaryRationalWord.value, mul_div_assoc]
  · simp only [output, List.length_cons, List.length_append, zeros, List.length_replicate, hNum]
    omega

private noncomputable def binaryDyadicFloorMachine : PolyMachine :=
  composePolyMachines (binaryDyadicScaleMachine false) binaryRationalFloorMachine

/-- Produce the signed integer mantissa of the downward dyadic rounding. -/
private theorem binary_dyadic_floor_machine_computes (k : ℕ) (a : BinaryRationalWord) (ha : a.valid) :
    ∃ digits : Word, (signedBinaryWordValue digits : ℚ) / dyadicGrid k = dyadicFloor k a.value ∧
      digits.head? = some (decide (signedBinaryWordValue digits < 0)) ∧
      binaryDyadicFloorMachine.computes (slackContextWord (unaryNatWord k) a.wire) digits := by
  obtain ⟨scaled, hValid, hValue, _, _, hScale⟩ := binary_dyadic_scale_machine_computes false k a ha
  obtain ⟨digits, hFloor, hSign, _, hRun⟩ := binary_rational_floor_machine_computes scaled hValid
  refine ⟨digits, ?_, ?_, compose_poly_machines_computes _ _ _ _ _ hScale hRun⟩
  · simp only [hFloor, hValue, Bool.false_eq_true, ite_false, dyadicFloor]
  · rwa [hFloor]

private noncomputable def binaryDyadicSqrtFloorMachine : PolyMachine :=
  composePolyMachines (binaryDyadicScaleMachine true) binaryRationalSqrtFloorMachine

/-- Produce the integer mantissa of the downward dyadic square-root rounding. -/
private theorem binary_dyadic_sqrt_floor_machine_computes (k : ℕ) (a : BinaryRationalWord)
    (ha : a.valid) (hNonneg : 0 ≤ a.value) :
    ∃ digits : Word, (binaryWordValue digits : ℚ) / dyadicGrid k = dyadicSqrtFloor k a.value ∧
      binaryDyadicSqrtFloorMachine.computes (slackContextWord (unaryNatWord k) a.wire) digits := by
  obtain ⟨scaled, hValid, hValue, _, _, hScale⟩ := binary_dyadic_scale_machine_computes true k a ha
  have hScaled : 0 ≤ scaled.value := by
    rw [hValue]
    exact mul_nonneg (sq_nonneg _) hNonneg
  obtain ⟨digits, hSqrt, _, hRun⟩ := binary_rational_sqrt_floor_machine_computes scaled hValid hScaled
  refine ⟨digits, ?_, compose_poly_machines_computes _ _ _ _ _ hScale hRun⟩
  simp only [hSqrt, hValue, ite_true, dyadicSqrtFloor]

private noncomputable def binaryRationalSquareQuotientMachine : PolyMachine :=
  let product := composePolyMachines (pairOutputMachine keepFrameContextMachine keepFrameContextMachine)
    binaryRationalMultiplicationMachine
  composePolyMachines (pairOutputMachine product takeFramePayloadMachine) binaryRationalDivisionMachine

private theorem binary_rational_square_quotient_machine_computes (a b : BinaryRationalWord)
    (ha : a.valid) (hb : b.valid) (hPos : 0 < b.value) :
    ∃ ratio : BinaryRationalWord, ratio.valid ∧ ratio.value = a.value ^ 2 / b.value ∧
      binaryRationalSquareQuotientMachine.computes (slackContextWord a.wire b.wire) ratio.wire := by
  obtain ⟨product, hProdValid, _, hProdValue, _, _, hProd⟩ :=
    binary_rational_multiplication_machine_computes a a ha ha
  obtain ⟨ratio, hRatioValid, _, hRatioValue, _, _, hRatio⟩ :=
    binary_rational_division_machine_computes product b hProdValid hb hPos.ne'
  have hInputLeft := keep_frame_context_machine_computes a.wire b.wire
  have hInputRight := take_frame_payload_computes a.wire b.wire
  have hSquare := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hInputLeft hInputLeft) hProd
  refine ⟨ratio, hRatioValid, ?_, compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hSquare hInputRight) hRatio⟩
  rw [hRatioValue, hProdValue, pow_two]

private noncomputable def binaryDyadicSqrtQuotientMachine : PolyMachine :=
  let pair := takeFramePayloadMachine
  let ratio := composePolyMachines pair binaryRationalSquareQuotientMachine
  let magnitude := composePolyMachines (pairOutputMachine keepFrameContextMachine ratio) binaryDyadicSqrtFloorMachine
  let first := composePolyMachines pair keepFrameContextMachine
  let sign := composePolyMachines (composePolyMachines first keepFrameContextMachine) headBitMachine
  composePolyMachines (concatenateOutputsMachine sign magnitude) normalizeSignedBinaryWordMachine

/-- Produce the signed mantissa of the center displacement approximation
used by the rational ellipsoid cut. -/
private theorem binary_dyadic_sqrt_quotient_machine_computes (k : ℕ) (a b : BinaryRationalWord)
    (ha : a.valid) (hSign : a.canonicalSign) (hb : b.valid) (hPos : 0 < b.value) :
    ∃ digits : Word, (signedBinaryWordValue digits : ℚ) / dyadicGrid k = dyadicSqrtQuotient k a.value b.value ∧
      digits.head? = some (decide (signedBinaryWordValue digits < 0)) ∧
      binaryDyadicSqrtQuotientMachine.computes
        (slackContextWord (unaryNatWord k) (slackContextWord a.wire b.wire)) digits := by
  obtain ⟨ratio, hRatio, hValue, hComputeRatio⟩ := binary_rational_square_quotient_machine_computes a b ha hb hPos
  have hRatioNonneg : 0 ≤ ratio.value := by rw [hValue]; exact div_nonneg (sq_nonneg _) hPos.le
  obtain ⟨magnitude, hMantissa, hComputeMagnitude⟩ :=
    binary_dyadic_sqrt_floor_machine_computes k ratio hRatio hRatioNonneg
  rw [hValue] at hMantissa
  obtain ⟨sign, num, hNum⟩ := List.exists_cons_of_ne_nil ha.1
  have hCanonical : sign = decide (signedBinaryWordValue a.numerator < 0) := by
    have h := hSign
    change a.numerator.head? = _ at h
    exact Option.some.inj (by simpa only [hNum, List.head?_cons] using h)
  have hDen : 0 < (binaryWordValue a.denominator : ℚ) := by exact_mod_cast ha.2
  have hNegative : signedBinaryWordValue a.numerator < 0 ↔ a.value < 0 := by
    rw [BinaryRationalWord.value, div_lt_iff₀ hDen, zero_mul]
    exact_mod_cast Iff.rfl
  have hSignChoice : sign = decide (a.value < 0) :=
    hCanonical.trans (Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hNegative))
  let context := slackContextWord a.wire b.wire
  have hPair := take_frame_payload_computes (unaryNatWord k) context
  have hRatioRun := compose_poly_machines_computes _ _ _ _ _ hPair hComputeRatio
  have hMagnitudeRun := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (keep_frame_context_machine_computes (unaryNatWord k) context) hRatioRun)
    hComputeMagnitude
  have hHead : headBitMachine.computes a.numerator [sign] := by
    rw [hNum]
    exact head_bit_machine_computes sign num
  have hSignRun := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _
      (compose_poly_machines_computes _ _ _ _ _ hPair (keep_frame_context_machine_computes a.wire b.wire))
      (keep_frame_context_machine_computes a.numerator a.denominator))
    hHead
  refine ⟨normalizedSignedBinaryWord sign magnitude, ?_, normalized_signed_binary_word_sign sign magnitude,
    compose_poly_machines_computes _ _ _ _ _ (concatenate_outputs_machine_computes hSignRun hMagnitudeRun)
      (normalize_signed_binary_word_machine_computes sign magnitude)⟩
  rw [normalized_signed_binary_word_value]
  by_cases hNeg : a.value < 0
  · have hS : sign = true := by simp only [hSignChoice, hNeg, decide_true]
    simp only [hS, signedBinaryWordValue, ite_true, Int.cast_neg, Int.cast_natCast, neg_div, hMantissa,
      dyadicSqrtQuotient, hNeg]
  · have hS : sign = false := by simp only [hSignChoice, hNeg, decide_false]
    simp only [hS, signedBinaryWordValue, Bool.false_eq_true, ite_false, Int.cast_natCast, hMantissa,
      dyadicSqrtQuotient, hNeg]

end BoundedWeights.ExactLP
