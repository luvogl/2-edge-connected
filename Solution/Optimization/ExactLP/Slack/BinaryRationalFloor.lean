module

public import Solution.Optimization.ExactLP.Slack.BinarySearchRounding
import all Solution.Optimization.ExactLP.Slack.BinarySearchRounding
import Solution.Optimization.ExactLP.Imports

/-! # Signed rational floors on binary word encodings -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private theorem floor_neg_nat_ratio (num den : ℕ) (hDen : 0 < den) :
    ⌊(-(num : ℚ) / (den : ℚ))⌋ = -(((num + den - 1) / den : ℕ) : ℤ) := by
  let a := num + den - 1
  let q := a / den
  have hLo : q * den ≤ a := Nat.div_mul_le_self a den
  have hHi : a < (q + 1) * den := (Nat.div_lt_iff_lt_mul hDen).mp (Nat.lt_succ_self _)
  rw [Nat.add_mul, Nat.one_mul] at hHi
  have hn : num ≤ q * den := by dsimp only [a] at hHi; omega
  have hq : q * den < num + den := by dsimp only [a] at hLo; omega
  have hDenQ : 0 < (den : ℚ) := by exact_mod_cast hDen
  have hnQ : (num : ℚ) ≤ (q : ℚ) * (den : ℚ) := by exact_mod_cast hn
  have hqQ : (q : ℚ) * (den : ℚ) < (num : ℚ) + (den : ℚ) := by exact_mod_cast hq
  change ⌊(-(num : ℚ) / (den : ℚ))⌋ = -(q : ℤ)
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor
  · rw [le_div_iff₀ hDenQ, neg_mul]
    exact neg_le_neg hnQ
  · rw [div_lt_iff₀ hDenQ]
    nlinarith only [hqQ]

private noncomputable def binaryFloorNumeratorMachine : PolyMachine :=
  let signed := keepFrameContextMachine
  let numerator := composePolyMachines signed dropHeadMachine
  let denominator := takeFramePayloadMachine
  let one := mapWordMachine (fun _ => []) [true]
  let adjustment := composePolyMachines (pairOutputMachine denominator one) binaryWordSubtractionMachine
  let upper := composePolyMachines (pairOutputMachine numerator adjustment) binaryWordAdditionMachine
  let choices := pairOutputMachine upper numerator
  let sign := composePolyMachines signed headBitMachine
  composePolyMachines (pairOutputMachine sign choices) selectFramedWordMachine

private theorem binary_floor_numerator_machine_computes (sign : Bool) (num den : Word)
    (hDen : 0 < binaryWordValue den) :
    ∃ digits : Word,
      binaryWordValue digits = (if sign then binaryWordValue num + binaryWordValue den - 1 else binaryWordValue num) ∧
      digits.length ≤ num.length + den.length + 2 ∧
      binaryFloorNumeratorMachine.computes (slackContextWord (sign :: num) den) digits := by
  let input := slackContextWord (sign :: num) den
  obtain ⟨adjustment, hAdjustmentLength, hAdjustmentValue, hAdjustment⟩ :=
    binary_word_subtraction_machine_computes den [true]
  have hOne : binaryWordValue [true] = 1 := by decide
  have hAdj := hAdjustmentValue (by rw [hOne]; omega)
  rw [hOne] at hAdj
  obtain ⟨upper, hUpperLength, hUpperValue, hUpper⟩ := binary_word_addition_machine_computes num adjustment
  rw [hAdj] at hUpperValue
  have hValue : binaryWordValue upper = binaryWordValue num + binaryWordValue den - 1 := by omega
  have hSigned := keep_frame_context_machine_computes (sign :: num) den
  have hNum := compose_poly_machines_computes _ _ _ _ _ hSigned (drop_head_machine_computes (sign :: num))
  have hDenRun := take_frame_payload_computes (sign :: num) den
  have hAdjRun := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hDenRun (constant_word_machine_computes input [true])) hAdjustment
  have hUpperRun := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hNum hAdjRun) hUpper
  have hSign := compose_poly_machines_computes _ _ _ _ _ hSigned (head_bit_machine_computes sign num)
  have hSelected := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hSign (pair_output_machine_computes _ _ _ _ _ hUpperRun hNum))
    (select_framed_word_machine_computes sign upper num)
  refine ⟨if sign then upper else num, ?_, ?_, hSelected⟩
  · cases sign <;> simp [hValue]
  · change adjustment.length = den.length + 1 at hAdjustmentLength
    cases sign <;> simp [hUpperLength, hAdjustmentLength, Nat.add_assoc]

private noncomputable def binaryRationalFloorMachine : PolyMachine :=
  let operands := pairOutputMachine binaryFloorNumeratorMachine takeFramePayloadMachine
  let magnitude := composePolyMachines operands (binaryFloorQuotientMachine false)
  let sign := composePolyMachines keepFrameContextMachine headBitMachine
  composePolyMachines (concatenateOutputsMachine sign magnitude) normalizeSignedBinaryWordMachine

/-- The stored sign is preserved on nonzero results. Negative inputs use
the ceiling of the unsigned magnitude, so the result is the field floor. -/
private theorem binary_rational_floor_machine_computes (a : BinaryRationalWord) (ha : a.valid) :
    ∃ digits : Word, signedBinaryWordValue digits = ⌊a.value⌋ ∧
      digits.head? = some (decide (⌊a.value⌋ < 0)) ∧
      digits.length ≤ a.numerator.length + a.denominator.length + 2 ∧
      binaryRationalFloorMachine.computes a.wire digits := by
  obtain ⟨sign, num, hNum⟩ := List.exists_cons_of_ne_nil ha.1
  obtain ⟨adjusted, hAdjusted, hAdjustWidth, hAdjustRun⟩ :=
    binary_floor_numerator_machine_computes sign num a.denominator ha.2
  obtain ⟨magnitude, hMagWidth, hMagValue, hQuotient⟩ :=
    binary_floor_quotient_machine_computes false adjusted a.denominator ha.2
  rw [hAdjusted] at hMagValue
  have hPrepared := pair_output_machine_computes _ _ _ _ _ hAdjustRun
    (take_frame_payload_computes (sign :: num) a.denominator)
  have hMagnitude := compose_poly_machines_computes _ _ _ _ _ hPrepared hQuotient
  have hSign := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (sign :: num) a.denominator) (head_bit_machine_computes sign num)
  have hCompute := compose_poly_machines_computes _ _ _ _ _
    (concatenate_outputs_machine_computes hSign hMagnitude)
    (normalize_signed_binary_word_machine_computes sign magnitude)
  have hOutput : signedBinaryWordValue (normalizedSignedBinaryWord sign magnitude) = ⌊a.value⌋ := by
    rw [normalized_signed_binary_word_value]
    cases sign
    · simp only [signedBinaryWordValue, Bool.false_eq_true, ite_false, hMagValue,
        BinaryRationalWord.value, hNum, Int.cast_natCast, Rat.floor_natCast_div_natCast, Int.ofNat_ediv_ofNat]
    · have hFloor := floor_neg_nat_ratio (binaryWordValue num) (binaryWordValue a.denominator) ha.2
      simp only [signedBinaryWordValue, ite_true, Bool.false_eq_true, ite_false, hMagValue,
        BinaryRationalWord.value, hNum, Int.cast_neg, Int.cast_natCast, hFloor]
  refine ⟨normalizedSignedBinaryWord sign magnitude, hOutput, ?_, ?_, ?_⟩
  · rw [← hOutput]
    exact normalized_signed_binary_word_sign sign magnitude
  · change magnitude.length + 1 ≤ a.numerator.length + a.denominator.length + 2
    rw [hNum, List.length_cons, hMagWidth]
    omega
  · change binaryRationalFloorMachine.computes (slackContextWord a.numerator a.denominator) _
    rw [hNum]
    exact hCompute

private noncomputable def binaryRationalSqrtFloorMachine : PolyMachine :=
  let magnitude := composePolyMachines keepFrameContextMachine dropHeadMachine
  composePolyMachines (pairOutputMachine magnitude takeFramePayloadMachine) (binaryFloorQuotientMachine true)

/-- The unsigned square-root search also handles a signed rational field
whose value is nonnegative, including a zero with either stored sign. -/
private theorem binary_rational_sqrt_floor_machine_computes (a : BinaryRationalWord)
    (ha : a.valid) (hNonneg : 0 ≤ a.value) :
    ∃ digits : Word, binaryWordValue digits = (⌊a.value⌋ : ℤ).toNat.sqrt ∧
      digits.length + 1 = a.numerator.length ∧ binaryRationalSqrtFloorMachine.computes a.wire digits := by
  obtain ⟨sign, num, hNum⟩ := List.exists_cons_of_ne_nil ha.1
  have hDenQ : 0 < (binaryWordValue a.denominator : ℚ) := by exact_mod_cast ha.2
  have hInt : 0 ≤ signedBinaryWordValue a.numerator := by
    have hQ : 0 ≤ (signedBinaryWordValue a.numerator : ℚ) := by
      simpa only [zero_mul] using (le_div_iff₀ hDenQ).mp hNonneg
    exact_mod_cast hQ
  have hMagnitude : signedBinaryWordValue a.numerator = (binaryWordValue num : ℤ) := by
    rw [hNum] at hInt ⊢
    cases sign
    · rfl
    · change 0 ≤ -(binaryWordValue num : ℤ) at hInt
      change -(binaryWordValue num : ℤ) = (binaryWordValue num : ℤ)
      have hCast : 0 ≤ (binaryWordValue num : ℤ) := by positivity
      omega
  obtain ⟨digits, hLength, hValue, hSqrt⟩ :=
    binary_floor_quotient_machine_computes true num a.denominator ha.2
  have hInput := pair_output_machine_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes (sign :: num) a.denominator)
      (drop_head_machine_computes (sign :: num)))
    (take_frame_payload_computes (sign :: num) a.denominator)
  refine ⟨digits, ?_, by simp only [hLength, hNum, List.length_cons], ?_⟩
  · simp only [hValue, ite_true, BinaryRationalWord.value, hMagnitude, Int.cast_natCast,
      Rat.floor_natCast_div_natCast, Int.ofNat_ediv_ofNat, Int.toNat_natCast]
  · change binaryRationalSqrtFloorMachine.computes (slackContextWord a.numerator a.denominator) _
    rw [hNum]
    exact compose_poly_machines_computes _ _ _ _ _ hInput hSqrt

end BoundedWeights.ExactLP
