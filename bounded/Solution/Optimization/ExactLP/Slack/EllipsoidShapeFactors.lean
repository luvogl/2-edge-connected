module

public import Solution.Optimization.ExactLP.Slack.BinaryEllipsoidSlot
import all Solution.Optimization.ExactLP.Slack.BinaryEllipsoidSlot
import Solution.Optimization.ExactLP.Imports

/-! # Shared rational coefficients in the ellipsoid shape update -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private noncomputable def unaryNatToBinaryRationalMachine : PolyMachine :=
  let magnitude := composePolyMachines countFlagsMachine keepFrameContextMachine
  let numerator := composePolyMachines magnitude (addWordPrefixMachine [false])
  pairOutputMachine numerator (mapWordMachine (fun _ => []) (Computability.encodeNat 1))

private theorem unary_nat_to_binary_rational_machine_computes (n : ℕ) :
    unaryNatToBinaryRationalMachine.computes (unaryNatWord n) (binaryRationalWordOfRat (n : ℚ)).wire := by
  have hBits := keep_frame_context_machine_computes (Computability.encodeNat n) []
  rw [← nat_word_append_context, List.append_nil] at hBits
  have hMagnitude := compose_poly_machines_computes _ _ _ _ _ (count_unary_nat_word_machine_computes n) hBits
  have hNumerator := compose_poly_machines_computes _ _ _ _ _ hMagnitude
    (add_word_prefix_machine_computes [false] (Computability.encodeNat n))
  have h := pair_output_machine_computes _ _ _ _ _ hNumerator
    (constant_word_machine_computes (unaryNatWord n) (Computability.encodeNat 1))
  simpa only [unaryNatToBinaryRationalMachine, BinaryRationalWord.wire, binaryRationalWordOfRat, rationalNumeratorBits,
    rationalDenominatorBits, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, Int.natCast_nonneg,
    not_lt_of_ge, decide_false, List.singleton_append] using h

private def ellipsoidShapeFactorsInputWord (n : ℕ) (inflation quadratic : BinaryRationalWord) : Word :=
  slackContextWord (unaryNatWord n) (slackContextWord inflation.wire quadratic.wire)

private noncomputable def ellipsoidShapeFactorsMachine : PolyMachine :=
  let n := composePolyMachines keepFrameContextMachine unaryNatToBinaryRationalMachine
  let one := mapWordMachine (fun _ => []) (binaryRationalWordOfRat 1).wire
  let two := mapWordMachine (fun _ => []) (binaryRationalWordOfRat 2).wire
  let add a b := composePolyMachines (pairOutputMachine a b) (binaryRationalAddSubMachine false)
  let mul a b := composePolyMachines (pairOutputMachine a b) binaryRationalMultiplicationMachine
  let div a b := composePolyMachines (pairOutputMachine a b) binaryRationalDivisionMachine
  let quadratic := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let projection := div (div two (add n one)) quadratic
  let nSquared := mul n n
  let denom := composePolyMachines (pairOutputMachine nSquared one) (binaryRationalAddSubMachine true)
  let inflation := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let stretch := add one inflation
  let scale := mul (mul stretch stretch) (div nSquared denom)
  pairOutputMachine projection scale

/-- The same projection coefficient and inflation factor are used at every
entry of the updated shape. -/
private theorem ellipsoid_shape_factors_machine_computes (n : ℕ) (hn : 2 ≤ n)
    (inflation quadratic : BinaryRationalWord) (hInflation : inflation.valid)
    (hQuadratic : quadratic.valid) (hd : quadratic.value ≠ 0) :
    ∃ (projection scale : BinaryRationalWord), projection.valid ∧ scale.valid ∧
      projection.value = (2 / ((n : ℚ) + 1)) / quadratic.value ∧
      scale.value = (1 + inflation.value) ^ 2 * ((n : ℚ) ^ 2 / ((n : ℚ) ^ 2 - 1)) ∧
      ellipsoidShapeFactorsMachine.computes (ellipsoidShapeFactorsInputWord n inflation quadratic)
        (slackContextWord projection.wire scale.wire) := by
  let nWord := binaryRationalWordOfRat (n : ℚ)
  let one := binaryRationalWordOfRat 1
  let two := binaryRationalWordOfRat 2
  let payload := slackContextWord inflation.wire quadratic.wire
  let input := ellipsoidShapeFactorsInputWord n inflation quadratic
  have hN := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (unaryNatWord n) payload) (unary_nat_to_binary_rational_machine_computes n)
  have hOne := constant_word_machine_computes input one.wire
  have hTwo := constant_word_machine_computes input two.wire
  have hNv := binary_rational_word_of_rat_valid (n : ℚ)
  have hOnev := binary_rational_word_of_rat_valid 1
  have hTwov := binary_rational_word_of_rat_valid 2
  have hNVal : nWord.value = (n : ℚ) := binary_rational_word_of_rat_value _
  have hOneVal : one.value = 1 := binary_rational_word_of_rat_value _
  have hTwoVal : two.value = 2 := binary_rational_word_of_rat_value _
  obtain ⟨nPlus, hNPlus, _, hNPlusVal, _, _, hNPlusRun⟩ :=
    binary_rational_add_sub_machine_computes false nWord one hNv hOnev
  have hNPlusEq : nPlus.value = (n : ℚ) + 1 := by
    simpa only [Bool.false_eq_true, ite_false, hNVal, hOneVal] using hNPlusVal
  have hNPlusNe : nPlus.value ≠ 0 := by rw [hNPlusEq]; positivity
  obtain ⟨ratio, hRatio, _, hRatioVal, _, _, hRatioRun⟩ :=
    binary_rational_division_machine_computes two nPlus hTwov hNPlus hNPlusNe
  obtain ⟨projection, hProjection, _, hProjectionVal, _, _, hProjectionRun⟩ :=
    binary_rational_division_machine_computes ratio quadratic hRatio hQuadratic hd
  have hPayload := take_frame_payload_computes (unaryNatWord n) payload
  have hQuad := compose_poly_machines_computes _ _ _ _ _ hPayload
    (take_frame_payload_computes inflation.wire quadratic.wire)
  have hAdd := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hN hOne) hNPlusRun
  have hRatioCompute := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hTwo hAdd) hRatioRun
  have hProjectionCompute := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hRatioCompute hQuad) hProjectionRun
  obtain ⟨square, hSquare, _, hSquareVal, _, _, hSquareRun⟩ :=
    binary_rational_multiplication_machine_computes nWord nWord hNv hNv
  have hSquareEq : square.value = (n : ℚ) ^ 2 := by rw [hSquareVal, hNVal, pow_two]
  obtain ⟨denom, hDenom, _, hDenomVal, _, _, hDenomRun⟩ :=
    binary_rational_add_sub_machine_computes true square one hSquare hOnev
  have hDenomEq : denom.value = (n : ℚ) ^ 2 - 1 := by simpa only [ite_true, hSquareEq, hOneVal] using hDenomVal
  have hDenomNe : denom.value ≠ 0 := by
    rw [hDenomEq]
    have hnQ : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    nlinarith
  obtain ⟨transverse, hTransverse, _, hTransverseVal, _, _, hTransverseRun⟩ :=
    binary_rational_division_machine_computes square denom hSquare hDenom hDenomNe
  obtain ⟨stretch, hStretch, _, hStretchVal, _, _, hStretchRun⟩ :=
    binary_rational_add_sub_machine_computes false one inflation hOnev hInflation
  obtain ⟨stretchSq, hStretchSq, _, hStretchSqVal, _, _, hStretchSqRun⟩ :=
    binary_rational_multiplication_machine_computes stretch stretch hStretch hStretch
  obtain ⟨scale, hScale, _, hScaleVal, _, _, hScaleRun⟩ :=
    binary_rational_multiplication_machine_computes stretchSq transverse hStretchSq hTransverse
  have hSquareCompute := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hN hN) hSquareRun
  have hDenomCompute := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hSquareCompute hOne) hDenomRun
  have hTransverseCompute := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hSquareCompute hDenomCompute) hTransverseRun
  have hInflationInput := compose_poly_machines_computes _ _ _ _ _ hPayload
    (keep_frame_context_machine_computes inflation.wire quadratic.wire)
  have hStretchCompute := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hOne hInflationInput) hStretchRun
  have hStretchSqCompute := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hStretchCompute hStretchCompute) hStretchSqRun
  have hScaleCompute := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hStretchSqCompute hTransverseCompute) hScaleRun
  refine ⟨projection, scale, hProjection, hScale, ?_, ?_,
    pair_output_machine_computes _ _ _ _ _ hProjectionCompute hScaleCompute⟩
  · rw [hProjectionVal, hRatioVal, hTwoVal, hNPlusEq]
  · simp only [hScaleVal, hStretchSqVal, hStretchVal, Bool.false_eq_true, ite_false, hOneVal, hTransverseVal,
      hSquareEq, hDenomEq, ← pow_two]

end BoundedWeights.ExactLP
