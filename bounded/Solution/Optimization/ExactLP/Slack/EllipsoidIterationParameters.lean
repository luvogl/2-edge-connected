module

public import Solution.Optimization.ExactLP.Slack.EllipsoidPrecision
public import Solution.Optimization.ExactLP.Slack.EllipsoidProgress
public import Solution.Optimization.ExactLP.Slack.LPFeasibilityParameters
import all Solution.Optimization.ExactLP.Slack.EllipsoidPrecision
import all Solution.Optimization.ExactLP.Slack.EllipsoidProgress
import all Solution.Optimization.ExactLP.Slack.LPFeasibilityParameters
import Solution.Optimization.ExactLP.Imports

/-! # Machine computation of the ellipsoid loop parameters -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private noncomputable def listedLPDimensionTicksMachine : PolyMachine :=
  composePolyMachines listedLPFieldsMachine keepFrameContextMachine

private theorem listed_lp_dimension_ticks_machine_computes (lp : ListedRationalLP) :
    listedLPDimensionTicksMachine.computes (listedLPWord lp) (unaryNatWord lp.1.length) :=
  compose_poly_machines_computes _ _ _ _ _ (listed_lp_fields_machine_computes lp)
    (keep_frame_context_machine_computes (unaryNatWord lp.1.length)
      (slackContextWord (unaryNatWord lp.2.length) ((listedLPRecords lp).flatMap ratWord)))

private noncomputable def ellipsoidOuterExponentTicksMachine : PolyMachine :=
  unarySumMachine (unarySumMachine lpPrecisionTicksMachine listedLPDimensionTicksMachine)
    (mapWordMachine (fun _ => []) (unaryNatWord 1))

private theorem ellipsoid_outer_exponent_ticks_machine_computes (lp : ListedRationalLP) :
    ellipsoidOuterExponentTicksMachine.computes (listedLPWord lp)
      (unaryNatWord (lpEllipsoidOuterExponent (listedLPWord lp).length lp.1.length)) :=
  unary_sum_machine_computes
    (unary_sum_machine_computes (lp_precision_ticks_machine_computes _) (listed_lp_dimension_ticks_machine_computes lp))
    (constant_word_machine_computes _ (unaryNatWord 1))

private noncomputable def ellipsoidInnerExponentTicksMachine : PolyMachine :=
  let tolerance := unarySumMachine gapExponentTicksMachine (mapWordMachine (fun _ => []) (unaryNatWord 2))
  unarySumMachine (unarySumMachine tolerance unaryLengthMachine) listedLPDimensionTicksMachine

private theorem ellipsoid_inner_exponent_ticks_machine_computes (lp : ListedRationalLP) :
    ellipsoidInnerExponentTicksMachine.computes (listedLPWord lp)
      (unaryNatWord (lpEllipsoidInnerExponent (listedLPWord lp).length lp.1.length)) :=
  unary_sum_machine_computes
    (unary_sum_machine_computes
      (unary_sum_machine_computes (gap_exponent_ticks_machine_computes _)
        (constant_word_machine_computes _ (unaryNatWord 2)))
      (unary_length_machine_computes _))
    (listed_lp_dimension_ticks_machine_computes lp)

private noncomputable def ellipsoidCutCountMachine : PolyMachine :=
  let n := listedLPDimensionTicksMachine
  let one := mapWordMachine (fun _ => []) (unaryNatWord 1)
  let four := mapWordMachine (fun _ => []) (unaryNatWord 4)
  let scale := unaryProductMachine (unaryProductMachine four n) (unarySumMachine n one)
  let exponents := unarySumMachine (unarySumMachine ellipsoidOuterExponentTicksMachine ellipsoidInnerExponentTicksMachine) one
  unaryProductMachine scale exponents

private theorem ellipsoid_cut_count_machine_computes (lp : ListedRationalLP) :
    ellipsoidCutCountMachine.computes (listedLPWord lp)
      (unaryNatWord (lpEllipsoidCutCount (listedLPWord lp).length lp.1.length)) := by
  have hn := listed_lp_dimension_ticks_machine_computes lp
  have hOne := constant_word_machine_computes (listedLPWord lp) (unaryNatWord 1)
  have hFour := constant_word_machine_computes (listedLPWord lp) (unaryNatWord 4)
  have hScale := unary_product_machine_computes (unary_product_machine_computes hFour hn)
    (unary_sum_machine_computes hn hOne)
  have hExponents := unary_sum_machine_computes (unary_sum_machine_computes
    (ellipsoid_outer_exponent_ticks_machine_computes lp) (ellipsoid_inner_exponent_ticks_machine_computes lp)) hOne
  exact unary_product_machine_computes hScale hExponents

private noncomputable def ellipsoidInflationExponentTicksMachine : PolyMachine :=
  let two := mapWordMachine (fun _ => []) (unaryNatWord 2)
  let four := mapWordMachine (fun _ => []) (unaryNatWord 4)
  unarySumMachine (unaryProductMachine two listedLPDimensionTicksMachine) four

private theorem ellipsoid_inflation_exponent_ticks_machine_computes (lp : ListedRationalLP) :
    ellipsoidInflationExponentTicksMachine.computes (listedLPWord lp)
      (unaryNatWord (ellipsoidInflationExponent lp.1.length)) :=
  unary_sum_machine_computes
    (unary_product_machine_computes (constant_word_machine_computes _ _) (listed_lp_dimension_ticks_machine_computes lp))
    (constant_word_machine_computes _ _)

private noncomputable def ellipsoidGridExponentTicksMachine : PolyMachine :=
  let one := mapWordMachine (fun _ => []) (unaryNatWord 1)
  let two := mapWordMachine (fun _ => []) (unaryNatWord 2)
  let twiceSteps := unaryProductMachine two (unarySumMachine ellipsoidCutCountMachine one)
  unarySumMachine (unarySumMachine twiceSteps ellipsoidInflationExponentTicksMachine)
    (unarySumMachine listedLPDimensionTicksMachine one)

private theorem ellipsoid_grid_exponent_ticks_machine_computes (lp : ListedRationalLP) :
    ellipsoidGridExponentTicksMachine.computes (listedLPWord lp)
      (unaryNatWord (ellipsoidGridExponent lp.1.length (lpEllipsoidCutCount (listedLPWord lp).length lp.1.length))) := by
  have hOne := constant_word_machine_computes (listedLPWord lp) (unaryNatWord 1)
  have hTwo := constant_word_machine_computes (listedLPWord lp) (unaryNatWord 2)
  have hTwiceSteps := unary_product_machine_computes hTwo
    (unary_sum_machine_computes (ellipsoid_cut_count_machine_computes lp) hOne)
  exact unary_sum_machine_computes
    (unary_sum_machine_computes hTwiceSteps (ellipsoid_inflation_exponent_ticks_machine_computes lp))
    (unary_sum_machine_computes (listed_lp_dimension_ticks_machine_computes lp) hOne)

private noncomputable def integerPowerOfTwoRatWordMachine : PolyMachine :=
  concatenateOutputsMachine
    (composePolyMachines naturalPowerOfTwoWordMachine (addWordPrefixMachine [false]))
    (mapWordMachine (fun _ => []) (natWord 1))

private theorem integer_power_of_two_rat_word_machine_computes (k : ℕ) :
    integerPowerOfTwoRatWordMachine.computes (unaryNatWord k) (ratWord ((2 : ℚ) ^ k)) := by
  have hNat := natural_power_of_two_word_machine_computes k
  have hSign := compose_poly_machines_computes _ _ _ _ _ hNat
    (add_word_prefix_machine_computes [false] (natWord ((2 : ℕ) ^ k)))
  have h := concatenate_outputs_machine_computes hSign
    (constant_word_machine_computes (unaryNatWord k) (natWord 1))
  have hCast : (((2 : ℕ) ^ k : ℕ) : ℚ) = (2 : ℚ) ^ k := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [← hCast]
  simpa only [integerPowerOfTwoRatWordMachine, ratWord, intWord, Rat.num_natCast, Rat.den_natCast,
    Int.natAbs_natCast, Int.natCast_nonneg, not_lt_of_ge, decide_false, List.singleton_append,
    List.cons_append, List.nil_append] using h

private def ellipsoidLoopParametersWord (lp : ListedRationalLP) : Word :=
  let L := (listedLPWord lp).length
  let n := lp.1.length
  let steps := lpEllipsoidCutCount L n
  slackContextWord (robustFeasibilityInputWord lp)
    (slackContextWord (unaryNatWord steps)
      (slackContextWord (ratWord (((2 : ℚ) ^ lpEllipsoidOuterExponent L n) ^ 2))
        (slackContextWord (unaryNatWord (ellipsoidGridExponent n steps)) (ratWord (ellipsoidInflation n)))))

private noncomputable def ellipsoidLoopParametersMachine : PolyMachine :=
  let twice := mapWordMachine (fun _ => []) (unaryNatWord 2)
  let diagonalExponent := unaryProductMachine ellipsoidOuterExponentTicksMachine twice
  let diagonal := composePolyMachines diagonalExponent integerPowerOfTwoRatWordMachine
  let inflation := composePolyMachines ellipsoidInflationExponentTicksMachine inversePowerOfTwoWordMachine
  pairOutputMachine robustFeasibilityParametersMachine
    (pairOutputMachine ellipsoidCutCountMachine
      (pairOutputMachine diagonal (pairOutputMachine ellipsoidGridExponentTicksMachine inflation)))

/-- Compute the exact starting diagonal, cut budget, and fixed precision from the LP encoding. -/
private theorem ellipsoid_loop_parameters_machine_computes (lp : ListedRationalLP) :
    ellipsoidLoopParametersMachine.computes (listedLPWord lp) (ellipsoidLoopParametersWord lp) := by
  have hExponent := unary_product_machine_computes (ellipsoid_outer_exponent_ticks_machine_computes lp)
    (constant_word_machine_computes (listedLPWord lp) (unaryNatWord 2))
  have hDiagonal := compose_poly_machines_computes _ _ _ _ _ hExponent
    (integer_power_of_two_rat_word_machine_computes (lpEllipsoidOuterExponent (listedLPWord lp).length lp.1.length * 2))
  rw [pow_mul] at hDiagonal
  have hInflation := compose_poly_machines_computes _ _ _ _ _ (ellipsoid_inflation_exponent_ticks_machine_computes lp)
    (inverse_power_of_two_word_machine_computes (ellipsoidInflationExponent lp.1.length))
  rw [one_div, show ((2 : ℚ) ^ ellipsoidInflationExponent lp.1.length)⁻¹ =
    ellipsoidInflation lp.1.length from rfl] at hInflation
  have hPrecision := pair_output_machine_computes _ _ _ _ _
    (ellipsoid_grid_exponent_ticks_machine_computes lp) hInflation
  exact pair_output_machine_computes _ _ _ _ _ (robust_feasibility_parameters_machine_computes lp)
    (pair_output_machine_computes _ _ _ _ _ (ellipsoid_cut_count_machine_computes lp)
      (pair_output_machine_computes _ _ _ _ _ hDiagonal hPrecision))

private theorem lp_ellipsoid_cut_count_polynomially_bounded :
    ∃ bound : Polynomial ℕ, ∀ lp : ListedRationalLP,
      lpEllipsoidCutCount (listedLPWord lp).length lp.1.length ≤ bound.eval (listedLPWord lp).length := by
  refine ⟨polyMachineOutputBound ellipsoidCutCountMachine, fun lp => ?_⟩
  have h := poly_machine_output_length _ _ _ (ellipsoid_cut_count_machine_computes lp)
  simpa only [unaryNatWord, List.length_replicate] using h

private theorem lp_ellipsoid_grid_exponent_polynomially_bounded :
    ∃ bound : Polynomial ℕ, ∀ lp : ListedRationalLP,
      ellipsoidGridExponent lp.1.length (lpEllipsoidCutCount (listedLPWord lp).length lp.1.length) ≤
        bound.eval (listedLPWord lp).length := by
  refine ⟨polyMachineOutputBound ellipsoidGridExponentTicksMachine, fun lp => ?_⟩
  have h := poly_machine_output_length _ _ _ (ellipsoid_grid_exponent_ticks_machine_computes lp)
  simpa only [unaryNatWord, List.length_replicate] using h

end BoundedWeights.ExactLP
