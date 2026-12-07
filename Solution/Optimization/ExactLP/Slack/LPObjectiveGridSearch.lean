module

public import Solution.Optimization.ExactLP.Slack.BinaryBoundarySearch
public import Solution.Optimization.ExactLP.Slack.LPObjectiveGridTest
import all Solution.Optimization.ExactLP.Slack.BinaryBoundarySearch
import all Solution.Optimization.ExactLP.Slack.LPObjectiveGridTest
import Solution.Optimization.ExactLP.Imports

/-! # Isolating the exact objective value with encoded feasibility queries -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private noncomputable def lpObjectivePrecisionTicksMachine : PolyMachine :=
  composePolyMachines listedObjectiveCoordinateLPEncoder lpPrecisionTicksMachine

private theorem lp_objective_precision_ticks_machine_computes (lp : ListedRationalLP) (hr : ListedLPRectangular lp) :
    lpObjectivePrecisionTicksMachine.computes (listedLPWord lp) (unaryNatWord (objectivePrecision lp)) :=
  compose_poly_machines_computes _ _ _ _ _ (listed_objective_coordinate_lp_encoder_computes lp hr)
    (lp_precision_ticks_machine_computes (listedLPWord (listedObjectiveCoordinateLP lp)))

private def objectiveGridSizingWord (p : ℕ) : Word :=
  slackContextWord (unaryNatWord (objectiveGridWidth p))
    (slackContextWord (unaryNatWord (objectiveGridExponent p)) (slackContextWord (objectiveGridBiasWord p) []))

private noncomputable def objectiveGridSizingMachine : PolyMachine :=
  let precision := mapWordMachine (fun b => [b]) []
  let one := mapWordMachine (fun _ => []) (unaryNatWord 1)
  let two := mapWordMachine (fun _ => []) (unaryNatWord 2)
  let three := mapWordMachine (fun _ => []) (unaryNatWord 3)
  let exponent := unarySumMachine (unaryProductMachine two precision) one
  let width := unarySumMachine (unaryProductMachine three precision) three
  let biasExponent := unarySumMachine precision exponent
  let power := composePolyMachines biasExponent naturalPowerOfTwoWordMachine
  let bias := composePolyMachines (composePolyMachines power keepFrameContextMachine) (addWordPrefixMachine [false])
  let endOfBias := pairOutputMachine bias (mapWordMachine (fun _ => []) [])
  pairOutputMachine width (pairOutputMachine exponent endOfBias)

private theorem objective_grid_sizing_machine_computes (p : ℕ) :
    objectiveGridSizingMachine.computes (unaryNatWord p) (objectiveGridSizingWord p) := by
  let input := unaryNatWord p
  have hPrecision := map_word_machine_computes (fun b => [b]) [] input
  rw [List.flatMap_singleton', List.append_nil] at hPrecision
  have hOne := constant_word_machine_computes input (unaryNatWord 1)
  have hTwo := constant_word_machine_computes input (unaryNatWord 2)
  have hThree := constant_word_machine_computes input (unaryNatWord 3)
  have hExponent := unary_sum_machine_computes (unary_product_machine_computes hTwo hPrecision) hOne
  have hWidth := unary_sum_machine_computes (unary_product_machine_computes hThree hPrecision) hThree
  have hBiasExponent := unary_sum_machine_computes hPrecision hExponent
  let m : ℕ := 2 ^ (p + objectiveGridExponent p)
  have hPower := compose_poly_machines_computes _ _ _ _ _ hBiasExponent
    (natural_power_of_two_word_machine_computes (p + objectiveGridExponent p))
  have hBits := keep_frame_context_machine_computes (Computability.encodeNat m) []
  rw [← nat_word_append_context, List.append_nil] at hBits
  have hBias := compose_poly_machines_computes _ _ _ _ _ (compose_poly_machines_computes _ _ _ _ _
    hPower hBits) (add_word_prefix_machine_computes [false] (Computability.encodeNat m))
  exact pair_output_machine_computes _ _ _ _ _ hWidth (pair_output_machine_computes _ _ _ _ _ hExponent
    (pair_output_machine_computes _ _ _ _ _ hBias (constant_word_machine_computes input [])))

private noncomputable def objectiveGridSetupWithMachine (precisionTicks : PolyMachine) : PolyMachine :=
  concatenateOutputsMachine (composePolyMachines precisionTicks objectiveGridSizingMachine) (mapWordMachine (fun b => [b]) [])

private theorem objective_grid_setup_with_machine_computes (precisionTicks : PolyMachine) (input : Word)
    (p : ℕ) (hPrecision : precisionTicks.computes input (unaryNatWord p)) :
    (objectiveGridSetupWithMachine precisionTicks).computes input
      (slackContextWord (unaryNatWord (objectiveGridWidth p)) (objectiveGridFrameWord p input)) := by
  have hSizing := compose_poly_machines_computes _ _ _ _ _ hPrecision
    (objective_grid_sizing_machine_computes p)
  have hCopy := map_word_machine_computes (fun b => [b]) [] input
  rw [List.flatMap_singleton', List.append_nil] at hCopy
  have hResult := concatenate_outputs_machine_computes hSizing hCopy
  have hBytes : objectiveGridSizingWord p ++ input =
      slackContextWord (unaryNatWord (objectiveGridWidth p)) (objectiveGridFrameWord p input) := by
    simp only [objectiveGridSizingWord, objectiveGridFrameWord, slackContextWord, List.append_assoc, List.cons_append,
      List.nil_append]
  rwa [hBytes] at hResult

private noncomputable def objectiveGridSetupMachine : PolyMachine :=
  objectiveGridSetupWithMachine lpObjectivePrecisionTicksMachine

private theorem objective_grid_setup_machine_computes (lp : ListedRationalLP) (hr : ListedLPRectangular lp) :
    let p := objectivePrecision lp
    objectiveGridSetupMachine.computes (listedLPWord lp)
      (slackContextWord (unaryNatWord (objectiveGridWidth p)) (objectiveGridParametersWord p lp)) :=
  objective_grid_setup_with_machine_computes _ _ _ (lp_objective_precision_ticks_machine_computes lp hr)

private theorem objective_grid_threshold_zero (p : ℕ) :
    objectiveGridThreshold p 0 = -(2 : ℚ) ^ p := by
  simp only [objectiveGridThreshold, Nat.cast_zero, zero_sub, dyadicGrid, pow_add, neg_div]
  rw [mul_div_cancel_right₀ _ (by positivity : (2 : ℚ) ^ objectiveGridExponent p ≠ 0)]

private theorem objective_grid_threshold_top (p : ℕ) :
    objectiveGridThreshold p (2 ^ objectiveGridWidth p) = 3 * (2 : ℚ) ^ p := by
  have hWidth : objectiveGridWidth p = (p + 2) + objectiveGridExponent p := by
    unfold objectiveGridWidth objectiveGridExponent
    omega
  unfold objectiveGridThreshold
  have hCast : (((2 ^ objectiveGridWidth p : ℕ) : ℚ)) = (2 : ℚ) ^ objectiveGridWidth p := by
    exact Nat.cast_pow _ _
  rw [hCast]
  simp only [hWidth, dyadicGrid, pow_add]
  have hD : (2 : ℚ) ^ objectiveGridExponent p ≠ 0 := by positivity
  field_simp
  ring

private theorem objective_grid_adjacent_gap (p index : ℕ) :
    objectiveGridThreshold p (index + 1) - objectiveGridThreshold p index = 1 / dyadicGrid (objectiveGridExponent p) := by
  simp only [objectiveGridThreshold, Nat.cast_add, Nat.cast_one]
  ring

private theorem objective_grid_gap_lt (p : ℕ) :
    1 / dyadicGrid (objectiveGridExponent p) < (1 : ℚ) / (((2 : ℕ) ^ p : ℕ) : ℚ) ^ 2 := by
  rw [div_lt_div_iff₀ (by unfold dyadicGrid; positivity) (by positivity), one_mul, one_mul]
  simp only [dyadicGrid, objectiveGridExponent, Nat.cast_pow, Nat.cast_ofNat, pow_succ', Nat.mul_comm 2 p, pow_mul (2 : ℚ) p 2]
  have h : 0 < ((2 : ℚ) ^ p) ^ 2 := by positivity
  linarith

private noncomputable def objectiveGridSearchWithMachine (precisionTicks compare : PolyMachine) : PolyMachine :=
  composePolyMachines (objectiveGridSetupWithMachine precisionTicks) (binaryBoundarySearchMachine compare)

private theorem objective_grid_search_with_machine_computes (precisionTicks compare : PolyMachine) (packet : Word)
    (p : ℕ) (t : ℚ) (hPrecision : precisionTicks.computes packet (unaryNatWord p))
    (hCheck : ∀ index : Word, compare.computes (slackContextWord index (objectiveGridFrameWord p packet))
      [decide (objectiveGridThreshold p (binaryWordValue index) ≤ t)])
    (hDen : t.den ≤ 2 ^ p) (hNum : t.num.natAbs ≤ 2 ^ p) :
    ∃ digits : Word, digits.length = objectiveGridWidth p ∧
      (objectiveGridSearchWithMachine precisionTicks compare).computes packet digits ∧
      let lo := objectiveGridThreshold p (binaryWordValue digits)
      let hi := objectiveGridThreshold p (binaryWordValue digits + 1)
      lo ≤ t ∧ t < hi ∧ ∀ q : ℚ, q.den ≤ 2 ^ p → lo ≤ q → q ≤ hi → q = t := by
  let test := fun i : ℕ => decide (objectiveGridThreshold p i ≤ t)
  obtain ⟨digits, hLen, hValue, hSearch⟩ := binary_boundary_search_machine_computes compare test
    (objectiveGridWidth p) (objectiveGridFrameWord p packet) hCheck
  obtain ⟨hLow, hHigh⟩ := abs_le.mp (rat_abs_le_of_numerator_le t (2 ^ p) hNum)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hLow hHigh
  have hBottom : test 0 = true := by
    dsimp only [test]
    rw [objective_grid_threshold_zero]
    exact decide_eq_true hLow
  have hTop : test (0 + 2 ^ objectiveGridWidth p) = false := by
    simp only [test, Nat.zero_add, objective_grid_threshold_top, decide_eq_false_iff_not, not_le]
    have hp : 0 < (2 : ℚ) ^ p := by positivity
    linarith
  obtain ⟨_, _, hBelow, hAbove⟩ := binary_search_boundary_spec test (objectiveGridWidth p) 0 hBottom hTop
  rw [← hValue] at hBelow hAbove
  have hLo : objectiveGridThreshold p (binaryWordValue digits) ≤ t := of_decide_eq_true hBelow
  have hHi : t < objectiveGridThreshold p (binaryWordValue digits + 1) :=
    lt_of_not_ge (of_decide_eq_false hAbove)
  refine ⟨digits, hLen, compose_poly_machines_computes _ _ _ _ _
    (objective_grid_setup_with_machine_computes precisionTicks packet p hPrecision) hSearch, hLo, hHi, ?_⟩
  intro q hq hQLo hQHi
  apply unique_bounded_denominator_in_interval _ _ (2 ^ p) _ hq hDen hQLo hQHi hLo hHi.le
  rw [objective_grid_adjacent_gap]
  exact objective_grid_gap_lt p

private noncomputable def lpObjectiveGridSearchMachine : PolyMachine :=
  objectiveGridSearchWithMachine lpObjectivePrecisionTicksMachine objectiveGridTestMachine

/-- On an encoded bounded nonempty LP, return a grid index whose adjacent
thresholds contain the exact optimum and isolate it among short fractions. -/
private theorem lp_objective_grid_search_machine_computes (lp : ListedRationalLP)
    (hr : ListedLPRectangular lp) (hb : ListedLPBounded lp) (hf : ∃ values, ListedLPFeasible lp values) :
    let p := objectivePrecision lp
    ∃ (digits : Word) (optimum : List ℚ), digits.length = objectiveGridWidth p ∧ ListedLPOptimal lp optimum ∧
      lpObjectiveGridSearchMachine.computes (listedLPWord lp) digits ∧
      let t := listedDot lp.1 optimum
      let lo := objectiveGridThreshold p (binaryWordValue digits)
      let hi := objectiveGridThreshold p (binaryWordValue digits + 1)
      t.den ≤ (2 : ℕ) ^ p ∧ lo ≤ t ∧ t < hi ∧
        ∀ q : ℚ, q.den ≤ (2 : ℕ) ^ p → lo ≤ q → q ≤ hi → q = t := by
  let p := objectivePrecision lp
  obtain ⟨optimum, hOpt, hDen, hNum⟩ := listed_lp_exists_bounded_objective lp hr hb hf
  obtain ⟨digits, hLen, hRun, hLo, hHi, hUnique⟩ := objective_grid_search_with_machine_computes
    lpObjectivePrecisionTicksMachine objectiveGridTestMachine (listedLPWord lp) p (listedDot lp.1 optimum)
    (lp_objective_precision_ticks_machine_computes lp hr) (objective_grid_test_machine_computes p lp hr hb optimum hOpt) hDen hNum
  exact ⟨digits, optimum, hLen, hOpt, hRun, hDen, hLo, hHi, hUnique⟩

private noncomputable def objectiveGridBracketAtMachine : PolyMachine :=
  let copy := mapWordMachine (fun b => [b]) []
  let lower := composePolyMachines (composePolyMachines copy objectiveGridThresholdInputMachine) keepFrameContextMachine
  let one := mapWordMachine (fun _ => []) [true]
  let successor := composePolyMachines (pairOutputMachine keepFrameContextMachine one) binaryWordAdditionMachine
  let upper := composePolyMachines
    (composePolyMachines (pairOutputMachine successor takeFramePayloadMachine) objectiveGridThresholdInputMachine)
    keepFrameContextMachine
  pairOutputMachine lower upper

private theorem objective_grid_bracket_frame_at_machine_computes (p : ℕ) (packet : Word) (index : Word) :
    objectiveGridBracketAtMachine.computes (slackContextWord index (objectiveGridFrameWord p packet))
      (slackContextWord (ratWord (objectiveGridThreshold p (binaryWordValue index)))
        (ratWord (objectiveGridThreshold p (binaryWordValue index + 1)))) := by
  let parameters := objectiveGridFrameWord p packet
  let input := slackContextWord index parameters
  let lo := objectiveGridThreshold p (binaryWordValue index)
  let hi := objectiveGridThreshold p (binaryWordValue index + 1)
  have hCopy := map_word_machine_computes (fun b => [b]) [] input
  rw [List.flatMap_singleton', List.append_nil] at hCopy
  have hLow := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hCopy (objective_grid_threshold_frame_machine_computes p packet index))
    (keep_frame_context_machine_computes (ratWord lo) packet)
  obtain ⟨next, _, hNext, hAdd⟩ := binary_word_addition_machine_computes index [true]
  have hIndex := keep_frame_context_machine_computes index parameters
  have hOne := constant_word_machine_computes input [true]
  have hSuccessor := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hIndex hOne) hAdd
  have hUpperInput := objective_grid_threshold_frame_machine_computes p packet next
  change binaryWordValue next = binaryWordValue index + 1 at hNext
  rw [hNext] at hUpperInput
  have hUpper := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hSuccessor
      (take_frame_payload_computes index parameters)) hUpperInput)
    (keep_frame_context_machine_computes (ratWord hi) packet)
  exact pair_output_machine_computes _ _ _ _ _ hLow hUpper

private theorem objective_grid_bracket_at_machine_computes (p : ℕ) (lp : ListedRationalLP) (index : Word) :
    objectiveGridBracketAtMachine.computes (slackContextWord index (objectiveGridParametersWord p lp))
      (slackContextWord (ratWord (objectiveGridThreshold p (binaryWordValue index)))
        (ratWord (objectiveGridThreshold p (binaryWordValue index + 1)))) :=
  objective_grid_bracket_frame_at_machine_computes p (listedLPWord lp) index

private noncomputable def objectiveGridBracketWithMachine (precisionTicks compare : PolyMachine) : PolyMachine :=
  let parameters := composePolyMachines (objectiveGridSetupWithMachine precisionTicks) takeFramePayloadMachine
  composePolyMachines (pairOutputMachine (objectiveGridSearchWithMachine precisionTicks compare) parameters)
    objectiveGridBracketAtMachine

private theorem objective_grid_bracket_with_machine_computes (precisionTicks compare : PolyMachine) (packet : Word)
    (p : ℕ) (t : ℚ) (hPrecision : precisionTicks.computes packet (unaryNatWord p))
    (hCheck : ∀ index : Word, compare.computes (slackContextWord index (objectiveGridFrameWord p packet))
      [decide (objectiveGridThreshold p (binaryWordValue index) ≤ t)])
    (hDen : t.den ≤ 2 ^ p) (hNum : t.num.natAbs ≤ 2 ^ p) :
    ∃ lo hi : ℚ, (objectiveGridBracketWithMachine precisionTicks compare).computes packet
        (slackContextWord (ratWord lo) (ratWord hi)) ∧ lo ≤ t ∧ t < hi ∧
      ∀ q : ℚ, q.den ≤ 2 ^ p → lo ≤ q → q ≤ hi → q = t := by
  obtain ⟨digits, _, hSearch, hLo, hHi, hUnique⟩ :=
    objective_grid_search_with_machine_computes precisionTicks compare packet p t hPrecision hCheck hDen hNum
  let lo := objectiveGridThreshold p (binaryWordValue digits)
  let hi := objectiveGridThreshold p (binaryWordValue digits + 1)
  have hParameters := compose_poly_machines_computes _ _ _ _ _
    (objective_grid_setup_with_machine_computes precisionTicks packet p hPrecision)
    (take_frame_payload_computes (unaryNatWord (objectiveGridWidth p)) (objectiveGridFrameWord p packet))
  exact ⟨lo, hi, compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hSearch hParameters)
    (objective_grid_bracket_frame_at_machine_computes p packet digits), hLo, hHi, hUnique⟩

private noncomputable def lpObjectiveBracketMachine : PolyMachine :=
  objectiveGridBracketWithMachine lpObjectivePrecisionTicksMachine objectiveGridTestMachine

/-- Expose the two canonical endpoints for rational reconstruction. -/
private theorem lp_objective_bracket_machine_computes (lp : ListedRationalLP)
    (hr : ListedLPRectangular lp) (hb : ListedLPBounded lp) (hf : ∃ values, ListedLPFeasible lp values) :
    let bound : ℕ := 2 ^ objectivePrecision lp
    ∃ (optimum : List ℚ) (lo hi : ℚ), ListedLPOptimal lp optimum ∧
      lpObjectiveBracketMachine.computes (listedLPWord lp) (slackContextWord (ratWord lo) (ratWord hi)) ∧
      let t := listedDot lp.1 optimum
      t.den ≤ bound ∧ lo ≤ t ∧ t < hi ∧ hi - lo < (1 : ℚ) / (bound : ℚ) ^ 2 ∧
        ∀ q : ℚ, q.den ≤ bound → lo ≤ q → q ≤ hi → q = t := by
  let p := objectivePrecision lp
  obtain ⟨digits, optimum, _, hOpt, hSearch, hDen, hLo, hHi, hUnique⟩ := lp_objective_grid_search_machine_computes lp hr hb hf
  let lo := objectiveGridThreshold p (binaryWordValue digits)
  let hi := objectiveGridThreshold p (binaryWordValue digits + 1)
  have hParameters := compose_poly_machines_computes _ _ _ _ _ (objective_grid_setup_machine_computes lp hr)
    (take_frame_payload_computes (unaryNatWord (objectiveGridWidth p)) (objectiveGridParametersWord p lp))
  refine ⟨optimum, lo, hi, hOpt, compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hSearch hParameters) (objective_grid_bracket_at_machine_computes p lp digits),
    hDen, hLo, hHi, ?_, hUnique⟩
  change objectiveGridThreshold p (binaryWordValue digits + 1) - objectiveGridThreshold p (binaryWordValue digits) < _
  rw [objective_grid_adjacent_gap]
  exact objective_grid_gap_lt p

end BoundedWeights.ExactLP
