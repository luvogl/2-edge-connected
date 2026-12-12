module

public import Solution.Optimization.ExactLP.Slack.BinaryDyadicEncoding
public import Solution.Optimization.ExactLP.Slack.BinaryLPFeasibility
public import Solution.Optimization.ExactLP.Slack.LPObjectiveThreshold
import all Solution.Optimization.ExactLP.Slack.BinaryDyadicEncoding
import all Solution.Optimization.ExactLP.Slack.BinaryLPFeasibility
import all Solution.Optimization.ExactLP.Slack.LPObjectiveThreshold
import Solution.Optimization.ExactLP.Imports

/-! # Compare a dyadic grid point with the exact LP optimum -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def objectiveGridExponent (p : ℕ) : ℕ := 2 * p + 1
private def objectiveGridWidth (p : ℕ) : ℕ := 3 * p + 3

private def objectiveGridThreshold (p index : ℕ) : ℚ :=
  ((index : ℚ) - ((2 : ℚ) ^ (p + objectiveGridExponent p))) / dyadicGrid (objectiveGridExponent p)

private def objectiveGridBiasWord (p : ℕ) : Word :=
  false :: Computability.encodeNat (2 ^ (p + objectiveGridExponent p))

private def objectiveGridFrameWord (p : ℕ) (payload : Word) : Word :=
  slackContextWord (unaryNatWord (objectiveGridExponent p)) (slackContextWord (objectiveGridBiasWord p) payload)

private def objectiveGridParametersWord (p : ℕ) (lp : ListedRationalLP) : Word :=
  objectiveGridFrameWord p (listedLPWord lp)

private noncomputable def objectiveGridThresholdInputMachine : PolyMachine :=
  let index := composePolyMachines keepFrameContextMachine (addWordPrefixMachine [false])
  let parameters := takeFramePayloadMachine
  let exponent := composePolyMachines parameters keepFrameContextMachine
  let payload := composePolyMachines parameters takeFramePayloadMachine
  let bias := composePolyMachines payload keepFrameContextMachine
  let lp := composePolyMachines payload takeFramePayloadMachine
  let signed := composePolyMachines (pairOutputMachine index bias) (signedBinaryAddSubMachine true)
  let threshold := composePolyMachines (pairOutputMachine exponent signed) canonicalDyadicRationalMachine
  pairOutputMachine threshold lp

private theorem objective_grid_threshold_frame_machine_computes (p : ℕ) (packet : Word) (index : Word) :
    objectiveGridThresholdInputMachine.computes (slackContextWord index (objectiveGridFrameWord p packet))
      (slackContextWord (ratWord (objectiveGridThreshold p (binaryWordValue index))) packet) := by
  let exponent := objectiveGridExponent p
  let bias := objectiveGridBiasWord p
  let payload := slackContextWord bias packet
  let parameters := objectiveGridFrameWord p packet
  have hIndex := compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes index parameters)
    (add_word_prefix_machine_computes [false] index)
  have hParameters := take_frame_payload_computes index parameters
  have hExponent := compose_poly_machines_computes _ _ _ _ _ hParameters (keep_frame_context_machine_computes (unaryNatWord exponent) payload)
  have hPayload := compose_poly_machines_computes _ _ _ _ _ hParameters (take_frame_payload_computes (unaryNatWord exponent) payload)
  have hBias := compose_poly_machines_computes _ _ _ _ _ hPayload (keep_frame_context_machine_computes bias packet)
  have hLP := compose_poly_machines_computes _ _ _ _ _ hPayload (take_frame_payload_computes bias packet)
  obtain ⟨signed, _, hSign, hValue, hSubtract⟩ := signed_binary_add_sub_machine_computes true (false :: index) bias
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
  obtain ⟨sign, digits, hSigned⟩ := List.exists_cons_of_ne_nil (signed_word_ne_nil_of_sign hSign)
  have hMantissa : (signedBinaryWordValue (sign :: digits) : ℚ) / dyadicGrid exponent =
      objectiveGridThreshold p (binaryWordValue index) := by
    rw [← hSigned, hValue]
    simp only [ite_true, signedBinaryWordValue, Bool.false_eq_true, ite_false, bias, objectiveGridBiasWord,
      binary_word_value_encode, Int.cast_sub, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, objectiveGridThreshold, exponent]
    push_cast
    rfl
  have hEncode := canonical_dyadic_rational_machine_computes exponent sign digits
  rw [hMantissa, ← hSigned] at hEncode
  have hShifted := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hIndex hBias) hSubtract
  have hThreshold := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hExponent hShifted) hEncode
  exact pair_output_machine_computes _ _ _ _ _ hThreshold hLP

private theorem objective_grid_threshold_input_machine_computes (p : ℕ) (lp : ListedRationalLP) (index : Word) :
    objectiveGridThresholdInputMachine.computes (slackContextWord index (objectiveGridParametersWord p lp))
      (slackContextWord (ratWord (objectiveGridThreshold p (binaryWordValue index))) (listedLPWord lp)) :=
  objective_grid_threshold_frame_machine_computes p (listedLPWord lp) index

private noncomputable def objectiveGridTestMachine : PolyMachine :=
  composePolyMachines objectiveGridThresholdInputMachine
    (composePolyMachines listedLPObjectiveFloorEncoder binaryBoundedLPFeasibleMachine)

/-- The verified feasibility machine compares the grid point with the exact
optimum, including equality at an LP vertex. -/
private theorem objective_grid_test_machine_computes (p : ℕ) (lp : ListedRationalLP)
    (hr : ListedLPRectangular lp) (hb : ListedLPBounded lp) (optimum : List ℚ) (hOpt : ListedLPOptimal lp optimum)
    (index : Word) :
    objectiveGridTestMachine.computes (slackContextWord index (objectiveGridParametersWord p lp))
      [decide (objectiveGridThreshold p (binaryWordValue index) ≤ listedDot lp.1 optimum)] :=
  compose_poly_machines_computes _ _ _ _ _ (objective_grid_threshold_input_machine_computes p lp index)
    (objective_floor_comparison_computes binaryBoundedLPFeasibleMachine binary_bounded_lp_feasible_machine_correct
      lp hr hb (objectiveGridThreshold p (binaryWordValue index)) optimum hOpt)

end BoundedWeights.ExactLP
