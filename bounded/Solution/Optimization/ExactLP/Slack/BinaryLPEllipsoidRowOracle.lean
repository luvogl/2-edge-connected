module

public import Solution.Optimization.ExactLP.Slack.BinaryLPQueryPreparation
import all Solution.Optimization.ExactLP.Slack.BinaryLPQueryPreparation
import Solution.Optimization.ExactLP.Imports

/-! # Finding a violated row directly from the encoded ellipsoid state -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private noncomputable def ellipsoidSlotWidthTicksMachine : PolyMachine :=
  let two := mapWordMachine (fun _ => []) (unaryNatWord 2)
  let radiusAndSteps := unarySumMachine ellipsoidOuterExponentTicksMachine ellipsoidCutCountMachine
  unarySumMachine (unarySumMachine ellipsoidGridExponentTicksMachine (unaryProductMachine two radiusAndSteps)) two

private theorem ellipsoid_slot_width_ticks_machine_computes (lp : ListedRationalLP) :
    let L := (listedLPWord lp).length
    let n := lp.1.length
    let steps := lpEllipsoidCutCount L n
    let grid := ellipsoidGridExponent n steps
    ellipsoidSlotWidthTicksMachine.computes (listedLPWord lp)
      (unaryNatWord (ellipsoidSlotWidth grid (lpEllipsoidOuterExponent L n) steps)) := by
  have hTwo := constant_word_machine_computes (listedLPWord lp) (unaryNatWord 2)
  have hScale := unary_product_machine_computes hTwo (unary_sum_machine_computes
    (ellipsoid_outer_exponent_ticks_machine_computes lp) (ellipsoid_cut_count_machine_computes lp))
  exact unary_sum_machine_computes (unary_sum_machine_computes (ellipsoid_grid_exponent_ticks_machine_computes lp) hScale) hTwo

private noncomputable def binaryLPEllipsoidQueryInputMachine : PolyMachine :=
  let parameters := takeFramePayloadMachine
  let robust := composePolyMachines parameters keepFrameContextMachine
  let lp := composePolyMachines robust keepFrameContextMachine
  let width := composePolyMachines lp ellipsoidSlotWidthTicksMachine
  let afterRobust := composePolyMachines parameters takeFramePayloadMachine
  let afterSteps := composePolyMachines afterRobust takeFramePayloadMachine
  let afterDiagonal := composePolyMachines afterSteps takeFramePayloadMachine
  let grid := composePolyMachines afterDiagonal keepFrameContextMachine
  let center := pairOutputMachine grid (pairOutputMachine width keepFrameContextMachine)
  pairOutputMachine center robust

private theorem binary_lp_ellipsoid_query_input_machine_computes (lp : ListedRationalLP) (state : Word) :
    let L := (listedLPWord lp).length
    let n := lp.1.length
    let steps := lpEllipsoidCutCount L n
    let grid := ellipsoidGridExponent n steps
    let width := ellipsoidSlotWidth grid (lpEllipsoidOuterExponent L n) steps
    binaryLPEllipsoidQueryInputMachine.computes (slackContextWord state (ellipsoidLoopParametersWord lp))
      (slackContextWord (ellipsoidSlotAccessWord grid width state) (robustFeasibilityInputWord lp)) := by
  let L := (listedLPWord lp).length
  let n := lp.1.length
  let steps := lpEllipsoidCutCount L n
  let grid := ellipsoidGridExponent n steps
  let robust := robustFeasibilityInputWord lp
  let diagonal := ratWord (((2 : ℚ) ^ lpEllipsoidOuterExponent L n) ^ 2)
  let inflation := ratWord (ellipsoidInflation n)
  let afterDiagonal := slackContextWord (unaryNatWord grid) inflation
  let afterSteps := slackContextWord diagonal afterDiagonal
  let afterRobust := slackContextWord (unaryNatWord steps) afterSteps
  let parameters := ellipsoidLoopParametersWord lp
  have hParameters := take_frame_payload_computes state parameters
  have hRobust := compose_poly_machines_computes _ _ _ _ _ hParameters (keep_frame_context_machine_computes robust afterRobust)
  have hLP := compose_poly_machines_computes _ _ _ _ _ hRobust
    (keep_frame_context_machine_computes (listedLPWord lp)
      (slackContextWord (ratWord ((feasibilityBoxRadius L : ℚ) + 1))
        (slackContextWord (ratWord (feasibilityTolerance L)) (ratWord (feasibilityInnerRadius L n)))))
  have hWidth := compose_poly_machines_computes _ _ _ _ _ hLP (ellipsoid_slot_width_ticks_machine_computes lp)
  have hAfterRobust := compose_poly_machines_computes _ _ _ _ _ hParameters (take_frame_payload_computes robust afterRobust)
  have hAfterSteps := compose_poly_machines_computes _ _ _ _ _ hAfterRobust
    (take_frame_payload_computes (unaryNatWord steps) afterSteps)
  have hAfterDiagonal := compose_poly_machines_computes _ _ _ _ _ hAfterSteps
    (take_frame_payload_computes diagonal afterDiagonal)
  have hGrid := compose_poly_machines_computes _ _ _ _ _ hAfterDiagonal
    (keep_frame_context_machine_computes (unaryNatWord grid) inflation)
  have hState := keep_frame_context_machine_computes state parameters
  exact pair_output_machine_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hGrid (pair_output_machine_computes _ _ _ _ _ hWidth hState))
    hRobust

private noncomputable def binaryLPFirstViolationFromEllipsoidMachine : PolyMachine :=
  composePolyMachines (composePolyMachines binaryLPEllipsoidQueryInputMachine binaryLPQueryPreparationMachine)
    binaryLPFirstViolationMachine

/-- Run box-first row selection on the solver's fixed state and LP parameter
words. A successful result contains the selected row label and query bytes. -/
private theorem binary_lp_first_violation_from_ellipsoid_machine_computes
    (lp : ListedRationalLP) (hr : ListedLPRectangular lp) (s : RationalEllipsoidState lp.1.length) (step : ℕ) :
    let L := (listedLPWord lp).length
    let n := lp.1.length
    let steps := lpEllipsoidCutCount L n
    let grid := ellipsoidGridExponent n steps
    let outer := lpEllipsoidOuterExponent L n
    let width := ellipsoidSlotWidth grid outer steps
    let x := ellipsoidCenterRationalWord grid width s
    EllipsoidWireBounds s outer step grid → step ≤ steps →
    binaryLPFirstViolationFromEllipsoidMachine.computes
      (slackContextWord (rationalEllipsoidStateWord grid width s) (ellipsoidLoopParametersWord lp))
      (firstMatchingWord (binaryLPRowWire lp hr x) (binaryLPFirstViolation lp hr s.center)) := by
  let L := (listedLPWord lp).length
  let n := lp.1.length
  let steps := lpEllipsoidCutCount L n
  let grid := ellipsoidGridExponent n steps
  let outer := lpEllipsoidOuterExponent L n
  let width := ellipsoidSlotWidth grid outer steps
  let x := ellipsoidCenterRationalWord grid width s
  dsimp only
  intro h hj
  have hInput := binary_lp_ellipsoid_query_input_machine_computes lp (rationalEllipsoidStateWord grid width s)
  have hBatch := binary_lp_query_preparation_machine_computes lp hr h hj
  have hX : ∀ j, (x j).valid := ellipsoid_center_rational_word_valid grid width s
  have hValue : (fun j => (x j).value) = s.center := by
    funext j
    exact ellipsoid_center_rational_word_value grid width s j (h.center_on_grid j)
  have hSelection := binary_lp_first_violation_machine_computes lp hr x hX
  rw [hValue] at hSelection
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hInput hBatch) hSelection

end BoundedWeights.ExactLP
