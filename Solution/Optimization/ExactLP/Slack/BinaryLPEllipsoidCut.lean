module

public import Solution.Optimization.ExactLP.Slack.BinaryLPEllipsoidRowOracle
public import Solution.Optimization.ExactLP.Slack.EllipsoidCutUpdate
import all Solution.Optimization.ExactLP.Slack.BinaryLPEllipsoidRowOracle
import all Solution.Optimization.ExactLP.Slack.EllipsoidCutUpdate
import Solution.Optimization.ExactLP.Imports

/-! # The encoded solver's ellipsoid step in the cut case -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private noncomputable def binaryLPEllipsoidCutInputMachine : PolyMachine :=
  let ellipsoid := keepFrameContextMachine
  let query := composePolyMachines ellipsoid binaryLPEllipsoidQueryInputMachine
  let state := composePolyMachines query keepFrameContextMachine
  let robust := composePolyMachines query takeFramePayloadMachine
  let lp := composePolyMachines robust keepFrameContextMachine
  let dimension := composePolyMachines lp listedLPDimensionTicksMachine
  let parameters := composePolyMachines ellipsoid takeFramePayloadMachine
  let afterRobust := composePolyMachines parameters takeFramePayloadMachine
  let afterSteps := composePolyMachines afterRobust takeFramePayloadMachine
  let afterDiagonal := composePolyMachines afterSteps takeFramePayloadMachine
  let inflationBytes := composePolyMachines afterDiagonal takeFramePayloadMachine
  let inflation := composePolyMachines inflationBytes binaryRationalWordOfRatMachine
  pairOutputMachine dimension (pairOutputMachine state (pairOutputMachine inflation takeFramePayloadMachine))

private theorem binary_lp_ellipsoid_cut_input_machine_computes (lp : ListedRationalLP) (raw normal : Word) :
    let L := (listedLPWord lp).length
    let n := lp.1.length
    let steps := lpEllipsoidCutCount L n
    let grid := ellipsoidGridExponent n steps
    let width := ellipsoidSlotWidth grid (lpEllipsoidOuterExponent L n) steps
    binaryLPEllipsoidCutInputMachine.computes
      (slackContextWord (slackContextWord raw (ellipsoidLoopParametersWord lp)) normal)
      (ellipsoidCutUpdateInputWord n (ellipsoidSlotAccessWord grid width raw)
        (binaryRationalWordOfRat (ellipsoidInflation n)) normal) := by
  let L := (listedLPWord lp).length
  let n := lp.1.length
  let steps := lpEllipsoidCutCount L n
  let grid := ellipsoidGridExponent n steps
  let width := ellipsoidSlotWidth grid (lpEllipsoidOuterExponent L n) steps
  let state := ellipsoidSlotAccessWord grid width raw
  let robust := robustFeasibilityInputWord lp
  let diagonal := ratWord (((2 : ℚ) ^ lpEllipsoidOuterExponent L n) ^ 2)
  let inflation := ratWord (ellipsoidInflation n)
  let afterDiagonal := slackContextWord (unaryNatWord grid) inflation
  let afterSteps := slackContextWord diagonal afterDiagonal
  let afterRobust := slackContextWord (unaryNatWord steps) afterSteps
  let parameters := ellipsoidLoopParametersWord lp
  let ellipsoid := slackContextWord raw parameters
  have hEllipsoid := keep_frame_context_machine_computes ellipsoid normal
  have hQuery := compose_poly_machines_computes _ _ _ _ _ hEllipsoid (binary_lp_ellipsoid_query_input_machine_computes lp raw)
  have hState := compose_poly_machines_computes _ _ _ _ _ hQuery (keep_frame_context_machine_computes state robust)
  have hRobust := compose_poly_machines_computes _ _ _ _ _ hQuery (take_frame_payload_computes state robust)
  have hLP := compose_poly_machines_computes _ _ _ _ _ hRobust
    (keep_frame_context_machine_computes (listedLPWord lp)
      (slackContextWord (ratWord ((feasibilityBoxRadius L : ℚ) + 1))
        (slackContextWord (ratWord (feasibilityTolerance L)) (ratWord (feasibilityInnerRadius L n)))))
  have hDimension := compose_poly_machines_computes _ _ _ _ _ hLP (listed_lp_dimension_ticks_machine_computes lp)
  have hParameters := compose_poly_machines_computes _ _ _ _ _ hEllipsoid (take_frame_payload_computes raw parameters)
  have hAfterRobust := compose_poly_machines_computes _ _ _ _ _ hParameters (take_frame_payload_computes robust afterRobust)
  have hAfterSteps := compose_poly_machines_computes _ _ _ _ _ hAfterRobust
    (take_frame_payload_computes (unaryNatWord steps) afterSteps)
  have hAfterDiagonal := compose_poly_machines_computes _ _ _ _ _ hAfterSteps
    (take_frame_payload_computes diagonal afterDiagonal)
  have hInflationBytes := compose_poly_machines_computes _ _ _ _ _ hAfterDiagonal
    (take_frame_payload_computes (unaryNatWord grid) inflation)
  have hParse := binary_rational_word_of_rat_machine_computes (ellipsoidInflation n) []
  rw [List.append_nil] at hParse
  have hInflation := compose_poly_machines_computes _ _ _ _ _ hInflationBytes hParse
  exact pair_output_machine_computes _ _ _ _ _ hDimension (pair_output_machine_computes _ _ _ _ _ hState
    (pair_output_machine_computes _ _ _ _ _ hInflation (take_frame_payload_computes ellipsoid normal)))

private noncomputable def binaryLPEllipsoidCutMachine : PolyMachine :=
  composePolyMachines binaryLPEllipsoidCutInputMachine ellipsoidCutUpdateMachine

private theorem binary_lp_ellipsoid_cut_with_normal_machine_computes (lp : ListedRationalLP)
    (s : RationalEllipsoidState lp.1.length) (step : ℕ) (hn : 2 ≤ lp.1.length)
    (normal : Fin lp.1.length → BinaryRationalWord) (hNormal : ∀ i, (normal i).valid)
    (hg : (fun i => (normal i).value) ≠ 0) :
    let L := (listedLPWord lp).length
    let n := lp.1.length
    let steps := lpEllipsoidCutCount L n
    let grid := ellipsoidGridExponent n steps
    let outer := lpEllipsoidOuterExponent L n
    let width := ellipsoidSlotWidth grid outer steps
    let g := fun i => (normal i).value
    EllipsoidWireBounds s outer step grid → step + 1 ≤ steps →
    binaryLPEllipsoidCutMachine.computes
      (slackContextWord (slackContextWord (rationalEllipsoidStateWord grid width s) (ellipsoidLoopParametersWord lp))
        (binaryRationalVectorWire normal))
      (rationalEllipsoidStateWord grid width
        ⟨dyadicCutCenter grid s.center s.shape g,
          dyadicRoundedCutShape grid (ellipsoidInflation n) s.shape g, none⟩) := by
  dsimp only
  intro h hj
  exact compose_poly_machines_computes _ _ _ _ _ (binary_lp_ellipsoid_cut_input_machine_computes lp _ _)
    (ellipsoid_cut_update_machine_computes h hj hn (binaryRationalWordOfRat (ellipsoidInflation lp.1.length))
      (binary_rational_word_of_rat_valid _) (binary_rational_word_of_rat_value _) normal hNormal hg)

/-- With the oracle's cut normal supplied, use the LP loop parameters to
compute the next state of the rational feasibility solver. -/
private theorem binary_lp_ellipsoid_cut_machine_computes (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (s : RationalEllipsoidState lp.1.length) (step : ℕ) (hn : 2 ≤ lp.1.length)
    (normal : Fin lp.1.length → BinaryRationalWord) (hNormal : ∀ i, (normal i).valid) (hAnswer : s.answer = none) :
    let L := (listedLPWord lp).length
    let n := lp.1.length
    let steps := lpEllipsoidCutCount L n
    let grid := ellipsoidGridExponent n steps
    let outer := lpEllipsoidOuterExponent L n
    let width := ellipsoidSlotWidth grid outer steps
    let A := listedLPCoefficients lp hr
    let b := listedLPRhs lp
    EllipsoidWireBounds s outer step grid → step + 1 ≤ steps →
    rationalLPRegionQuery A b L s.center = .cut (fun i => (normal i).value) →
    binaryLPEllipsoidCutMachine.computes
      (slackContextWord (slackContextWord (rationalEllipsoidStateWord grid width s) (ellipsoidLoopParametersWord lp))
        (binaryRationalVectorWire normal))
      (rationalEllipsoidStateWord grid width (rationalEllipsoidStep A b L steps s)) := by
  let L := (listedLPWord lp).length
  let g := fun i => (normal i).value
  dsimp only
  intro h hj hQuery
  have hRegion := rational_lp_region_query_correct (listedLPCoefficients lp hr) (listedLPRhs lp) L s.center
  dsimp only at hRegion
  rw [hQuery] at hRegion
  have hg : g ≠ 0 := hRegion.1
  rw [rationalEllipsoidStep, hAnswer, hQuery]
  exact binary_lp_ellipsoid_cut_with_normal_machine_computes lp s step hn normal hNormal hg h hj

end BoundedWeights.ExactLP
