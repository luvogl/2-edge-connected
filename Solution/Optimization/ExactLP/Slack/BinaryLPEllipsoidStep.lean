module

public import Solution.Optimization.ExactLP.Slack.BinaryLPEllipsoidCut
public import Solution.Optimization.ExactLP.Slack.BinaryEllipsoidStepSelection
public import Solution.Optimization.ExactLP.Slack.BinaryLPRegionNormal
import all Solution.Optimization.ExactLP.Slack.BinaryLPEllipsoidCut
import all Solution.Optimization.ExactLP.Slack.BinaryEllipsoidStepSelection
import all Solution.Optimization.ExactLP.Slack.BinaryLPRegionNormal
import Solution.Optimization.ExactLP.Imports

/-! # A complete encoded step of the rational LP feasibility solver -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private noncomputable def binaryLPEllipsoidRegionMachine : PolyMachine :=
  let robust := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let lp := composePolyMachines robust keepFrameContextMachine
  let dimension := composePolyMachines lp listedLPDimensionTicksMachine
  composePolyMachines (pairOutputMachine dimension binaryLPFirstViolationFromEllipsoidMachine) binaryLPSelectedNormalMachine

private theorem binary_lp_ellipsoid_region_machine_computes (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (s : RationalEllipsoidState lp.1.length) (step : ℕ) (hn : 0 < lp.1.length) :
    let L := (listedLPWord lp).length
    let n := lp.1.length
    let steps := lpEllipsoidCutCount L n
    let grid := ellipsoidGridExponent n steps
    let outer := lpEllipsoidOuterExponent L n
    let width := ellipsoidSlotWidth grid outer steps
    let query := rationalLPRegionQuery (listedLPCoefficients lp hr) (listedLPRhs lp) L s.center
    EllipsoidWireBounds s outer step grid → step ≤ steps →
    ∃ normal : Fin n → BinaryRationalWord, (∀ i, (normal i).valid) ∧ (fun i => (normal i).value) ≠ 0 ∧
      binaryLPRegionNormalValue query normal ∧ binaryLPEllipsoidRegionMachine.computes
        (slackContextWord (rationalEllipsoidStateWord grid width s) (ellipsoidLoopParametersWord lp))
        (slackContextWord (binaryLPRegionFlags query) (binaryRationalVectorWire normal)) := by
  let L := (listedLPWord lp).length
  let n := lp.1.length
  let steps := lpEllipsoidCutCount L n
  let grid := ellipsoidGridExponent n steps
  let outer := lpEllipsoidOuterExponent L n
  let width := ellipsoidSlotWidth grid outer steps
  let raw := rationalEllipsoidStateWord grid width s
  let x := ellipsoidCenterRationalWord grid width s
  let parameters := ellipsoidLoopParametersWord lp
  let robust := robustFeasibilityInputWord lp
  let diagonal := ratWord (((2 : ℚ) ^ outer) ^ 2)
  let afterRobust := slackContextWord (unaryNatWord steps)
    (slackContextWord diagonal (slackContextWord (unaryNatWord grid) (ratWord (ellipsoidInflation n))))
  dsimp only
  intro h hj
  have hParams := take_frame_payload_computes raw parameters
  have hRobust := compose_poly_machines_computes _ _ _ _ _ hParams (keep_frame_context_machine_computes robust afterRobust)
  have hLP := compose_poly_machines_computes _ _ _ _ _ hRobust
    (keep_frame_context_machine_computes (listedLPWord lp)
      (slackContextWord (ratWord ((feasibilityBoxRadius L : ℚ) + 1))
        (slackContextWord (ratWord (feasibilityTolerance L)) (ratWord (feasibilityInnerRadius L n)))))
  have hDimension := compose_poly_machines_computes _ _ _ _ _ hLP (listed_lp_dimension_ticks_machine_computes lp)
  have hSelected := binary_lp_first_violation_from_ellipsoid_machine_computes lp hr s step h hj
  obtain ⟨normal, hNormal, hg, hValue, hDecode⟩ := binary_lp_selected_normal_machine_computes lp hr hn x
    (ellipsoid_center_rational_word_valid grid width s) (binaryLPFirstViolation lp hr s.center)
  rw [binary_lp_first_violation_matches_region_query] at hValue hDecode
  exact ⟨normal, hNormal, hg, hValue, compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hDimension hSelected) hDecode⟩

private noncomputable def binaryLPEllipsoidStepFinishMachine : PolyMachine :=
  binaryEllipsoidStepSelectionMachine keepFrameContextMachine binaryLPEllipsoidCutMachine

set_option maxHeartbeats 600000 in
private theorem binary_lp_ellipsoid_step_finish_machine_computes (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (s : RationalEllipsoidState lp.1.length) (step : ℕ) (hn : 2 ≤ lp.1.length)
    (normal : Fin lp.1.length → BinaryRationalWord) (hNormal : ∀ i, (normal i).valid)
    (hg : (fun i => (normal i).value) ≠ 0) :
    let L := (listedLPWord lp).length
    let n := lp.1.length
    let steps := lpEllipsoidCutCount L n
    let grid := ellipsoidGridExponent n steps
    let outer := lpEllipsoidOuterExponent L n
    let width := ellipsoidSlotWidth grid outer steps
    let raw := rationalEllipsoidStateWord grid width s
    let A := listedLPCoefficients lp hr
    let b := listedLPRhs lp
    let query := rationalLPRegionQuery A b L s.center
    EllipsoidWireBounds s outer step grid → step + 1 ≤ steps → binaryLPRegionNormalValue query normal →
    binaryLPEllipsoidStepFinishMachine.computes
      (slackContextWord (slackContextWord raw (ellipsoidLoopParametersWord lp))
        (slackContextWord (binaryLPRegionFlags query) (binaryRationalVectorWire normal)))
      (rationalEllipsoidStateWord grid width (rationalEllipsoidStep A b L steps s)) := by
  let L := (listedLPWord lp).length
  let n := lp.1.length
  let steps := lpEllipsoidCutCount L n
  let grid := ellipsoidGridExponent n steps
  let outer := lpEllipsoidOuterExponent L n
  let width := ellipsoidSlotWidth grid outer steps
  let raw := rationalEllipsoidStateWord grid width s
  let slots := raw.drop 2
  let A := listedLPCoefficients lp hr
  let b := listedLPRhs lp
  let query := rationalLPRegionQuery A b L s.center
  let cutFlag := binaryLPRegionIsCut query
  let answer := binaryLPRegionAnswer query
  let vector := binaryRationalVectorWire normal
  let parameters := ellipsoidLoopParametersWord lp
  let ellipsoid := slackContextWord raw parameters
  let g := fun i => (normal i).value
  let cutState : RationalEllipsoidState n :=
    ⟨dyadicCutCenter grid s.center s.shape g, dyadicRoundedCutShape grid (ellipsoidInflation n) s.shape g, none⟩
  let cut := rationalEllipsoidStateWord grid width cutState
  let terminal := true :: answer :: slots
  dsimp only
  intro h hj hValue
  have hRead : keepFrameContextMachine.computes ellipsoid (s.answer.isSome :: s.answer.getD false :: slots) :=
    keep_frame_context_machine_computes raw parameters
  have hSelect := binary_ellipsoid_step_selection_machine_computes keepFrameContextMachine binaryLPEllipsoidCutMachine
    ellipsoid vector cut slots s.answer.isSome (s.answer.getD false) cutFlag answer hRead
    (binary_lp_ellipsoid_cut_with_normal_machine_computes lp s step hn normal hNormal hg h hj)
  have hWire : (if s.answer.isSome then raw else if cutFlag then cut else terminal) =
      rationalEllipsoidStateWord grid width (rationalEllipsoidStep A b L steps s) := by
    cases hAnswered' : s.answer with
    | some value => simp only [hAnswered', Option.isSome_some, ite_true, rationalEllipsoidStep, raw]
    | none =>
      cases hQuery : query with
      | inside =>
        simp only [hAnswered', Option.isSome_none, Bool.false_eq_true, ite_false, cutFlag, hQuery, binaryLPRegionIsCut,
          terminal, answer, binaryLPRegionAnswer, rationalEllipsoidStep, ← show query = rationalLPRegionQuery A b L s.center from rfl]
        rfl
      | empty =>
        simp only [hAnswered', Option.isSome_none, Bool.false_eq_true, ite_false, cutFlag, hQuery, binaryLPRegionIsCut,
          terminal, answer, binaryLPRegionAnswer, rationalEllipsoidStep, ← show query = rationalLPRegionQuery A b L s.center from rfl]
        rfl
      | cut normalValue =>
        have hAgreement : g = normalValue := by
          change binaryLPRegionNormalValue query normal at hValue
          rwa [hQuery, binaryLPRegionNormalValue] at hValue
        simp only [hAnswered', Option.isSome_none, Bool.false_eq_true, ite_false, cutFlag, hQuery, binaryLPRegionIsCut,
          ite_true, rationalEllipsoidStep, ← show query = rationalLPRegionQuery A b L s.center from rfl, cut, cutState, hAgreement]
        rfl
  change binaryLPEllipsoidStepFinishMachine.computes
    (slackContextWord ellipsoid (slackContextWord [cutFlag, answer] vector))
    (if s.answer.isSome then raw else if cutFlag then cut else terminal) at hSelect
  rwa [hWire] at hSelect

private noncomputable def binaryLPEllipsoidStepMachine : PolyMachine :=
  let input := mapWordMachine (fun b => [b]) []
  composePolyMachines (pairOutputMachine input binaryLPEllipsoidRegionMachine) binaryLPEllipsoidStepFinishMachine

/-- Implement every branch of the rational update from the state and the
stored loop parameters. Both terminal branches retain the coordinate slots. -/
private theorem binary_lp_ellipsoid_step_machine_computes (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (s : RationalEllipsoidState lp.1.length) (step : ℕ) (hn : 2 ≤ lp.1.length) :
    let L := (listedLPWord lp).length
    let n := lp.1.length
    let steps := lpEllipsoidCutCount L n
    let grid := ellipsoidGridExponent n steps
    let outer := lpEllipsoidOuterExponent L n
    let width := ellipsoidSlotWidth grid outer steps
    EllipsoidWireBounds s outer step grid → step + 1 ≤ steps →
    binaryLPEllipsoidStepMachine.computes
      (slackContextWord (rationalEllipsoidStateWord grid width s) (ellipsoidLoopParametersWord lp))
      (rationalEllipsoidStateWord grid width (rationalEllipsoidStep (listedLPCoefficients lp hr) (listedLPRhs lp) L steps s)) := by
  let L := (listedLPWord lp).length
  let n := lp.1.length
  let steps := lpEllipsoidCutCount L n
  let grid := ellipsoidGridExponent n steps
  let width := ellipsoidSlotWidth grid (lpEllipsoidOuterExponent L n) steps
  let input := slackContextWord (rationalEllipsoidStateWord grid width s) (ellipsoidLoopParametersWord lp)
  dsimp only
  intro h hj
  obtain ⟨normal, hNormal, hg, hValue, hRegion⟩ :=
    binary_lp_ellipsoid_region_machine_computes lp hr s step (by omega) h (Nat.le_trans (Nat.le_succ _) hj)
  have hFinish := binary_lp_ellipsoid_step_finish_machine_computes lp hr s step hn normal hNormal hg h hj hValue
  have hInput := map_word_machine_computes (fun b => [b]) [] input
  rw [List.flatMap_singleton', List.append_nil] at hInput
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hInput hRegion) hFinish

end BoundedWeights.ExactLP
