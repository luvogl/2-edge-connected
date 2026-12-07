module

public import Solution.Optimization.ExactLP.Slack.BinaryLPEllipsoidStep
import all Solution.Optimization.ExactLP.Slack.BinaryLPEllipsoidStep
import Solution.Optimization.ExactLP.Imports

/-! # Running the polynomially bounded encoded ellipsoid loop -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private noncomputable def binaryLPEllipsoidRunInputMachine : PolyMachine :=
  let parameters := takeFramePayloadMachine
  let count := composePolyMachines (composePolyMachines parameters takeFramePayloadMachine) keepFrameContextMachine
  let slots := composePolyMachines count (mapWordMachine (fun _ => [false]) [])
  let batch := composePolyMachines (pairOutputMachine parameters slots) sharedBatchMachine
  pairOutputMachine keepFrameContextMachine batch

private theorem binary_lp_ellipsoid_run_input_machine_computes (lp : ListedRationalLP) (initial : Word) :
    let steps := lpEllipsoidCutCount (listedLPWord lp).length lp.1.length
    binaryLPEllipsoidRunInputMachine.computes (slackContextWord initial (ellipsoidLoopParametersWord lp))
      (slackContextWord initial (wordBatch (List.replicate steps (ellipsoidLoopParametersWord lp)))) := by
  let L := (listedLPWord lp).length
  let n := lp.1.length
  let steps := lpEllipsoidCutCount L n
  let grid := ellipsoidGridExponent n steps
  let diagonal := ratWord (((2 : ℚ) ^ lpEllipsoidOuterExponent L n) ^ 2)
  let rest := slackContextWord diagonal (slackContextWord (unaryNatWord grid) (ratWord (ellipsoidInflation n)))
  let afterRobust := slackContextWord (unaryNatWord steps) rest
  let parameters := ellipsoidLoopParametersWord lp
  have hParameters := take_frame_payload_computes initial parameters
  have hAfterRobust := compose_poly_machines_computes _ _ _ _ _ hParameters
    (take_frame_payload_computes (robustFeasibilityInputWord lp) afterRobust)
  have hCount := compose_poly_machines_computes _ _ _ _ _ hAfterRobust (keep_frame_context_machine_computes (unaryNatWord steps) rest)
  have hEmptySlots := map_word_machine_computes (fun _ => [false]) [] (unaryNatWord steps)
  have hSlots : (unaryNatWord steps).flatMap (fun _ => [false]) ++ [] = wordBatch (List.replicate steps ([] : Word)) := by
    simp only [List.append_nil, word_batch_empty_entries, unaryNatWord, List.flatMap_replicate,
      List.flatten_replicate_singleton]
  rw [hSlots] at hEmptySlots
  have hJobs := shared_batch_machine_computes parameters (List.replicate steps [])
  have hWord : sharedBatchWord parameters (List.replicate steps []) = wordBatch (List.replicate steps parameters) := by
    simp only [sharedBatchWord, List.map_replicate, List.nil_append]
  rw [hWord] at hJobs
  have hBatch := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hParameters
      (compose_poly_machines_computes _ _ _ _ _ hCount hEmptySlots)) hJobs
  exact pair_output_machine_computes _ _ _ _ _ (keep_frame_context_machine_computes initial parameters) hBatch

private noncomputable def binaryLPEllipsoidRunMachine : PolyMachine :=
  composePolyMachines binaryLPEllipsoidRunInputMachine (wordFoldMachine binaryLPEllipsoidStepMachine)

/-- Given the initial state, run the loop with the exact LP-specific cut budget. -/
private theorem binary_lp_ellipsoid_run_machine_computes (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (hn : 2 ≤ lp.1.length) :
    let L := (listedLPWord lp).length
    let n := lp.1.length
    let steps := lpEllipsoidCutCount L n
    let grid := ellipsoidGridExponent n steps
    let outer := lpEllipsoidOuterExponent L n
    let width := ellipsoidSlotWidth grid outer steps
    let run := rationalEllipsoidRun (listedLPCoefficients lp hr) (listedLPRhs lp) L steps
    binaryLPEllipsoidRunMachine.computes
      (slackContextWord (rationalEllipsoidStateWord grid width (run 0)) (ellipsoidLoopParametersWord lp))
      (rationalEllipsoidStateWord grid width (run steps)) := by
  let L := (listedLPWord lp).length
  let n := lp.1.length
  let steps := lpEllipsoidCutCount L n
  let grid := ellipsoidGridExponent n steps
  let outer := lpEllipsoidOuterExponent L n
  let width := ellipsoidSlotWidth grid outer steps
  let A := listedLPCoefficients lp hr
  let b := listedLPRhs lp
  let run := rationalEllipsoidRun A b L steps
  let initial := rationalEllipsoidStateWord grid width (run 0)
  have hBatch := binary_lp_ellipsoid_run_input_machine_computes lp initial
  have hFold := ellipsoid_word_fold_computes hn A b L steps binaryLPEllipsoidStepMachine (ellipsoidLoopParametersWord lp)
    (fun j hj => binary_lp_ellipsoid_step_machine_computes lp hr (run j) j hn
      (rational_ellipsoid_run_wire_bounds hn A b L steps j hj.le) hj)
  exact compose_poly_machines_computes _ _ _ _ _ hBatch hFold

end BoundedWeights.ExactLP
