module

public import Solution.Optimization.ExactLP.Slack.ResidualQueries
import all Solution.Optimization.ExactLP.Slack.ResidualQueries
import Solution.Optimization.ExactLP.Imports

/-! # Select the next encoded state after an ellipsoid query -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private noncomputable def binaryEllipsoidStepSelectionMachine (readState cutUpdate : PolyMachine) : PolyMachine :=
  let context := keepFrameContextMachine
  let state := composePolyMachines context readState
  let answered := composePolyMachines state headBitMachine
  let slots := composePolyMachines (composePolyMachines state dropHeadMachine) dropHeadMachine
  let result := takeFramePayloadMachine
  let flags := composePolyMachines result keepFrameContextMachine
  let hasCut := composePolyMachines flags headBitMachine
  let answer := composePolyMachines flags dropHeadMachine
  let normal := composePolyMachines result takeFramePayloadMachine
  let cut := composePolyMachines (pairOutputMachine context normal) cutUpdate
  let terminal := composePolyMachines (concatenateOutputsMachine answer slots) (addWordPrefixMachine [true])
  let next := composePolyMachines (pairOutputMachine hasCut (pairOutputMachine cut terminal)) selectFramedWordMachine
  composePolyMachines (pairOutputMachine answered (pairOutputMachine state next)) selectFramedWordMachine

private theorem binary_ellipsoid_step_selection_machine_computes (readState cutUpdate : PolyMachine)
    (context normal cut slots : Word) (answered oldAnswer hasCut answer : Bool)
    (hRead : readState.computes context (answered :: oldAnswer :: slots))
    (hUpdate : cutUpdate.computes (slackContextWord context normal) cut) :
    (binaryEllipsoidStepSelectionMachine readState cutUpdate).computes
      (slackContextWord context (slackContextWord [hasCut, answer] normal))
      (if answered then answered :: oldAnswer :: slots else if hasCut then cut else true :: answer :: slots) := by
  let raw := answered :: oldAnswer :: slots
  let flags := [hasCut, answer]
  let result := slackContextWord flags normal
  let terminal := true :: answer :: slots
  have hContext := keep_frame_context_machine_computes context result
  have hState := compose_poly_machines_computes _ _ _ _ _ hContext hRead
  have hAnswered := compose_poly_machines_computes _ _ _ _ _ hState (head_bit_machine_computes answered (oldAnswer :: slots))
  have hSlots := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hState (drop_head_machine_computes raw))
    (drop_head_machine_computes (oldAnswer :: slots))
  have hResult := take_frame_payload_computes context result
  have hFlags := compose_poly_machines_computes _ _ _ _ _ hResult (keep_frame_context_machine_computes flags normal)
  have hHasCut := compose_poly_machines_computes _ _ _ _ _ hFlags (head_bit_machine_computes hasCut [answer])
  have hAnswer := compose_poly_machines_computes _ _ _ _ _ hFlags (drop_head_machine_computes flags)
  have hNormal := compose_poly_machines_computes _ _ _ _ _ hResult (take_frame_payload_computes flags normal)
  have hCut := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hContext hNormal) hUpdate
  have hTerminal := compose_poly_machines_computes _ _ _ _ _ (concatenate_outputs_machine_computes hAnswer hSlots)
    (add_word_prefix_machine_computes [true] (answer :: slots))
  have hNext := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hHasCut (pair_output_machine_computes _ _ _ _ _ hCut hTerminal))
    (select_framed_word_machine_computes hasCut cut terminal)
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hAnswered (pair_output_machine_computes _ _ _ _ _ hState hNext))
    (select_framed_word_machine_computes answered raw (if hasCut then cut else terminal))

end BoundedWeights.ExactLP
