module

public import Solution.Optimization.ExactLP.Slack.BoxedLPPairRows
import all Solution.Optimization.ExactLP.Slack.BoxedLPPairRows
import Solution.Optimization.ExactLP.Imports

/-! # Arc fields for the ordered pair constraints of the boxed LP -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private noncomputable def boxedPairGraphMachine : PolyMachine :=
  composePolyMachines keepFrameContextMachine keepFrameContextMachine

private noncomputable def boxedPairGuideMachine : PolyMachine :=
  composePolyMachines keepFrameContextMachine takeFramePayloadMachine

private theorem boxed_pair_graph_machine_computes (G : Instance) (x : Point G) (p : SlackFlowPair G) :
    boxedPairGraphMachine.computes (boxedSlackPairJobWord G x p) (graphWord G) :=
  compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (slackContextWord (graphWord G) (pointWord x)) (slackLPPairIndex G p))
    (keep_frame_context_machine_computes (graphWord G) (pointWord x))

private theorem boxed_pair_guide_machine_computes (G : Instance) (x : Point G) (p : SlackFlowPair G) :
    boxedPairGuideMachine.computes (boxedSlackPairJobWord G x p) (pointWord x) :=
  compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (slackContextWord (graphWord G) (pointWord x)) (slackLPPairIndex G p))
    (take_frame_payload_computes (graphWord G) (pointWord x))

private noncomputable def boxedPairDimensionsMachine : PolyMachine :=
  composePolyMachines boxedPairGraphMachine graphUnaryDimensionsMachine

private theorem boxed_pair_dimensions_machine_computes (G : Instance) (x : Point G) (p : SlackFlowPair G) :
    boxedPairDimensionsMachine.computes (boxedSlackPairJobWord G x p) (slackUnaryDimensionsWord G.n G.f G.m) :=
  compose_poly_machines_computes _ _ _ _ _ (boxed_pair_graph_machine_computes G x p)
    (graph_unary_dimensions_machine_computes G)

private noncomputable def boxedPairFlowBaseMachine : PolyMachine :=
  let indexedDims := concatenateOutputsMachine takeFramePayloadMachine boxedPairDimensionsMachine
  pairOutputMachine takeFramePayloadMachine (composePolyMachines indexedDims slackPairFlowBaseMachine)

private theorem boxed_pair_flow_base_machine_computes (G : Instance) (x : Point G) (p : SlackFlowPair G) :
    boxedPairFlowBaseMachine.computes (boxedSlackPairJobWord G x p)
      (pairFlowBaseWord G.n G.f G.m p.val.1.val p.val.2.val) := by
  have hPair := take_frame_payload_computes (slackContextWord (graphWord G) (pointWord x)) (slackLPPairIndex G p)
  exact pair_output_machine_computes _ _ _ _ _ hPair (compose_poly_machines_computes _ _ _ _ _
    (concatenate_outputs_machine_computes hPair (boxed_pair_dimensions_machine_computes G x p))
    (slack_pair_flow_base_machine_computes _ _ _ _ _ p.val.1.isLt p.val.2.isLt))

private noncomputable def pairArcFieldsBatchMachine (describe : PolyMachine) : PolyMachine :=
  let entry := composePolyMachines (composePolyMachines swapFrameMachine describe) batchEntryMachine
  composePolyMachines prefixFramedBatchMachine (batchMachine entry)

private theorem pair_arc_fields_batch_machine_computes {α : Type*} (G : Instance) (z s : Fin G.n)
    (items : List α) (descriptor : α → Word) (arc : α → SlackNetworkArc G) (describe : PolyMachine)
    (hDescribe : ∀ a ∈ items, describe.computes (slackContextWord (descriptor a) (pairFlowBaseWord G.n G.f G.m z.val s.val))
      (slackArcOperandFieldsWord G z s (arc a))) :
    (pairArcFieldsBatchMachine describe).computes
      (slackContextWord (pairFlowBaseWord G.n G.f G.m z.val s.val) (wordBatch (items.map descriptor)))
      (wordBatch ((items.map arc).map (slackArcOperandFieldsWord G z s))) := by
  let pair := pairFlowBaseWord G.n G.f G.m z.val s.val
  let input (a : α) := slackContextWord pair (descriptor a)
  let output (a : α) := batchEntryWord (slackArcOperandFieldsWord G z s (arc a))
  let entry := composePolyMachines (composePolyMachines swapFrameMachine describe) batchEntryMachine
  have hShare : prefixFramedBatchMachine.computes (slackContextWord pair (wordBatch (items.map descriptor)))
      (wordBatch (items.map input)) := by
    simpa only [input, List.map_map, Function.comp_def] using
      prefix_framed_batch_machine_computes pair (items.map descriptor)
  have hEntries := batch_machine_on_entries entry items input output (fun a ha =>
    compose_poly_machines_computes _ _ _ _ _
      (compose_poly_machines_computes _ _ _ _ _ (swap_frame_machine_computes pair (descriptor a)) (hDescribe a ha))
      (batch_entry_machine_computes _))
  exact compose_poly_machines_computes _ _ _ _ _ hShare (by
    simpa only [wordBatch, List.map_map, List.flatMap_map, output, Function.comp_def] using hEntries)

private def boxedPairArcFieldsWord (G : Instance) (p : SlackFlowPair G) : Word :=
  wordBatch ((slackFlowArcOrder G).map (slackArcOperandFieldsWord G p.val.1 p.val.2))

private noncomputable def boxedPairArcFieldsMachine : PolyMachine :=
  let descriptors := composePolyMachines boxedPairGraphMachine graphArcDescriptorMachine
  let physical := composePolyMachines descriptors keepFrameContextMachine
  let potential := composePolyMachines descriptors takeFramePayloadMachine
  let physicalFields := composePolyMachines (pairOutputMachine boxedPairFlowBaseMachine physical)
    (pairArcFieldsBatchMachine physicalArcOperandFieldsMachine)
  let potentialFields := composePolyMachines (pairOutputMachine boxedPairFlowBaseMachine potential)
    (pairArcFieldsBatchMachine potentialArcOperandFieldsMachine)
  concatenateOutputsMachine physicalFields potentialFields

/-- Encode the endpoints and operand addresses for each arc of the pair.
The arc order agrees with both the flow column block and the capacity rows. -/
private theorem boxed_pair_arc_fields_machine_computes (G : Instance) (x : Point G) (p : SlackFlowPair G) :
    boxedPairArcFieldsMachine.computes (boxedSlackPairJobWord G x p) (boxedPairArcFieldsWord G p) := by
  let z := p.val.1
  let s := p.val.2
  let physical := physicalArcOrder G
  let potential := potentialArcOrder G
  have hBase := boxed_pair_flow_base_machine_computes G x p
  have hDesc := compose_poly_machines_computes _ _ _ _ _
    (boxed_pair_graph_machine_computes G x p) (graph_arc_descriptor_machine_computes G)
  have hPhys := compose_poly_machines_computes _ _ _ _ _ hDesc
    (keep_frame_context_machine_computes (physicalArcBatchWord G) (potentialArcBatchWord G))
  have hPot := compose_poly_machines_computes _ _ _ _ _ hDesc
    (take_frame_payload_computes (physicalArcBatchWord G) (potentialArcBatchWord G))
  have hPhysFields := pair_arc_fields_batch_machine_computes G z s physical (physicalArcDescriptorWord G) Sum.inl
    physicalArcOperandFieldsMachine (fun a _ => physical_arc_operand_fields_machine_computes G z s a)
  have hPotFields := pair_arc_fields_batch_machine_computes G z s potential (potentialArcDescriptorWord G) Sum.inr
    potentialArcOperandFieldsMachine (fun a _ => potential_arc_operand_fields_machine_computes G z s a)
  have h := concatenate_outputs_machine_computes
    (compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hBase hPhys) hPhysFields)
    (compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hBase hPot) hPotFields)
  have hOrder : physical.map Sum.inl ++ potential.map Sum.inr = slackFlowArcOrder G := (slack_flow_arc_order_eq G).symm
  rw [boxedPairArcFieldsWord, ← hOrder, List.map_append]
  simpa only [boxedPairArcFieldsMachine, wordBatch, List.flatMap_append] using h

end BoundedWeights.ExactLP
