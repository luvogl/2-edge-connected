module

public import Solution.Optimization.ExactLP.Separation.PairCutSparseLPEncoding
import all Solution.Optimization.ExactLP.Machines.Batch
import all Solution.Optimization.ExactLP.Machines.BinaryIndices
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Separation.PairCutContractionEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutDimensionEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutLPMatrix
import all Solution.Optimization.ExactLP.Separation.PairCutLPOrder
import all Solution.Optimization.ExactLP.Separation.PairCutRowLayout
import all Solution.Optimization.ExactLP.Separation.PairCutSparseLPEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutTerminalEncoding
import all Solution.Optimization.ExactLP.Slack.BoxedLPHeader
import all Solution.Optimization.ExactLP.Slack.FlowLP
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.LPCertificate
import all Solution.Optimization.ExactLP.Slack.OperandLookup
import all Solution.Optimization.ExactLP.Slack.ResidualQueries

/-! # Dimensions of the encoded pair-cut LP -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private theorem pair_cut_row_order_length (G : Instance) (blocks : List (Finset G.GadgetVertex)) :
    (pairCutRowOrder G blocks).length =
      (2 * (pairCutColumnOrder G).length + 2) +
        blocks.length * ((pairCutVertices G).length * (pairCutVertices G).length) +
        2 * (pairCutPaths G).length + 2 * (slackLPColumnOrder G).length := by
  let pairs := listCartesian (pairCutVertices G) (pairCutVertices G)
  let group := fun B : Finset G.GadgetVertex => pairs.map (fun (u, v) => PairCutRow.contraction B u v)
  have hGroup (B : Finset G.GadgetVertex) :
      (group B).length = (pairCutVertices G).length * (pairCutVertices G).length := by
    simp only [group, List.length_map, pairs, list_cartesian_length]
  have hBlocks := flat_map_constant_length blocks group _ (fun B _ => hGroup B)
  simp only [pairCutRowOrder, List.length_append, List.length_map, list_orientations_length, List.length_cons,
    List.length_nil]
  change 2 * (pairCutColumnOrder G).length + (2 + ((blocks.flatMap group).length +
    (2 * (pairCutPaths G).length + 2 * (slackLPColumnOrder G).length))) = _
  rw [hBlocks]
  omega

private noncomputable def pairCutColumnCountMachine : PolyMachine :=
  unarySumMachine pairCutFrontCountMachine slackLPRowCountMachine

private theorem pair_cut_column_count_machine_computes (G : Instance) :
    pairCutColumnCountMachine.computes (slackUnaryDimensionsWord G.n G.f G.m)
      (unaryNatWord (pairCutColumnOrder G).length) := by
  rw [pair_cut_column_order_split, List.length_append, show
    (pairCutMultiplierOrder G).length = (slackLPRowOrder G).length from List.length_map _]
  exact unary_sum_machine_computes (pair_cut_front_count_machine_computes G)
    (slack_lp_row_count_machine_computes G)

private noncomputable def pairCutBlockCountMachine : PolyMachine :=
  batchMachine (mapWordMachine (fun _ => []) [true])

private theorem pair_cut_block_count_machine_computes (G : Instance) (blocks : List (Finset G.GadgetVertex)) :
    pairCutBlockCountMachine.computes (wordBatch (blocks.map (pairCutBlockMaskWord G)))
      (unaryNatWord blocks.length) := by
  have hRun := batch_machine_on_entries (mapWordMachine (fun _ => []) [true])
    blocks (pairCutBlockMaskWord G) (fun _ => [true])
    (fun B _ => constant_word_machine_computes (pairCutBlockMaskWord G B) [true])
  have hCount : (blocks.flatMap (fun _ => [true])) = unaryNatWord blocks.length := by
    simp only [List.flatMap_def, List.map_const', List.flatten_replicate_singleton, unaryNatWord]
  rw [hCount] at hRun
  exact hRun

private def pairCutHeaderFieldsWord (G : Instance) (blockCount : ℕ) : Word :=
  slackContextWord (slackUnaryDimensionsWord G.n G.f G.m) (unaryNatWord blockCount)

private noncomputable def pairCutHeaderFromFieldsMachine : PolyMachine :=
  let dims := keepFrameContextMachine
  let blocks := takeFramePayloadMachine
  let columns := composePolyMachines dims pairCutColumnCountMachine
  let vertexCount := composePolyMachines dims pairCutVertexCountMachine
  let pathCount := composePolyMachines dims pairCutPathCountMachine
  let slackColumns := composePolyMachines dims slackLPColumnCountMachine
  let two := mapWordMachine (fun _ => []) (unaryNatWord 2)
  let boxAndTerminal := unarySumMachine (unarySumMachine columns columns) two
  let contractions := unaryProductMachine blocks (unaryProductMachine vertexCount vertexCount)
  let paths := unarySumMachine pathCount pathCount
  let balance := unarySumMachine slackColumns slackColumns
  let rows := unarySumMachine (unarySumMachine (unarySumMachine boxAndTerminal contractions) paths) balance
  concatenateOutputsMachine (composePolyMachines columns countFlagsMachine) (composePolyMachines rows countFlagsMachine)

private theorem pair_cut_header_from_fields_machine_computes (G : Instance)
    (blocks : List (Finset G.GadgetVertex)) :
    pairCutHeaderFromFieldsMachine.computes (pairCutHeaderFieldsWord G blocks.length)
      (natWord (pairCutColumnOrder G).length ++ natWord (pairCutRowOrder G blocks).length) := by
  let dims := slackUnaryDimensionsWord G.n G.f G.m
  let count := unaryNatWord blocks.length
  let input := pairCutHeaderFieldsWord G blocks.length
  have hDims := keep_frame_context_machine_computes dims count
  have hBlocks := take_frame_payload_computes dims count
  have hCol := compose_poly_machines_computes _ _ _ _ _ hDims (pair_cut_column_count_machine_computes G)
  have hVertex := compose_poly_machines_computes _ _ _ _ _ hDims (pair_cut_vertex_count_machine_computes G)
  have hPath := compose_poly_machines_computes _ _ _ _ _ hDims (pair_cut_path_count_machine_computes G)
  have hSlack := compose_poly_machines_computes _ _ _ _ _ hDims (slack_lp_column_count_machine_computes G)
  have hBox := unary_sum_machine_computes (unary_sum_machine_computes hCol hCol)
    (constant_word_machine_computes input (unaryNatWord 2))
  have hContraction := unary_product_machine_computes hBlocks (unary_product_machine_computes hVertex hVertex)
  have hRows := unary_sum_machine_computes
    (unary_sum_machine_computes (unary_sum_machine_computes hBox hContraction)
      (unary_sum_machine_computes hPath hPath)) (unary_sum_machine_computes hSlack hSlack)
  rw [pair_cut_row_order_length, two_mul, two_mul, two_mul]
  exact concatenate_outputs_machine_computes
    (compose_poly_machines_computes _ _ _ _ _ hCol (count_unary_nat_word_machine_computes _))
    (compose_poly_machines_computes _ _ _ _ _ hRows (count_unary_nat_word_machine_computes _))

private noncomputable def pairCutLPHeaderMachine : PolyMachine :=
  let dims := composePolyMachines keepFrameContextMachine graphUnaryDimensionsMachine
  let query := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let masks := composePolyMachines query takeFramePayloadMachine
  let count := composePolyMachines masks pairCutBlockCountMachine
  composePolyMachines (pairOutputMachine dims count) pairCutHeaderFromFieldsMachine

private theorem pair_cut_lp_header_machine_computes (G : Instance) (x : Point G) (s t : G.GadgetVertex)
    (blocks : List (Finset G.GadgetVertex)) :
    pairCutLPHeaderMachine.computes (pairCutRequestWord G x s t blocks)
      (natWord (pairCutColumnOrder G).length ++ natWord (pairCutRowOrder G blocks).length) := by
  let masks := wordBatch (blocks.map (pairCutBlockMaskWord G))
  let ranks := pairCutTerminalRanksWord G s t
  let query := slackContextWord ranks masks
  let front := slackContextWord (pointWord x) query
  have hDim := compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes (graphWord G) front)
    (graph_unary_dimensions_machine_computes G)
  have hQuery := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes (graphWord G) front)
    (take_frame_payload_computes (pointWord x) query)
  have hMasks := compose_poly_machines_computes _ _ _ _ _ hQuery (take_frame_payload_computes ranks masks)
  have hCount := compose_poly_machines_computes _ _ _ _ _ hMasks (pair_cut_block_count_machine_computes G blocks)
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hDim hCount)
    (pair_cut_header_from_fields_machine_computes G blocks)

end BoundedWeights.ExactLP
