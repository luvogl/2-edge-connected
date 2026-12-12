module

public import Solution.Optimization.ExactLP.Separation.PairCutPathEncoding
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Separation.PairCutContractionEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutDimensionEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutLPMatrix
import all Solution.Optimization.ExactLP.Separation.PairCutLPOrder
import all Solution.Optimization.ExactLP.Separation.PairCutLPSolver
import all Solution.Optimization.ExactLP.Separation.PairCutPathEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutTerminalEncoding
import all Solution.Optimization.ExactLP.Slack.FlowLP
import all Solution.Optimization.ExactLP.Slack.LPCertificate

/-! # The pair-cut request word and its complete sparse row block -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def pairCutRequestWord (G : Instance) (x : Point G) (s t : G.GadgetVertex)
    (blocks : List (Finset G.GadgetVertex)) : Word :=
  slackContextWord (graphWord G)
    (slackContextWord (pointWord x)
      (slackContextWord (pairCutTerminalRanksWord G s t) (wordBatch (blocks.map (pairCutBlockMaskWord G)))))

private def pairCutSparseRowOrder (G : Instance) (blocks : List (Finset G.GadgetVertex)) : List (PairCutRow G) :=
  let pairs := listCartesian (pairCutVertices G) (pairCutVertices G)
  (listBothOrientations (pairCutColumnOrder G)).map (fun (a, b) => .box a b) ++
    ([.source, .sink] ++
      (blocks.flatMap (fun B => pairs.map (fun (u, v) => .contraction B u v)) ++
        (listBothOrientations (pairCutPaths G)).map (fun (e, b) => .pathGap e b)))

private theorem pair_cut_split_row_order (G : Instance) (blocks : List (Finset G.GadgetVertex)) :
    pairCutRowOrder G blocks = pairCutSparseRowOrder G blocks ++
      (listBothOrientations (slackLPColumnOrder G)).map (fun (a, b) => PairCutRow.balance a b) := by
  simp only [pairCutRowOrder, pairCutSparseRowOrder, List.append_assoc]

private noncomputable def pairCutSparseLPRowsMachine : PolyMachine :=
  let graph := keepFrameContextMachine
  let query := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let endpointRanks := composePolyMachines query keepFrameContextMachine
  let masks := composePolyMachines query takeFramePayloadMachine
  let boxes := composePolyMachines graph pairCutGraphBoxRowsMachine
  let terminals := composePolyMachines (pairOutputMachine graph endpointRanks) pairCutGraphTerminalRowsMachine
  let contract := composePolyMachines (pairOutputMachine graph masks) pairCutGraphContractionRowsMachine
  let paths := composePolyMachines graph pairCutGraphPathGapRowsMachine
  concatenateOutputsMachine boxes (concatenateOutputsMachine terminals (concatenateOutputsMachine contract paths))

private theorem pair_cut_sparse_lp_rows_machine_computes (G : Instance) (x : Point G)
    (s t : G.GadgetVertex) (blocks : List (Finset G.GadgetVertex)) :
    pairCutSparseLPRowsMachine.computes (pairCutRequestWord G x s t blocks)
      ((pairCutSparseRowOrder G blocks).flatMap fun r => encodeListedLPRow (pairCutListedRow G x s t r)) := by
  let masks := wordBatch (blocks.map (pairCutBlockMaskWord G))
  let ranks := pairCutTerminalRanksWord G s t
  let query := slackContextWord ranks masks
  let front := slackContextWord (pointWord x) query
  have hGraph := keep_frame_context_machine_computes (graphWord G) front
  have hFront := take_frame_payload_computes (graphWord G) front
  have hQuery := compose_poly_machines_computes _ _ _ _ _ hFront (take_frame_payload_computes (pointWord x) query)
  have hRanks := compose_poly_machines_computes _ _ _ _ _ hQuery (keep_frame_context_machine_computes ranks masks)
  have hMasks := compose_poly_machines_computes _ _ _ _ _ hQuery (take_frame_payload_computes ranks masks)
  have hBounds := compose_poly_machines_computes _ _ _ _ _ hGraph (pair_cut_graph_box_rows_machine_computes G x s t)
  have hTerminals := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hGraph hRanks)
    (pair_cut_graph_terminal_rows_machine_computes G x s t)
  have hContract := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hGraph hMasks)
    (pair_cut_graph_contraction_rows_machine_computes G x s t blocks)
  have hPaths := compose_poly_machines_computes _ _ _ _ _ hGraph (pair_cut_graph_path_gap_rows_machine_computes G x s t)
  have h := concatenate_outputs_machine_computes hBounds (concatenate_outputs_machine_computes hTerminals
    (concatenate_outputs_machine_computes hContract hPaths))
  simpa only [pairCutSparseLPRowsMachine, pairCutRequestWord, front, query, ranks, masks,
    pairCutSparseRowOrder, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] using h

end BoundedWeights.ExactLP
