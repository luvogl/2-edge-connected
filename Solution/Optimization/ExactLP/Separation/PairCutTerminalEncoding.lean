module

public import Solution.Optimization.ExactLP.Separation.PairCutDimensionEncoding
public import Solution.Optimization.ExactLP.Separation.PairCutSparseRows
import all Solution.Optimization.ExactLP.Machines.BinaryIndices
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Separation.PairCutDimensionEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutLPMatrix
import all Solution.Optimization.ExactLP.Separation.PairCutLPOrder
import all Solution.Optimization.ExactLP.Separation.PairCutLPSolver
import all Solution.Optimization.ExactLP.Separation.PairCutSparseEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutSparseRows
import all Solution.Optimization.ExactLP.Slack.BoxedLPHeader
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.LPCertificate
import all Solution.Optimization.ExactLP.Slack.ResidualQueries

/-! # Encoding pair-cut terminal rows from a graph and two vertex ranks -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def pairCutSparseDimensionWord (G : Instance) : Word :=
  slackContextWord (unaryNatWord (pairCutVertices G).length)
    (slackContextWord (unaryNatWord (pairCutPaths G).length) (unaryNatWord (slackLPRowOrder G).length))

private noncomputable def pairCutSparseDimensionsMachine : PolyMachine :=
  pairOutputMachine pairCutVertexCountMachine (pairOutputMachine pairCutPathCountMachine slackLPRowCountMachine)

private theorem pair_cut_sparse_dimensions_machine_computes (G : Instance) :
    pairCutSparseDimensionsMachine.computes (slackUnaryDimensionsWord G.n G.f G.m)
      (pairCutSparseDimensionWord G) :=
  pair_output_machine_computes _ _ _ _ _ (pair_cut_vertex_count_machine_computes G)
    (pair_output_machine_computes _ _ _ _ _ (pair_cut_path_count_machine_computes G)
      (slack_lp_row_count_machine_computes G))

private def pairCutTerminalRanksWord (G : Instance) (s t : G.GadgetVertex) : Word :=
  slackContextWord (natWord ((pairCutVertices G).idxOf s)) (natWord ((pairCutVertices G).idxOf t))

private noncomputable def pairCutTerminalFieldsMachine (sink : Bool) : PolyMachine :=
  let dims := keepFrameContextMachine
  let ends := takeFramePayloadMachine
  let vertices := composePolyMachines dims keepFrameContextMachine
  let pathAndMu := composePolyMachines dims takeFramePayloadMachine
  let paths := composePolyMachines pathAndMu keepFrameContextMachine
  let mu := composePolyMachines pathAndMu takeFramePayloadMachine
  let vertexEnd := composePolyMachines vertices countFlagsMachine
  let pathEnd := composePolyMachines paths countFlagsMachine
  let rank := composePolyMachines ends (if sink then takeFramePayloadMachine else keepFrameContextMachine)
  let pair := if sink then pairOutputMachine rank vertexEnd else pairOutputMachine vertexEnd rank
  let vFields := pairOutputMachine vertices pair
  let pFields := pairOutputMachine paths (pairOutputMachine pathEnd pathEnd)
  let rhs := mapWordMachine (fun _ => []) (ratWord (if sink then 0 else 1))
  pairOutputMachine rhs (pairOutputMachine vFields (pairOutputMachine pFields mu))

private theorem pair_cut_terminal_fields_machine_computes (G : Instance) (s t : G.GadgetVertex) (sink : Bool) :
    (pairCutTerminalFieldsMachine sink).computes
      (slackContextWord (pairCutSparseDimensionWord G) (pairCutTerminalRanksWord G s t))
      (pairCutSparseFieldsWord G (pairCutSparseAddresses G
        (if sink then sinkSparseTerms G t else sourceSparseTerms G s))) := by
  let vd := (pairCutVertices G).length
  let pd := (pairCutPaths G).length
  let md := (slackLPRowOrder G).length
  let pRest := slackContextWord (unaryNatWord pd) (unaryNatWord md)
  let dim := slackContextWord (unaryNatWord vd) pRest
  let start := natWord ((pairCutVertices G).idxOf s)
  let finish := natWord ((pairCutVertices G).idxOf t)
  let ranks := slackContextWord start finish
  let input := slackContextWord dim ranks
  have hDim := keep_frame_context_machine_computes dim ranks
  have hRanks := take_frame_payload_computes dim ranks
  have hV := compose_poly_machines_computes _ _ _ _ _ hDim
    (keep_frame_context_machine_computes (unaryNatWord vd) pRest)
  have hRest := compose_poly_machines_computes _ _ _ _ _ hDim
    (take_frame_payload_computes (unaryNatWord vd) pRest)
  have hP := compose_poly_machines_computes _ _ _ _ _ hRest
    (keep_frame_context_machine_computes (unaryNatWord pd) (unaryNatWord md))
  have hM := compose_poly_machines_computes _ _ _ _ _ hRest
    (take_frame_payload_computes (unaryNatWord pd) (unaryNatWord md))
  have hVEnd := compose_poly_machines_computes _ _ _ _ _ hV (count_unary_nat_word_machine_computes vd)
  have hPEnd := compose_poly_machines_computes _ _ _ _ _ hP (count_unary_nat_word_machine_computes pd)
  have hPs := pair_output_machine_computes _ _ _ _ _ hP (pair_output_machine_computes _ _ _ _ _ hPEnd hPEnd)
  have hTail := pair_output_machine_computes _ _ _ _ _ hPs hM
  cases sink
  · have hRank := compose_poly_machines_computes _ _ _ _ _ hRanks (keep_frame_context_machine_computes start finish)
    have hVs := pair_output_machine_computes _ _ _ _ _ hV
      (pair_output_machine_computes _ _ _ _ _ hVEnd hRank)
    exact pair_output_machine_computes _ _ _ _ _ (constant_word_machine_computes input (ratWord 1))
      (pair_output_machine_computes _ _ _ _ _ hVs hTail)
  · have hRank := compose_poly_machines_computes _ _ _ _ _ hRanks (take_frame_payload_computes start finish)
    have hVs := pair_output_machine_computes _ _ _ _ _ hV
      (pair_output_machine_computes _ _ _ _ _ hRank hVEnd)
    exact pair_output_machine_computes _ _ _ _ _ (constant_word_machine_computes input (ratWord 0))
      (pair_output_machine_computes _ _ _ _ _ hVs hTail)

private noncomputable def pairCutTerminalRowsMachine : PolyMachine :=
  concatenateOutputsMachine
    (composePolyMachines (pairCutTerminalFieldsMachine false) pairCutSparseRowMachine)
    (composePolyMachines (pairCutTerminalFieldsMachine true) pairCutSparseRowMachine)

private theorem pair_cut_terminal_rows_machine_computes (G : Instance) (x : Point G) (s t : G.GadgetVertex) :
    pairCutTerminalRowsMachine.computes
      (slackContextWord (pairCutSparseDimensionWord G) (pairCutTerminalRanksWord G s t))
      (encodeListedLPRow (pairCutListedRow G x s t .source) ++ encodeListedLPRow (pairCutListedRow G x s t .sink)) :=
  concatenate_outputs_machine_computes
    (compose_poly_machines_computes _ _ _ _ _
      (pair_cut_terminal_fields_machine_computes G s t false) (pair_cut_source_row_machine_computes G x s t))
    (compose_poly_machines_computes _ _ _ _ _
      (pair_cut_terminal_fields_machine_computes G s t true) (pair_cut_sink_row_machine_computes G x s t))

private noncomputable def pairCutGraphTerminalRowsMachine : PolyMachine :=
  let dims := composePolyMachines
    (composePolyMachines keepFrameContextMachine graphUnaryDimensionsMachine) pairCutSparseDimensionsMachine
  composePolyMachines (pairOutputMachine dims takeFramePayloadMachine) pairCutTerminalRowsMachine

private theorem pair_cut_graph_terminal_rows_machine_computes (G : Instance) (x : Point G)
    (s t : G.GadgetVertex) :
    pairCutGraphTerminalRowsMachine.computes (slackContextWord (graphWord G) (pairCutTerminalRanksWord G s t))
      (encodeListedLPRow (pairCutListedRow G x s t .source) ++ encodeListedLPRow (pairCutListedRow G x s t .sink)) := by
  let ranks := pairCutTerminalRanksWord G s t
  have hDims := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes (graphWord G) ranks)
      (graph_unary_dimensions_machine_computes G)) (pair_cut_sparse_dimensions_machine_computes G)
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hDims (take_frame_payload_computes (graphWord G) ranks))
    (pair_cut_terminal_rows_machine_computes G x s t)

end BoundedWeights.ExactLP
