module

public import Solution.Optimization.ExactLP.Separation.OrdinaryCutLP
public import Solution.Optimization.ExactLP.Separation.PairCutContractionEncoding
import all Solution.Optimization.ExactLP.Machines.BinaryIndices
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Separation.OrdinaryCutLP
import all Solution.Optimization.ExactLP.Separation.PairCutContractionEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutSparseEncoding
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.InputParsing
import all Solution.Optimization.ExactLP.Slack.LPCertificate
import all Solution.Optimization.ExactLP.Slack.OperandLookup
import all Solution.Optimization.ExactLP.Slack.ResidualQueries

/-! # Sparse encoding of the ordinary minimum-cut LP rows -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def ordinaryCutDimensionsWord (G : Instance) : Word :=
  slackContextWord (unaryNatWord G.n) (slackContextWord (unaryNatWord (G.f + G.m)) [])

private noncomputable def ordinaryCutDimensionsMachine : PolyMachine :=
  let counts := takeFramePayloadMachine
  let edges := unarySumMachine (composePolyMachines counts keepFrameContextMachine)
    (composePolyMachines counts takeFramePayloadMachine)
  pairOutputMachine keepFrameContextMachine (pairOutputMachine edges (mapWordMachine (fun _ => []) []))

private theorem ordinary_cut_dimensions_machine_computes (G : Instance) :
    ordinaryCutDimensionsMachine.computes (slackUnaryDimensionsWord G.n G.f G.m) (ordinaryCutDimensionsWord G) := by
  let counts := slackContextWord (unaryNatWord G.f) (unaryNatWord G.m)
  let input := slackUnaryDimensionsWord G.n G.f G.m
  have hCounts := take_frame_payload_computes (unaryNatWord G.n) counts
  have hF := compose_poly_machines_computes _ _ _ _ _ hCounts
    (keep_frame_context_machine_computes (unaryNatWord G.f) (unaryNatWord G.m))
  have hM := compose_poly_machines_computes _ _ _ _ _ hCounts
    (take_frame_payload_computes (unaryNatWord G.f) (unaryNatWord G.m))
  exact pair_output_machine_computes _ _ _ _ _ (keep_frame_context_machine_computes (unaryNatWord G.n) counts)
    (pair_output_machine_computes _ _ _ _ _ (unary_sum_machine_computes hF hM) (constant_word_machine_computes input []))

private noncomputable def ordinarySparseRowMachine (dims rhs vertices edges : PolyMachine) : PolyMachine :=
  composePolyMachines (assembleSparseRowFieldsMachine dims rhs vertices edges) pairCutSparseRowMachine

private theorem ordinary_sparse_row_machine_computes (G : Instance) (a : PairCutSparseAddresses)
    {dims rhs vertices edges : PolyMachine} {input : Word}
    (hDim : dims.computes input (ordinaryCutDimensionsWord G)) (hRhs : rhs.computes input (ratWord a.rhs))
    (hV : vertices.computes input (pairedAddressWord a.vertexNegative a.vertexPositive))
    (hE : edges.computes input (pairedAddressWord a.pathNegative a.pathPositive)) :
    (ordinarySparseRowMachine dims rhs vertices edges).computes input (encodeListedLPRow (ordinaryCutListedRow G a)) := by
  let v := unaryNatWord G.n
  let e := unaryNatWord (G.f + G.m)
  let vFields := differenceFieldsWord G.n a.vertexPositive a.vertexNegative
  let eFields := differenceFieldsWord (G.f + G.m) a.pathPositive a.pathNegative
  let tail := slackContextWord eFields []
  let front := slackContextWord vFields tail
  have hN := compose_poly_machines_computes _ _ _ _ _ hDim (keep_frame_context_machine_computes v (slackContextWord e []))
  have hTail := compose_poly_machines_computes _ _ _ _ _ hDim (take_frame_payload_computes v (slackContextWord e []))
  have hW := compose_poly_machines_computes _ _ _ _ _ hTail (keep_frame_context_machine_computes e [])
  have hEmpty := compose_poly_machines_computes _ _ _ _ _ hTail (take_frame_payload_computes e [])
  have hFields := pair_output_machine_computes _ _ _ _ _ hRhs
    (pair_output_machine_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hN hV)
      (pair_output_machine_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hW hE) hEmpty))
  have hReadRhs := keep_frame_context_machine_computes (ratWord a.rhs) front
  have hFront := take_frame_payload_computes (ratWord a.rhs) front
  have hReadV := compose_poly_machines_computes _ _ _ _ _ hFront (keep_frame_context_machine_computes vFields tail)
  have hReadTail := compose_poly_machines_computes _ _ _ _ _ hFront (take_frame_payload_computes vFields tail)
  have hReadE := compose_poly_machines_computes _ _ _ _ _ hReadTail (keep_frame_context_machine_computes eFields [])
  have hReadEmpty := compose_poly_machines_computes _ _ _ _ _ hReadTail (take_frame_payload_computes eFields [])
  have hVOut := compose_poly_machines_computes _ _ _ _ _ hReadV
    (difference_coefficients_machine_computes G.n a.vertexPositive a.vertexNegative)
  have hEOut := compose_poly_machines_computes _ _ _ _ _ hReadE
    (difference_coefficients_machine_computes (G.f + G.m) a.pathPositive a.pathNegative)
  have hLast := compose_poly_machines_computes _ _ _ _ _ hReadEmpty (zero_coefficients_machine_computes 0)
  have hOut := concatenate_outputs_machine_computes hReadRhs
    (concatenate_outputs_machine_computes hVOut (concatenate_outputs_machine_computes hEOut hLast))
  have hWord : (ratWord a.rhs ++
      ((differenceCoefficients G.n a.vertexPositive a.vertexNegative).flatMap ratWord ++
        ((differenceCoefficients (G.f + G.m) a.pathPositive a.pathNegative).flatMap ratWord ++
          (List.replicate 0 (0 : ℚ)).flatMap ratWord))) = encodeListedLPRow (ordinaryCutListedRow G a) := by
    simp only [ordinaryCutListedRow, encodeListedLPRow, List.flatMap_append, List.replicate_zero, List.flatMap_nil,
      List.append_nil]
  rw [hWord] at hOut
  exact compose_poly_machines_computes _ _ _ _ _ hFields hOut

private noncomputable def ordinaryBoxRowMachine (edge upper : Bool) : PolyMachine :=
  let dim := takeFramePayloadMachine
  let rank := composePolyMachines keepFrameContextMachine countFlagsMachine
  let n := composePolyMachines (composePolyMachines dim keepFrameContextMachine) countFlagsMachine
  let m := composePolyMachines (composePolyMachines (composePolyMachines dim takeFramePayloadMachine)
    keepFrameContextMachine) countFlagsMachine
  let ends (sentinel : PolyMachine) := if upper then pairOutputMachine rank sentinel else pairOutputMachine sentinel rank
  let vertices := if edge then pairOutputMachine n n else ends n
  let edges := if edge then ends m else pairOutputMachine m m
  ordinarySparseRowMachine dim (mapWordMachine (fun _ => []) (ratWord (if upper then -1 else 0))) vertices edges

private theorem ordinary_box_row_machine_core (G : Instance) (i : ℕ) (edge upper : Bool) :
    let a : PairCutSparseAddresses :=
      if edge then
        ⟨if upper then -1 else 0, G.n, G.n, if upper then G.f + G.m else i, if upper then i else G.f + G.m⟩
      else
        ⟨if upper then -1 else 0, if upper then G.n else i, if upper then i else G.n, G.f + G.m, G.f + G.m⟩
    (ordinaryBoxRowMachine edge upper).computes (slackContextWord (unaryNatWord i) (ordinaryCutDimensionsWord G))
      (encodeListedLPRow (ordinaryCutListedRow G a)) := by
  let dim := ordinaryCutDimensionsWord G
  let input := slackContextWord (unaryNatWord i) dim
  have hDim := take_frame_payload_computes (unaryNatWord i) dim
  have hRank := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (unaryNatWord i) dim) (count_unary_nat_word_machine_computes i)
  have hN := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hDim
      (keep_frame_context_machine_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord (G.f + G.m)) [])))
    (count_unary_nat_word_machine_computes G.n)
  have hTail := compose_poly_machines_computes _ _ _ _ _ hDim
    (take_frame_payload_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord (G.f + G.m)) []))
  have hM := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hTail
      (keep_frame_context_machine_computes (unaryNatWord (G.f + G.m)) []))
    (count_unary_nat_word_machine_computes (G.f + G.m))
  let rhs := fun b : Bool => constant_word_machine_computes input (ratWord (if b then -1 else 0))
  cases edge <;> cases upper
  · exact ordinary_sparse_row_machine_computes G _ hDim (rhs false)
      (pair_output_machine_computes _ _ _ _ _ hN hRank) (pair_output_machine_computes _ _ _ _ _ hM hM)
  · exact ordinary_sparse_row_machine_computes G _ hDim (rhs true)
      (pair_output_machine_computes _ _ _ _ _ hRank hN) (pair_output_machine_computes _ _ _ _ _ hM hM)
  · exact ordinary_sparse_row_machine_computes G _ hDim (rhs false)
      (pair_output_machine_computes _ _ _ _ _ hN hN) (pair_output_machine_computes _ _ _ _ _ hM hRank)
  · exact ordinary_sparse_row_machine_computes G _ hDim (rhs true)
      (pair_output_machine_computes _ _ _ _ _ hN hN) (pair_output_machine_computes _ _ _ _ _ hRank hM)

private noncomputable def ordinaryTerminalRowMachine (sink : Bool) : PolyMachine :=
  let dim := keepFrameContextMachine
  let ranks := takeFramePayloadMachine
  let n := composePolyMachines (composePolyMachines dim keepFrameContextMachine) countFlagsMachine
  let m := composePolyMachines (composePolyMachines (composePolyMachines dim takeFramePayloadMachine)
    keepFrameContextMachine) countFlagsMachine
  let rank := composePolyMachines ranks (if sink then takeFramePayloadMachine else keepFrameContextMachine)
  let vertices := if sink then pairOutputMachine rank n else pairOutputMachine n rank
  ordinarySparseRowMachine dim (mapWordMachine (fun _ => []) (ratWord (if sink then 0 else 1)))
    vertices (pairOutputMachine m m)

private theorem ordinary_terminal_row_machine_computes (G : Instance) (s t : Fin G.n) (sink : Bool) :
    (ordinaryTerminalRowMachine sink).computes
      (slackContextWord (ordinaryCutDimensionsWord G) (pairedAddressWord s.val t.val))
      (encodeListedLPRow (ordinaryCutListedRow G (if sink then ordinarySinkRow G t else ordinarySourceRow G s))) := by
  let dim := ordinaryCutDimensionsWord G
  let ranks := pairedAddressWord s.val t.val
  let input := slackContextWord dim ranks
  have hDim := keep_frame_context_machine_computes dim ranks
  have hRanks := take_frame_payload_computes dim ranks
  have hN := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hDim
      (keep_frame_context_machine_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord (G.f + G.m)) [])))
    (count_unary_nat_word_machine_computes G.n)
  have hTail := compose_poly_machines_computes _ _ _ _ _ hDim
    (take_frame_payload_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord (G.f + G.m)) []))
  have hM := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hTail (keep_frame_context_machine_computes (unaryNatWord (G.f + G.m)) []))
    (count_unary_nat_word_machine_computes (G.f + G.m))
  have hS := compose_poly_machines_computes _ _ _ _ _ hRanks (keep_frame_context_machine_computes (natWord s.val) (natWord t.val))
  have hT := compose_poly_machines_computes _ _ _ _ _ hRanks (take_frame_payload_computes (natWord s.val) (natWord t.val))
  cases sink
  · exact ordinary_sparse_row_machine_computes G _ hDim (constant_word_machine_computes input (ratWord 1))
      (pair_output_machine_computes _ _ _ _ _ hN hS) (pair_output_machine_computes _ _ _ _ _ hM hM)
  · exact ordinary_sparse_row_machine_computes G _ hDim (constant_word_machine_computes input (ratWord 0))
      (pair_output_machine_computes _ _ _ _ _ hT hN) (pair_output_machine_computes _ _ _ _ _ hM hM)

private theorem ordinary_edge_at_offset (G : Instance) (i : OrdinaryEdgeIndex G) :
    slackPhysicalEdgeOffset (ordinaryEdgeAt G i) = i.val := by
  have h := congrArg Fin.val ((ordinaryEdgeAt G).symm_apply_apply i)
  cases he : ordinaryEdgeAt G i with
  | inl f =>
    change ((ordinaryEdgeAt G).symm (ordinaryEdgeAt G i)).val = i.val at h
    rw [he] at h
    simpa only [ordinaryEdgeAt, Equiv.symm_symm, finSumFinEquiv_apply_left, Fin.val_castAdd,
      slackPhysicalEdgeOffset] using h
  | inr e =>
    change ((ordinaryEdgeAt G).symm (ordinaryEdgeAt G i)).val = i.val at h
    rw [he] at h
    simpa only [ordinaryEdgeAt, Equiv.symm_symm, finSumFinEquiv_apply_right, Fin.val_natAdd,
      slackPhysicalEdgeOffset] using h

private noncomputable def ordinaryGapRowMachine (reverse : Bool) : PolyMachine :=
  let rank := composePolyMachines keepFrameContextMachine countFlagsMachine
  let shared := takeFramePayloadMachine
  let dim := composePolyMachines shared keepFrameContextMachine
  let graph := composePolyMachines shared takeFramePayloadMachine
  let edge := composePolyMachines (concatenateOutputsMachine rank graph) graphEdgeLookupMachine
  let a := composePolyMachines edge takeEncodedNatMachine
  let b := composePolyMachines edge encodedEdgeHeadMachine
  let ends := if reverse then pairOutputMachine b a else pairOutputMachine a b
  let m := composePolyMachines (composePolyMachines (composePolyMachines dim takeFramePayloadMachine)
    keepFrameContextMachine) countFlagsMachine
  ordinarySparseRowMachine dim (mapWordMachine (fun _ => []) (ratWord 0)) ends (pairOutputMachine m rank)

private theorem ordinary_gap_row_machine_computes (G : Instance) (i : OrdinaryEdgeIndex G) (reverse : Bool) :
    (ordinaryGapRowMachine reverse).computes
      (slackContextWord (unaryNatWord i.val) (slackContextWord (ordinaryCutDimensionsWord G) (graphWord G)))
      (encodeListedLPRow (ordinaryCutListedRow G (ordinaryGapRow G i reverse))) := by
  let dim := ordinaryCutDimensionsWord G
  let graph := graphWord G
  let shared := slackContextWord dim graph
  let input := slackContextWord (unaryNatWord i.val) shared
  let e := ordinaryEdgeAt G i
  let a := (G.ends e).1.val
  let b := (G.ends e).2.val
  have hRank := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (unaryNatWord i.val) shared) (count_unary_nat_word_machine_computes i.val)
  have hShared := take_frame_payload_computes (unaryNatWord i.val) shared
  have hDim := compose_poly_machines_computes _ _ _ _ _ hShared (keep_frame_context_machine_computes dim graph)
  have hGraph := compose_poly_machines_computes _ _ _ _ _ hShared (take_frame_payload_computes dim graph)
  have hLookup := graph_edge_lookup_machine_computes G e
  rw [show slackPhysicalEdgeOffset e = i.val from ordinary_edge_at_offset G i] at hLookup
  have hEdge := compose_poly_machines_computes _ _ _ _ _ (concatenate_outputs_machine_computes hRank hGraph) hLookup
  have hA := compose_poly_machines_computes _ _ _ _ _ hEdge (take_encoded_nat_machine_computes a (natWord b))
  have hBWord := encoded_edge_head_machine_computes a b []
  rw [List.append_nil] at hBWord
  have hB := compose_poly_machines_computes _ _ _ _ _ hEdge hBWord
  have hTail := compose_poly_machines_computes _ _ _ _ _ hDim
    (take_frame_payload_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord (G.f + G.m)) []))
  have hM := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hTail (keep_frame_context_machine_computes (unaryNatWord (G.f + G.m)) []))
    (count_unary_nat_word_machine_computes (G.f + G.m))
  have hGaps := pair_output_machine_computes _ _ _ _ _ hM hRank
  cases reverse
  · exact ordinary_sparse_row_machine_computes G _ hDim (constant_word_machine_computes input (ratWord 0))
      (pair_output_machine_computes _ _ _ _ _ hA hB) hGaps
  · exact ordinary_sparse_row_machine_computes G _ hDim (constant_word_machine_computes input (ratWord 0))
      (pair_output_machine_computes _ _ _ _ _ hB hA) hGaps

end BoundedWeights.ExactLP
