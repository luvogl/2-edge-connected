module

public import Solution.Optimization.ExactLP.Separation.ContractedOrdinaryCutLP
public import Solution.Optimization.ExactLP.Separation.OrdinaryCutLPEncoding
import all Solution.Optimization.ExactLP.Machines.Batch
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Separation.ContractedOrdinaryCutLP
import all Solution.Optimization.ExactLP.Separation.OrdinaryCutLP
import all Solution.Optimization.ExactLP.Separation.OrdinaryCutLPEncoding
import all Solution.Optimization.ExactLP.Separation.OrdinaryCutRowEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutContractionEncoding
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Slack.LPCertificate
import all Solution.Optimization.ExactLP.Slack.ResidualQueries

/-! # Encoding block equalities for an ordinary minimum-cut query -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def ordinaryBlockMaskWord (G : Instance) (B : Shore G) : Word :=
  wordBatch (List.ofFn (fun v : Fin G.n => [decide (v ∈ B)]))

private noncomputable def ordinaryContractionRowMachine : PolyMachine :=
  ordinarySparseRowMachine contractionDimensionsMachine (mapWordMachine (fun _ => []) (ratWord 0))
    contractionVertexAddressesMachine (absentPathAddressesMachine contractionDimensionsMachine)

set_option maxHeartbeats 700000 in
private theorem ordinary_contraction_row_machine_computes (G : Instance) (B : Shore G) (u v : Fin G.n) :
    ordinaryContractionRowMachine.computes
      (slackContextWord (unaryNatWord v.val) (slackContextWord (unaryNatWord u.val)
        (slackContextWord (ordinaryCutDimensionsWord G) (ordinaryBlockMaskWord G B))))
      (encodeListedLPRow (ordinaryCutListedRow G (ordinaryBlockRow G B u v))) := by
  let dim := ordinaryCutDimensionsWord G
  let mask := ordinaryBlockMaskWord G B
  let shared := slackContextWord dim mask
  let rest := slackContextWord (unaryNatWord u.val) shared
  let input := slackContextWord (unaryNatWord v.val) rest
  have hOuter := take_frame_payload_computes (unaryNatWord v.val) rest
  have hU := compose_poly_machines_computes _ _ _ _ _ hOuter
    (keep_frame_context_machine_computes (unaryNatWord u.val) shared)
  have hV := keep_frame_context_machine_computes (unaryNatWord v.val) rest
  have hShared := compose_poly_machines_computes _ _ _ _ _ hOuter
    (take_frame_payload_computes (unaryNatWord u.val) shared)
  have hDim := compose_poly_machines_computes _ _ _ _ _ hShared (keep_frame_context_machine_computes dim mask)
  have hMask := compose_poly_machines_computes _ _ _ _ _ hShared (take_frame_payload_computes dim mask)
  have hMem (k : Fin G.n) :
      unaryWordBatchAtMachine.computes (slackContextWord (unaryNatWord k.val) mask) [decide (k ∈ B)] := by
    let entries := List.ofFn (fun w : Fin G.n => [decide (w ∈ B)])
    have hk : k.val < entries.length := by simpa only [entries, List.length_ofFn] using k.isLt
    simpa only [mask, ordinaryBlockMaskWord, entries, List.getElem_ofFn, Fin.eta] using
      unary_word_batch_at_machine_computes entries k.val hk
  have hu := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hU hMask) (hMem u)
  have hv := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hV hMask) (hMem v)
  have hValid := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hu
      (pair_output_machine_computes _ _ _ _ _ hv (constant_word_machine_computes input [false])))
    (select_framed_word_machine_computes (decide (u ∈ B)) [decide (v ∈ B)] [false])
  have hFlag : (if decide (u ∈ B) then [decide (v ∈ B)] else [false]) = [decide (u ∈ B ∧ v ∈ B)] := by
    by_cases h : u ∈ B <;> simp [h]
  rw [hFlag] at hValid
  have hReal := pair_output_machine_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hV (count_unary_nat_word_machine_computes v.val))
    (compose_poly_machines_computes _ _ _ _ _ hU (count_unary_nat_word_machine_computes u.val))
  have hN := compose_poly_machines_computes _ _ _ _ _ hDim
    (keep_frame_context_machine_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord (G.f + G.m)) []))
  have hEnd := compose_poly_machines_computes _ _ _ _ _ hN (count_unary_nat_word_machine_computes G.n)
  have hVertices := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hValid
      (pair_output_machine_computes _ _ _ _ _ hReal (pair_output_machine_computes _ _ _ _ _ hEnd hEnd)))
    (select_framed_word_machine_computes (decide (u ∈ B ∧ v ∈ B))
      (pairedAddressWord v.val u.val) (pairedAddressWord G.n G.n))
  let a := ordinaryBlockRow G B u v
  have hAddresses :
      (if decide (u ∈ B ∧ v ∈ B) then pairedAddressWord v.val u.val else pairedAddressWord G.n G.n) =
        pairedAddressWord a.vertexNegative a.vertexPositive := by
    by_cases h : u ∈ B ∧ v ∈ B <;> simp [a, ordinaryBlockRow, h]
  rw [hAddresses] at hVertices
  have hTail := compose_poly_machines_computes _ _ _ _ _ hDim
    (take_frame_payload_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord (G.f + G.m)) []))
  have hEdgeEnd := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hTail
      (keep_frame_context_machine_computes (unaryNatWord (G.f + G.m)) []))
    (count_unary_nat_word_machine_computes (G.f + G.m))
  exact ordinary_sparse_row_machine_computes G a hDim (constant_word_machine_computes input (ratWord 0))
    hVertices (pair_output_machine_computes _ _ _ _ _ hEdgeEnd hEdgeEnd)

private noncomputable def ordinaryContractionRowsAtVertexMachine : PolyMachine :=
  let dim := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let width := composePolyMachines dim keepFrameContextMachine
  let copy := mapWordMachine (fun b => [b]) []
  composePolyMachines (pairOutputMachine width copy) (unaryIndexedBatchMachine ordinaryContractionRowMachine)

private theorem ordinary_contraction_rows_at_vertex_machine_computes (G : Instance) (B : Shore G) (u : Fin G.n) :
    ordinaryContractionRowsAtVertexMachine.computes
      (slackContextWord (unaryNatWord u.val) (slackContextWord (ordinaryCutDimensionsWord G) (ordinaryBlockMaskWord G B)))
      (((List.finRange G.n).map (fun v => ordinaryCutListedRow G (ordinaryBlockRow G B u v))).flatMap encodeListedLPRow) := by
  let shared := slackContextWord (ordinaryCutDimensionsWord G) (ordinaryBlockMaskWord G B)
  let input := slackContextWord (unaryNatWord u.val) shared
  have hDim := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes (unaryNatWord u.val) shared)
    (keep_frame_context_machine_computes (ordinaryCutDimensionsWord G) (ordinaryBlockMaskWord G B))
  have hN := compose_poly_machines_computes _ _ _ _ _ hDim
    (keep_frame_context_machine_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord (G.f + G.m)) []))
  have hCopy : (mapWordMachine (fun b => [b]) []).computes input input := by
    simpa using map_word_machine_computes (fun b => [b]) [] input
  have hRows := unary_indexed_batch_machine_computes ordinaryContractionRowMachine G.n input
    (fun v => encodeListedLPRow (ordinaryCutListedRow G (ordinaryBlockRow G B u v)))
    (ordinary_contraction_row_machine_computes G B u)
  simp only [List.flatMap_map]
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hN hCopy) hRows

private noncomputable def ordinaryContractionBlockRowsMachine : PolyMachine :=
  let width := composePolyMachines keepFrameContextMachine keepFrameContextMachine
  let copy := mapWordMachine (fun b => [b]) []
  composePolyMachines (pairOutputMachine width copy) (unaryIndexedBatchMachine ordinaryContractionRowsAtVertexMachine)

private theorem ordinary_contraction_block_rows_machine_computes (G : Instance) (B : Shore G) :
    ordinaryContractionBlockRowsMachine.computes
      (slackContextWord (ordinaryCutDimensionsWord G) (ordinaryBlockMaskWord G B))
      ((ordinaryBlockRows G B).flatMap encodeListedLPRow) := by
  let input := slackContextWord (ordinaryCutDimensionsWord G) (ordinaryBlockMaskWord G B)
  have hN := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (ordinaryCutDimensionsWord G) (ordinaryBlockMaskWord G B))
    (keep_frame_context_machine_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord (G.f + G.m)) []))
  have hCopy : (mapWordMachine (fun b => [b]) []).computes input input := by
    simpa using map_word_machine_computes (fun b => [b]) [] input
  have hRows := unary_indexed_batch_machine_computes ordinaryContractionRowsAtVertexMachine G.n input
    (fun u => ((List.finRange G.n).map (fun v => ordinaryCutListedRow G (ordinaryBlockRow G B u v))).flatMap encodeListedLPRow)
    (ordinary_contraction_rows_at_vertex_machine_computes G B)
  simp only [ordinaryBlockRows, List.flatMap_assoc]
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hN hCopy) hRows

private noncomputable def ordinaryContractionRowsMachine : PolyMachine :=
  composePolyMachines prefixFramedBatchMachine (batchMachine ordinaryContractionBlockRowsMachine)

private theorem ordinary_contraction_rows_machine_computes (G : Instance) (blocks : List (Shore G)) :
    ordinaryContractionRowsMachine.computes
      (slackContextWord (ordinaryCutDimensionsWord G) (wordBatch (blocks.map (ordinaryBlockMaskWord G))))
      ((blocks.flatMap (ordinaryBlockRows G)).flatMap encodeListedLPRow) := by
  let dim := ordinaryCutDimensionsWord G
  let mask := ordinaryBlockMaskWord G
  let job (B : Shore G) := slackContextWord dim (mask B)
  have hJobs := prefix_framed_batch_machine_computes dim (blocks.map mask)
  simp only [List.map_map, Function.comp_def] at hJobs
  have hRows := batch_machine_on_entries ordinaryContractionBlockRowsMachine blocks job
    (fun B => (ordinaryBlockRows G B).flatMap encodeListedLPRow)
    (fun B _ => ordinary_contraction_block_rows_machine_computes G B)
  rw [List.flatMap_assoc]
  exact compose_poly_machines_computes _ _ _ _ _ hJobs hRows

private def ordinaryContractedCutRequestWord (G : Instance) (x : Point G) (s t : Fin G.n)
    (blocks : List (Shore G)) : Word :=
  slackContextWord (ordinaryCutRequestWord G x s t)
    (slackContextWord (unaryNatWord blocks.length) (wordBatch (blocks.map (ordinaryBlockMaskWord G))))

private noncomputable def ordinaryContractedDimensionsMachine : PolyMachine :=
  composePolyMachines keepFrameContextMachine ordinary_request_dimensions_machine

private noncomputable def ordinaryContractedHeaderMachine : PolyMachine :=
  let dims := ordinaryContractedDimensionsMachine
  let n := composePolyMachines dims keepFrameContextMachine
  let columns := composePolyMachines dims ordinaryLPColumnCountMachine
  let rows := composePolyMachines dims ordinaryLPRowCountMachine
  let blockCount := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let extraRows := unaryProductMachine blockCount (unaryProductMachine n n)
  concatenateOutputsMachine (composePolyMachines columns countFlagsMachine)
    (composePolyMachines (unarySumMachine rows extraRows) countFlagsMachine)

private theorem ordinary_contracted_header_machine_computes (G : Instance) (x : Point G) (s t : Fin G.n)
    (blocks : List (Shore G)) :
    let lp := ordinaryContractedCutLP G x s t blocks
    ordinaryContractedHeaderMachine.computes (ordinaryContractedCutRequestWord G x s t blocks)
      (natWord lp.1.length ++ natWord lp.2.length) := by
  let request := ordinaryCutRequestWord G x s t
  let masks := wordBatch (blocks.map (ordinaryBlockMaskWord G))
  let rest := slackContextWord (unaryNatWord blocks.length) masks
  have hDim := compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes request rest)
    (ordinary_request_dimensions_machine_computes G x s t)
  have hN := compose_poly_machines_computes _ _ _ _ _ hDim
    (keep_frame_context_machine_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord (G.f + G.m)) []))
  have hCount := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes request rest)
    (keep_frame_context_machine_computes (unaryNatWord blocks.length) masks)
  have hColumns := compose_poly_machines_computes _ _ _ _ _ hDim (ordinary_lp_column_count_machine_computes G)
  have hRows := compose_poly_machines_computes _ _ _ _ _ hDim (ordinary_lp_row_count_machine_computes G s t)
  have hAll := unary_sum_machine_computes hRows (unary_product_machine_computes hCount (unary_product_machine_computes hN hN))
  have h := concatenate_outputs_machine_computes
    (compose_poly_machines_computes _ _ _ _ _ hColumns (count_unary_nat_word_machine_computes _))
    (compose_poly_machines_computes _ _ _ _ _ hAll (count_unary_nat_word_machine_computes _))
  simpa only [ordinaryContractedHeaderMachine, ordinaryContractedDimensionsMachine, ordinaryContractedCutRequestWord,
    ordinaryContractedCutLP, ordinaryCutLP, ordinaryCutObjective, List.length_append, List.length_replicate,
    List.length_ofFn, List.length_map, ordinary_blocks_row_count, request, rest, masks] using h

private noncomputable def ordinaryContractedCutLPEncoder : PolyMachine :=
  let objective := composePolyMachines keepFrameContextMachine ordinaryLPObjectiveMachine
  let baseRows := composePolyMachines keepFrameContextMachine ordinaryLPRowsMachine
  let masks := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let added := composePolyMachines (pairOutputMachine ordinaryContractedDimensionsMachine masks) ordinaryContractionRowsMachine
  concatenateOutputsMachine ordinaryContractedHeaderMachine
    (concatenateOutputsMachine objective (concatenateOutputsMachine baseRows added))

private theorem ordinary_contracted_cut_lp_encoder_computes (G : Instance) (x : Point G) (s t : Fin G.n)
    (blocks : List (Shore G)) :
    ordinaryContractedCutLPEncoder.computes (ordinaryContractedCutRequestWord G x s t blocks)
      (listedLPWord (ordinaryContractedCutLP G x s t blocks)) := by
  let request := ordinaryCutRequestWord G x s t
  let masks := wordBatch (blocks.map (ordinaryBlockMaskWord G))
  let rest := slackContextWord (unaryNatWord blocks.length) masks
  have hBase := keep_frame_context_machine_computes request rest
  have hObjective := compose_poly_machines_computes _ _ _ _ _ hBase (ordinary_lp_objective_machine_computes G x s t)
  have hRows := compose_poly_machines_computes _ _ _ _ _ hBase (ordinary_lp_rows_machine_computes G x s t)
  have hDim := compose_poly_machines_computes _ _ _ _ _ hBase (ordinary_request_dimensions_machine_computes G x s t)
  have hMasks := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes request rest)
    (take_frame_payload_computes (unaryNatWord blocks.length) masks)
  have hAdded := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hDim hMasks)
    (ordinary_contraction_rows_machine_computes G blocks)
  have h := concatenate_outputs_machine_computes (ordinary_contracted_header_machine_computes G x s t blocks)
    (concatenate_outputs_machine_computes hObjective (concatenate_outputs_machine_computes hRows hAdded))
  simpa only [ordinaryContractedCutLPEncoder, ordinaryContractedDimensionsMachine, listedLPWord,
    ordinaryContractedCutLP, ordinaryCutLP, List.flatMap_append, List.append_assoc] using h

end BoundedWeights.ExactLP
