module

public import Solution.Optimization.ExactLP.Separation.PairCutTerminalEncoding
import all Solution.Optimization.ExactLP.Machines.Batch
import all Solution.Optimization.ExactLP.Machines.BinaryIndices
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Separation.PairCutLPMatrix
import all Solution.Optimization.ExactLP.Separation.PairCutLPOrder
import all Solution.Optimization.ExactLP.Separation.PairCutLPSolver
import all Solution.Optimization.ExactLP.Separation.PairCutSparseEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutSparseRows
import all Solution.Optimization.ExactLP.Separation.PairCutTerminalEncoding
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Slack.LPCertificate
import all Solution.Optimization.ExactLP.Slack.ResidualQueries

/-! # Encoding all contraction constraints from the block membership masks -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def pairedAddressWord (negative positive : ℕ) : Word :=
  slackContextWord (natWord negative) (natWord positive)

private noncomputable def assembleSparseRowFieldsMachine (dims rhs vertexEnds pathEnds : PolyMachine) :
    PolyMachine :=
  let vertices := composePolyMachines dims keepFrameContextMachine
  let pathAndMu := composePolyMachines dims takeFramePayloadMachine
  let paths := composePolyMachines pathAndMu keepFrameContextMachine
  let mu := composePolyMachines pathAndMu takeFramePayloadMachine
  pairOutputMachine rhs (pairOutputMachine (pairOutputMachine vertices vertexEnds)
    (pairOutputMachine (pairOutputMachine paths pathEnds) mu))

private theorem assemble_sparse_row_fields_machine_computes (G : Instance) (a : PairCutSparseAddresses)
    {dims rhs vertexEnds pathEnds : PolyMachine} {input : Word}
    (hDim : dims.computes input (pairCutSparseDimensionWord G)) (hRhs : rhs.computes input (ratWord a.rhs))
    (hV : vertexEnds.computes input (pairedAddressWord a.vertexNegative a.vertexPositive))
    (hP : pathEnds.computes input (pairedAddressWord a.pathNegative a.pathPositive)) :
    (assembleSparseRowFieldsMachine dims rhs vertexEnds pathEnds).computes input (pairCutSparseFieldsWord G a) := by
  let v := unaryNatWord (pairCutVertices G).length
  let p := unaryNatWord (pairCutPaths G).length
  let m := unaryNatWord (slackLPRowOrder G).length
  have hWidth := compose_poly_machines_computes _ _ _ _ _ hDim
    (keep_frame_context_machine_computes v (slackContextWord p m))
  have hRest := compose_poly_machines_computes _ _ _ _ _ hDim
    (take_frame_payload_computes v (slackContextWord p m))
  have hPaths := compose_poly_machines_computes _ _ _ _ _ hRest (keep_frame_context_machine_computes p m)
  have hMu := compose_poly_machines_computes _ _ _ _ _ hRest (take_frame_payload_computes p m)
  exact pair_output_machine_computes _ _ _ _ _ hRhs
    (pair_output_machine_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hWidth hV)
      (pair_output_machine_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hPaths hP) hMu))

private noncomputable def absentPathAddressesMachine (dims : PolyMachine) : PolyMachine :=
  let length := composePolyMachines (composePolyMachines dims takeFramePayloadMachine) keepFrameContextMachine
  let atEnd := composePolyMachines length countFlagsMachine
  pairOutputMachine atEnd atEnd

private theorem absent_path_addresses_machine_computes (G : Instance) {dims : PolyMachine} {input : Word}
    (hDim : dims.computes input (pairCutSparseDimensionWord G)) :
    (absentPathAddressesMachine dims).computes input
      (pairedAddressWord (pairCutPaths G).length (pairCutPaths G).length) := by
  let v := unaryNatWord (pairCutVertices G).length
  let p := unaryNatWord (pairCutPaths G).length
  let m := unaryNatWord (slackLPRowOrder G).length
  have hRest := compose_poly_machines_computes _ _ _ _ _ hDim
    (take_frame_payload_computes v (slackContextWord p m))
  have hP := compose_poly_machines_computes _ _ _ _ _ hRest (keep_frame_context_machine_computes p m)
  have hEnd := compose_poly_machines_computes _ _ _ _ _ hP
    (count_unary_nat_word_machine_computes (pairCutPaths G).length)
  exact pair_output_machine_computes _ _ _ _ _ hEnd hEnd

private def pairCutBlockEntries (G : Instance) (B : Finset G.GadgetVertex) : List Word :=
  (pairCutVertices G).map fun v => [decide (v ∈ B)]

private def pairCutBlockMaskWord (G : Instance) (B : Finset G.GadgetVertex) : Word :=
  wordBatch (pairCutBlockEntries G B)

private noncomputable def contractionFirstRankMachine : PolyMachine :=
  composePolyMachines takeFramePayloadMachine keepFrameContextMachine

private noncomputable def contractionSharedMachine : PolyMachine :=
  composePolyMachines takeFramePayloadMachine takeFramePayloadMachine

private noncomputable def contractionDimensionsMachine : PolyMachine :=
  composePolyMachines contractionSharedMachine keepFrameContextMachine

private noncomputable def contractionMemberMachine (first : Bool) : PolyMachine :=
  let rank := if first then contractionFirstRankMachine else keepFrameContextMachine
  let mask := composePolyMachines contractionSharedMachine takeFramePayloadMachine
  composePolyMachines (pairOutputMachine rank mask) unaryWordBatchAtMachine

private noncomputable def contractionVertexAddressesMachine : PolyMachine :=
  let first := composePolyMachines contractionFirstRankMachine countFlagsMachine
  let second := composePolyMachines keepFrameContextMachine countFlagsMachine
  let realEnds := pairOutputMachine second first
  let width := composePolyMachines contractionDimensionsMachine keepFrameContextMachine
  let atEnd := composePolyMachines width countFlagsMachine
  let emptyEnds := pairOutputMachine atEnd atEnd
  let valid := composePolyMachines (pairOutputMachine (contractionMemberMachine true)
    (pairOutputMachine (contractionMemberMachine false) (mapWordMachine (fun _ => []) [false])))
    selectFramedWordMachine
  composePolyMachines (pairOutputMachine valid (pairOutputMachine realEnds emptyEnds)) selectFramedWordMachine

private def contractionRowInputWord (G : Instance) (B : Finset G.GadgetVertex) (i j : ℕ) : Word :=
  slackContextWord (unaryNatWord j) (slackContextWord (unaryNatWord i)
    (slackContextWord (pairCutSparseDimensionWord G) (pairCutBlockMaskWord G B)))

private noncomputable def contractionRowFromMaskMachine : PolyMachine :=
  let fields := assembleSparseRowFieldsMachine contractionDimensionsMachine (mapWordMachine (fun _ => []) (ratWord 0))
    contractionVertexAddressesMachine (absentPathAddressesMachine contractionDimensionsMachine)
  composePolyMachines fields pairCutSparseRowMachine

private theorem contraction_row_from_mask_machine_computes (G : Instance) (x : Point G)
    (s t : G.GadgetVertex) (B : Finset G.GadgetVertex) (i j : Fin (pairCutVertices G).length) :
    contractionRowFromMaskMachine.computes (contractionRowInputWord G B i.val j.val)
      (encodeListedLPRow (pairCutListedRow G x s t (.contraction B (pairCutVertices G)[i.val] (pairCutVertices G)[j.val]))) := by
  let order := pairCutVertices G
  let u := order[i.val]
  let v := order[j.val]
  let width := order.length
  let mask := pairCutBlockMaskWord G B
  let dim := pairCutSparseDimensionWord G
  let shared := slackContextWord dim mask
  let rest := slackContextWord (unaryNatWord i.val) shared
  let input := contractionRowInputWord G B i.val j.val
  have hOuter := take_frame_payload_computes (unaryNatWord j.val) rest
  have hFirst := compose_poly_machines_computes _ _ _ _ _ hOuter
    (keep_frame_context_machine_computes (unaryNatWord i.val) shared)
  have hSecond := keep_frame_context_machine_computes (unaryNatWord j.val) rest
  have hShared := compose_poly_machines_computes _ _ _ _ _ hOuter
    (take_frame_payload_computes (unaryNatWord i.val) shared)
  have hDim := compose_poly_machines_computes _ _ _ _ _ hShared (keep_frame_context_machine_computes dim mask)
  have hMask := compose_poly_machines_computes _ _ _ _ _ hShared (take_frame_payload_computes dim mask)
  have hMem (k : Fin width) :
      unaryWordBatchAtMachine.computes (slackContextWord (unaryNatWord k.val) mask) [decide (order[k.val] ∈ B)] := by
    have hk : k.val < (pairCutBlockEntries G B).length := by simpa only [pairCutBlockEntries, List.length_map] using k.isLt
    simpa only [pairCutBlockEntries, List.getElem_map, mask, pairCutBlockMaskWord, order] using
      unary_word_batch_at_machine_computes (pairCutBlockEntries G B) k.val hk
  have hU := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hFirst hMask) (hMem i)
  have hV := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hSecond hMask) (hMem j)
  have hValid := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hU
      (pair_output_machine_computes _ _ _ _ _ hV (constant_word_machine_computes input [false])))
    (select_framed_word_machine_computes (decide (u ∈ B)) [decide (v ∈ B)] [false])
  have hFlag : (if decide (u ∈ B) then [decide (v ∈ B)] else [false]) = [decide (u ∈ B ∧ v ∈ B)] := by
    by_cases h : u ∈ B <;> simp [h]
  rw [hFlag] at hValid
  have hReal := pair_output_machine_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hSecond (count_unary_nat_word_machine_computes j.val))
    (compose_poly_machines_computes _ _ _ _ _ hFirst (count_unary_nat_word_machine_computes i.val))
  have hEnd := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hDim (keep_frame_context_machine_computes (unaryNatWord width)
      (slackContextWord (unaryNatWord (pairCutPaths G).length) (unaryNatWord (slackLPRowOrder G).length))))
    (count_unary_nat_word_machine_computes width)
  have hSelected := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hValid
      (pair_output_machine_computes _ _ _ _ _ hReal (pair_output_machine_computes _ _ _ _ _ hEnd hEnd)))
    (select_framed_word_machine_computes (decide (u ∈ B ∧ v ∈ B))
      (pairedAddressWord j.val i.val) (pairedAddressWord width width))
  let a := pairCutSparseAddresses G (contractionSparseTerms G B u v)
  have hEnds : (if decide (u ∈ B ∧ v ∈ B) then pairedAddressWord j.val i.val else pairedAddressWord width width) =
      pairedAddressWord a.vertexNegative a.vertexPositive := by
    by_cases h : u ∈ B ∧ v ∈ B <;>
      simp [h, a, contractionSparseTerms, pairCutSparseAddresses, scopedAddress, u, v, order, width,
        (pair_cut_vertices_nodup G).idxOf_getElem]
  rw [hEnds] at hSelected
  have hRhs : a.rhs = 0 := by by_cases h : u ∈ B ∧ v ∈ B <;> simp [a, contractionSparseTerms, h, pairCutSparseAddresses]
  have hPath : (a.pathNegative, a.pathPositive) = ((pairCutPaths G).length, (pairCutPaths G).length) := by
    by_cases h : u ∈ B ∧ v ∈ B <;> simp [a, contractionSparseTerms, h, pairCutSparseAddresses, scopedAddress]
  have hP := absent_path_addresses_machine_computes G hDim
  have hPEq := congrArg (Function.uncurry pairedAddressWord) hPath
  change pairedAddressWord a.pathNegative a.pathPositive =
    pairedAddressWord (pairCutPaths G).length (pairCutPaths G).length at hPEq
  rw [← hPEq] at hP
  have hRhsOut : (mapWordMachine (fun _ => []) (ratWord 0)).computes input (ratWord a.rhs) := by
    rw [hRhs]
    exact constant_word_machine_computes input (ratWord 0)
  have hFields := assemble_sparse_row_fields_machine_computes G a hDim hRhsOut hSelected hP
  exact compose_poly_machines_computes _ _ _ _ _ hFields (pair_cut_contraction_row_machine_computes G x s t B u v)

private theorem flat_map_fin_range_get_elem {A B : Type*} (xs : List A) (f : A → List B) :
    (List.finRange xs.length).flatMap (fun i => f xs[i.val]) = xs.flatMap f := by
  have h := List.ofFn_getElem_eq_map xs f
  rw [List.ofFn_eq_map] at h
  exact congrArg List.flatten h

private noncomputable def contractionRowsForVertexMachine : PolyMachine :=
  let dims := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let width := composePolyMachines dims keepFrameContextMachine
  composePolyMachines (pairOutputMachine width (mapWordMachine (fun b => [b]) []))
    (unaryIndexedBatchMachine contractionRowFromMaskMachine)

private theorem contraction_rows_for_vertex_machine_computes (G : Instance) (x : Point G)
    (s t : G.GadgetVertex) (B : Finset G.GadgetVertex) (i : Fin (pairCutVertices G).length) :
    contractionRowsForVertexMachine.computes
      (slackContextWord (unaryNatWord i.val) (slackContextWord (pairCutSparseDimensionWord G) (pairCutBlockMaskWord G B)))
      ((pairCutVertices G).flatMap (fun v => encodeListedLPRow
        (pairCutListedRow G x s t (.contraction B (pairCutVertices G)[i.val] v)))) := by
  let vs := pairCutVertices G
  let dim := pairCutSparseDimensionWord G
  let mask := pairCutBlockMaskWord G B
  let shared := slackContextWord dim mask
  let input := slackContextWord (unaryNatWord i.val) shared
  have hDim := compose_poly_machines_computes _ _ _ _ _
    (take_frame_payload_computes (unaryNatWord i.val) shared) (keep_frame_context_machine_computes dim mask)
  have hWidth := compose_poly_machines_computes _ _ _ _ _ hDim
    (keep_frame_context_machine_computes (unaryNatWord vs.length)
      (slackContextWord (unaryNatWord (pairCutPaths G).length) (unaryNatWord (slackLPRowOrder G).length)))
  have hKeep : (mapWordMachine (fun b => [b]) []).computes input input := by
    simpa using map_word_machine_computes (fun b => [b]) [] input
  let row := fun v => encodeListedLPRow (pairCutListedRow G x s t (.contraction B vs[i.val] v))
  have hBatch := unary_indexed_batch_machine_computes contractionRowFromMaskMachine vs.length
    input (fun j => row vs[j.val]) (contraction_row_from_mask_machine_computes G x s t B i)
  rw [flat_map_fin_range_get_elem] at hBatch
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hWidth hKeep) hBatch

private def pairCutBlockRowsWord (G : Instance) (x : Point G) (s t : G.GadgetVertex)
    (B : Finset G.GadgetVertex) : Word :=
  (listCartesian (pairCutVertices G) (pairCutVertices G)).flatMap fun (u, v) =>
    encodeListedLPRow (pairCutListedRow G x s t (.contraction B u v))

private noncomputable def contractionBlockRowsMachine : PolyMachine :=
  let width := composePolyMachines keepFrameContextMachine keepFrameContextMachine
  composePolyMachines (pairOutputMachine width (mapWordMachine (fun b => [b]) []))
    (unaryIndexedBatchMachine contractionRowsForVertexMachine)

private theorem contraction_block_rows_machine_computes (G : Instance) (x : Point G)
    (s t : G.GadgetVertex) (B : Finset G.GadgetVertex) :
    contractionBlockRowsMachine.computes
      (slackContextWord (pairCutSparseDimensionWord G) (pairCutBlockMaskWord G B)) (pairCutBlockRowsWord G x s t B) := by
  let vs := pairCutVertices G
  let dim := pairCutSparseDimensionWord G
  let mask := pairCutBlockMaskWord G B
  let input := slackContextWord dim mask
  have hWidth := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes dim mask)
    (keep_frame_context_machine_computes (unaryNatWord vs.length)
      (slackContextWord (unaryNatWord (pairCutPaths G).length) (unaryNatWord (slackLPRowOrder G).length)))
  have hKeep : (mapWordMachine (fun b => [b]) []).computes input input := by
    simpa using map_word_machine_computes (fun b => [b]) [] input
  let rows := fun u => vs.flatMap fun v => encodeListedLPRow (pairCutListedRow G x s t (.contraction B u v))
  have hBatch := unary_indexed_batch_machine_computes contractionRowsForVertexMachine vs.length
    input (fun i => rows vs[i.val]) (contraction_rows_for_vertex_machine_computes G x s t B)
  rw [flat_map_fin_range_get_elem] at hBatch
  have hWord : vs.flatMap rows = pairCutBlockRowsWord G x s t B := by
    simp only [pairCutBlockRowsWord, listCartesian, List.flatMap_assoc, List.flatMap_map, vs, rows]
  rw [hWord] at hBatch
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hWidth hKeep) hBatch

private noncomputable def pairCutContractionRowsMachine : PolyMachine :=
  composePolyMachines prefixFramedBatchMachine (batchMachine contractionBlockRowsMachine)

private theorem pair_cut_contraction_rows_machine_computes (G : Instance) (x : Point G)
    (s t : G.GadgetVertex) (blocks : List (Finset G.GadgetVertex)) :
    pairCutContractionRowsMachine.computes
      (slackContextWord (pairCutSparseDimensionWord G) (wordBatch (blocks.map (pairCutBlockMaskWord G))))
      (blocks.flatMap (pairCutBlockRowsWord G x s t)) := by
  let dim := pairCutSparseDimensionWord G
  let input (B : Finset G.GadgetVertex) := slackContextWord dim (pairCutBlockMaskWord G B)
  have hJobs := prefix_framed_batch_machine_computes dim (blocks.map (pairCutBlockMaskWord G))
  simp only [List.map_map, Function.comp_def] at hJobs
  have hRows := batch_machine_on_entries contractionBlockRowsMachine blocks input (pairCutBlockRowsWord G x s t)
    (fun B _ => contraction_block_rows_machine_computes G x s t B)
  exact compose_poly_machines_computes _ _ _ _ _ hJobs hRows

private noncomputable def pairCutGraphContractionRowsMachine : PolyMachine :=
  let dims := composePolyMachines
    (composePolyMachines keepFrameContextMachine graphUnaryDimensionsMachine) pairCutSparseDimensionsMachine
  composePolyMachines (pairOutputMachine dims takeFramePayloadMachine) pairCutContractionRowsMachine

/-- From the graph and the ordered block masks, emit all contraction rows
in the same order as the listed LP. -/
private theorem pair_cut_graph_contraction_rows_machine_computes (G : Instance) (x : Point G)
    (s t : G.GadgetVertex) (blocks : List (Finset G.GadgetVertex)) :
    pairCutGraphContractionRowsMachine.computes
      (slackContextWord (graphWord G) (wordBatch (blocks.map (pairCutBlockMaskWord G))))
      ((blocks.flatMap (fun B => (listCartesian (pairCutVertices G) (pairCutVertices G)).map
        (fun (u, v) => PairCutRow.contraction B u v))).flatMap
        (fun r => encodeListedLPRow (pairCutListedRow G x s t r))) := by
  let masks := wordBatch (blocks.map (pairCutBlockMaskWord G))
  have hDim := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes (graphWord G) masks)
      (graph_unary_dimensions_machine_computes G)) (pair_cut_sparse_dimensions_machine_computes G)
  have h := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hDim (take_frame_payload_computes (graphWord G) masks))
    (pair_cut_contraction_rows_machine_computes G x s t blocks)
  simp only [List.flatMap_assoc, List.flatMap_map]
  change PolyMachine.computes _ _ (blocks.flatMap (pairCutBlockRowsWord G x s t))
  exact h

end BoundedWeights.ExactLP
