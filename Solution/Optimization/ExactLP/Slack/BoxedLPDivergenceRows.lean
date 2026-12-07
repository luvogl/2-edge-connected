module

public import Solution.Optimization.ExactLP.Slack.BoxedLPCapacityRows
public import Solution.Optimization.ExactLP.Slack.BoxedLPDivergenceLayout
import all Solution.Optimization.ExactLP.Slack.BoxedLPCapacityRows
import all Solution.Optimization.ExactLP.Slack.BoxedLPDivergenceLayout
import Solution.Optimization.ExactLP.Imports

/-! # Flow conservation and source-value rows of the boxed least-slack LP -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def pairDivergenceDataWord (G : Instance) (p : SlackFlowPair G) : Word :=
  slackContextWord (slackLPPairIndex G p) (slackContextWord (slackUnaryDimensionsWord G.n G.f G.m)
    (slackContextWord (slackContextWord (unaryNatWord (slackPairFlowBefore p)) (unaryNatWord (slackPairFlowAfter p)))
      (boxedPairArcFieldsWord G p)))

private noncomputable def pairDivergenceDataMachine : PolyMachine :=
  let pair := takeFramePayloadMachine
  let dims := boxedPairDimensionsMachine
  let padding := composePolyMachines (pairOutputMachine pair dims) pairFlowPaddingMachine
  pairOutputMachine pair (pairOutputMachine dims (pairOutputMachine padding boxedPairArcFieldsMachine))

private theorem pair_divergence_data_machine_computes (G : Instance) (x : Point G) (p : SlackFlowPair G) :
    pairDivergenceDataMachine.computes (boxedSlackPairJobWord G x p) (pairDivergenceDataWord G p) := by
  have hPair := take_frame_payload_computes (slackContextWord (graphWord G) (pointWord x)) (slackLPPairIndex G p)
  have hDims := boxed_pair_dimensions_machine_computes G x p
  have hPadding := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hPair hDims)
    (pair_flow_padding_machine_computes G p)
  exact pair_output_machine_computes _ _ _ _ _ hPair (pair_output_machine_computes _ _ _ _ _ hDims
    (pair_output_machine_computes _ _ _ _ _ hPadding (boxed_pair_arc_fields_machine_computes G x p)))

private noncomputable def divergenceArcEntryMachine (sign : Bool) : PolyMachine :=
  let tail := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let head := composePolyMachines takeFramePayloadMachine arcOperandHeadMachine
  let ends := if sign then pairOutputMachine tail head else pairOutputMachine head tail
  composePolyMachines (pairOutputMachine ends keepFrameContextMachine) arcUpperCoefficientMachine

private theorem divergence_arc_entry_machine_computes (G : Instance) (p : SlackFlowPair G) (v : Fin G.n)
    (a : SlackNetworkArc G) (sign : Bool) :
    (divergenceArcEntryMachine sign).computes (slackContextWord (natWord v.val) (slackArcOperandFieldsWord G p.val.1 p.val.2 a))
      (ratWord (pairDivergenceArcCoefficient G p v sign a)) := by
  let tail := (slackNetworkTail G p.val.2 a).val
  let head := (slackNetworkHead G p.val.1 a).val
  let f := slackColumnAddress (.inr (p.val, a))
  let c := slackOperandOffset (slackCapacityReference G p.val.2 a)
  let fields := arcOperandFieldsWord tail head f c
  have hVertex := keep_frame_context_machine_computes (natWord v.val) fields
  have hFields := take_frame_payload_computes (natWord v.val) fields
  have hTail := compose_poly_machines_computes _ _ _ _ _ hFields
    (keep_frame_context_machine_computes (natWord tail)
      (slackContextWord (natWord head) (slackContextWord (natWord f) (natWord c))))
  have hHead := compose_poly_machines_computes _ _ _ _ _ hFields (arc_operand_head_machine_computes tail head f c)
  have hSign (t h : Fin G.n) : addressCoefficient v.val t.val - addressCoefficient v.val h.val =
      (if v = t then 1 else 0) - (if v = h then 1 else 0) := by
    simp only [addressCoefficient, Fin.val_inj]
  cases sign
  · have h := arc_upper_coefficient_machine_computes head tail v.val
    rw [hSign (slackNetworkTail G p.val.2 a) (slackNetworkHead G p.val.1 a)] at h
    exact compose_poly_machines_computes _ _ _ _ _
      (pair_output_machine_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hHead hTail) hVertex) h
  · have h := arc_upper_coefficient_machine_computes tail head v.val
    rw [hSign (slackNetworkHead G p.val.1 a) (slackNetworkTail G p.val.2 a), ← neg_sub] at h
    exact compose_poly_machines_computes _ _ _ _ _
      (pair_output_machine_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hTail hHead) hVertex) h

private noncomputable def divergenceArcCoefficientsMachine (sign : Bool) : PolyMachine :=
  composePolyMachines prefixFramedBatchMachine (batchMachine (divergenceArcEntryMachine sign))

private theorem divergence_arc_coefficients_machine_computes (G : Instance) (p : SlackFlowPair G) (v : Fin G.n) (sign : Bool) :
    (divergenceArcCoefficientsMachine sign).computes (slackContextWord (natWord v.val) (boxedPairArcFieldsWord G p))
      ((slackFlowArcOrder G).flatMap fun a => ratWord (pairDivergenceArcCoefficient G p v sign a)) := by
  let arcs := slackFlowArcOrder G
  let fields := slackArcOperandFieldsWord G p.val.1 p.val.2
  let input (a : SlackNetworkArc G) := slackContextWord (natWord v.val) (fields a)
  have hJobs : prefixFramedBatchMachine.computes (slackContextWord (natWord v.val) (boxedPairArcFieldsWord G p))
      (wordBatch (arcs.map input)) := by
    simpa only [boxedPairArcFieldsWord, input, List.map_map, Function.comp_def] using
      prefix_framed_batch_machine_computes (natWord v.val) (arcs.map fields)
  have hBatch := batch_machine_on_entries (divergenceArcEntryMachine sign) arcs input
    (fun a => ratWord (pairDivergenceArcCoefficient G p v sign a)) (fun a _ => divergence_arc_entry_machine_computes G p v a sign)
  exact compose_poly_machines_computes _ _ _ _ _ hJobs hBatch

private def pairPriceWord (source : Bool) : Word := ratWord (if source then -1 else 0) ++ ratWord 0

private theorem pair_divergence_price_word (G : Instance) (source : Bool) :
    (slackPotentialColumns G).flatMap (fun a => ratWord (pairDivergencePrice source a)) =
      (List.replicate G.n (pairPriceWord source)).flatten := by
  have hPair (v : Fin G.n) :
      ratWord (pairDivergencePrice source (v, false)) ++ ratWord (pairDivergencePrice source (v, true)) =
        pairPriceWord source := by
    cases source <;> rfl
  simp only [slackPotentialColumns, listBothOrientations, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, hPair]
  simp only [List.flatMap_def, List.map_const', List.length_finRange]

private noncomputable def divergenceRowMachine (sign source : Bool) : PolyMachine :=
  let rest := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let dims := composePolyMachines rest keepFrameContextMachine
  let vertices := composePolyMachines dims keepFrameContextMachine
  let settings := composePolyMachines rest takeFramePayloadMachine
  let padding := composePolyMachines settings keepFrameContextMachine
  let arcs := composePolyMachines settings takeFramePayloadMachine
  let before := composePolyMachines padding keepFrameContextMachine
  let after := composePolyMachines padding takeFramePayloadMachine
  let zero := mapWordMachine (fun _ => ratWord 0) []
  let price := composePolyMachines vertices (mapWordMachine (fun _ => pairPriceWord source) [])
  let block := composePolyMachines (pairOutputMachine keepFrameContextMachine arcs) (divergenceArcCoefficientsMachine sign)
  let coefficients := concatenateOutputsMachine (concatenateOutputsMachine
    (concatenateOutputsMachine price (composePolyMachines before zero)) block) (composePolyMachines after zero)
  composePolyMachines coefficients (addWordPrefixMachine (ratWord (if source then 2 else 0)))

private theorem divergence_row_machine_computes (G : Instance) (p : SlackFlowPair G) (v : Fin G.n) (sign source : Bool) :
    (divergenceRowMachine sign source).computes (slackContextWord (natWord v.val) (pairDivergenceDataWord G p))
      (pairDivergenceRowWord G p v sign source) := by
  let data := pairDivergenceDataWord G p
  let vertex := natWord v.val
  let dims := slackUnaryDimensionsWord G.n G.f G.m
  let before := unaryNatWord (slackPairFlowBefore p)
  let after := unaryNatWord (slackPairFlowAfter p)
  let padding := slackContextWord before after
  let arcs := boxedPairArcFieldsWord G p
  let settings := slackContextWord padding arcs
  have hData := take_frame_payload_computes vertex data
  have hRest := compose_poly_machines_computes _ _ _ _ _ hData
    (take_frame_payload_computes (slackLPPairIndex G p) (slackContextWord dims settings))
  have hDims := compose_poly_machines_computes _ _ _ _ _ hRest (keep_frame_context_machine_computes dims settings)
  have hVertices := compose_poly_machines_computes _ _ _ _ _ hDims
    (keep_frame_context_machine_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord G.f) (unaryNatWord G.m)))
  have hSettings := compose_poly_machines_computes _ _ _ _ _ hRest (take_frame_payload_computes dims settings)
  have hPadding := compose_poly_machines_computes _ _ _ _ _ hSettings (keep_frame_context_machine_computes padding arcs)
  have hArcs := compose_poly_machines_computes _ _ _ _ _ hSettings (take_frame_payload_computes padding arcs)
  have hBefore := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hPadding (keep_frame_context_machine_computes before after))
    (constant_rational_encoding_from_ticks (slackPairFlowBefore p) 0)
  have hAfter := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hPadding (take_frame_payload_computes before after))
    (constant_rational_encoding_from_ticks (slackPairFlowAfter p) 0)
  have hPrices := map_word_machine_computes (fun _ => pairPriceWord source) [] (unaryNatWord G.n)
  simp only [unaryNatWord, List.flatMap_replicate, List.append_nil] at hPrices
  have hPrice := compose_poly_machines_computes _ _ _ _ _ hVertices hPrices
  have hBlock := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (keep_frame_context_machine_computes vertex data) hArcs)
    (divergence_arc_coefficients_machine_computes G p v sign)
  have hCoeffs := concatenate_outputs_machine_computes (concatenate_outputs_machine_computes
    (concatenate_outputs_machine_computes hPrice hBefore) hBlock) hAfter
  rw [pairDivergenceRowWord, encodeListedLPRow, pairDivergenceCoefficients, List.flatMap_append, List.flatMap_append,
    List.flatMap_append, List.flatMap_map, pair_divergence_price_word, List.flatMap_map]
  exact compose_poly_machines_computes _ _ _ _ _ hCoeffs (add_word_prefix_machine_computes _ _)

private noncomputable def pairDivergenceDimsMachine : PolyMachine :=
  composePolyMachines takeFramePayloadMachine keepFrameContextMachine

private theorem pair_divergence_dims_machine_computes (G : Instance) (p : SlackFlowPair G) :
    pairDivergenceDimsMachine.computes (pairDivergenceDataWord G p) (slackUnaryDimensionsWord G.n G.f G.m) := by
  let dims := slackUnaryDimensionsWord G.n G.f G.m
  let settings := slackContextWord
    (slackContextWord (unaryNatWord (slackPairFlowBefore p)) (unaryNatWord (slackPairFlowAfter p)))
    (boxedPairArcFieldsWord G p)
  exact compose_poly_machines_computes _ _ _ _ _
    (take_frame_payload_computes (slackLPPairIndex G p) (slackContextWord dims settings))
    (keep_frame_context_machine_computes dims settings)

private noncomputable def zeroConservationRowMachine : PolyMachine :=
  let dims := composePolyMachines takeFramePayloadMachine pairDivergenceDimsMachine
  let count := composePolyMachines dims slackLPColumnCountMachine
  let coefficients := composePolyMachines count (mapWordMachine (fun _ => ratWord 0) [])
  composePolyMachines coefficients (addWordPrefixMachine (ratWord 0))

private theorem zero_conservation_row_machine_computes (G : Instance) (p : SlackFlowPair G) (v : Fin G.n) :
    zeroConservationRowMachine.computes (slackContextWord (natWord v.val) (pairDivergenceDataWord G p))
      (zeroConservationRowWord G) := by
  have hDims := compose_poly_machines_computes _ _ _ _ _
    (take_frame_payload_computes (natWord v.val) (pairDivergenceDataWord G p)) (pair_divergence_dims_machine_computes G p)
  have hCount := compose_poly_machines_computes _ _ _ _ _ hDims (slack_lp_column_count_machine_computes G)
  have hCoeffs := compose_poly_machines_computes _ _ _ _ _ hCount (constant_rational_encoding_from_ticks _ 0)
  exact compose_poly_machines_computes _ _ _ _ _ hCoeffs (add_word_prefix_machine_computes (ratWord 0) _)

private noncomputable def pairInteriorVertexMachine : PolyMachine :=
  let pair := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let inside := composePolyMachines pair takeEncodedNatMachine
  let outside := composePolyMachines pair encodedEdgeHeadMachine
  let check := fun endpoint => composePolyMachines (pairOutputMachine keepFrameContextMachine endpoint) natEqualityMachine
  composePolyMachines (concatenateOutputsMachine (check inside) (check outside))
    (composePolyMachines (mapWordMachine (fun b => [!b]) []) allWordMachine)

private theorem pair_interior_vertex_machine_computes (G : Instance) (p : SlackFlowPair G) (v : Fin G.n) :
    pairInteriorVertexMachine.computes (slackContextWord (natWord v.val) (pairDivergenceDataWord G p))
      [decide (¬ (v = p.val.1 ∨ v = p.val.2))] := by
  let data := pairDivergenceDataWord G p
  let vertex := natWord v.val
  let coords := slackLPPairIndex G p
  let z := p.val.1.val
  let s := p.val.2.val
  have hVertex := keep_frame_context_machine_computes vertex data
  have hPair := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes vertex data)
    (keep_frame_context_machine_computes coords
      (slackContextWord (slackUnaryDimensionsWord G.n G.f G.m)
        (slackContextWord (slackContextWord (unaryNatWord (slackPairFlowBefore p)) (unaryNatWord (slackPairFlowAfter p)))
          (boxedPairArcFieldsWord G p))))
  have hInside := compose_poly_machines_computes _ _ _ _ _ hPair (take_encoded_nat_machine_computes z (natWord s))
  have hHead := encoded_edge_head_machine_computes z s []
  rw [List.append_nil] at hHead
  have hOutside := compose_poly_machines_computes _ _ _ _ _ hPair hHead
  have hEqZ := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hVertex hInside)
    (nat_equality_machine_computes v.val z)
  have hEqS := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hVertex hOutside)
    (nat_equality_machine_computes v.val s)
  simp only [z, s, Fin.val_inj] at hEqZ hEqS
  let eqZ := decide (v = p.val.1)
  let eqS := decide (v = p.val.2)
  have hNot := map_word_machine_computes (fun b => [!b]) [] [eqZ, eqS]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.singleton_append] at hNot
  have hDecision := all_word_machine_computes [!eqZ, !eqS]
  have h : [!eqZ, !eqS].all id = decide (¬ (v = p.val.1 ∨ v = p.val.2)) := by
    by_cases hz : v = p.val.1 <;> by_cases hs : v = p.val.2 <;> simp [eqZ, eqS, hz, hs]
  rw [h] at hDecision
  exact compose_poly_machines_computes _ _ _ _ _ (concatenate_outputs_machine_computes hEqZ hEqS)
    (compose_poly_machines_computes _ _ _ _ _ hNot hDecision)

private noncomputable def vertexConservationRowsMachine : PolyMachine :=
  let conservation := concatenateOutputsMachine (divergenceRowMachine false false) (divergenceRowMachine true false)
  let terminal := concatenateOutputsMachine zeroConservationRowMachine zeroConservationRowMachine
  composePolyMachines (pairOutputMachine pairInteriorVertexMachine (pairOutputMachine conservation terminal))
    selectFramedWordMachine

private theorem vertex_conservation_rows_machine_computes (G : Instance) (x : Point G) (p : SlackFlowPair G)
    (v : Fin G.n) :
    vertexConservationRowsMachine.computes (slackContextWord (natWord v.val) (pairDivergenceDataWord G p))
      (boxedSlackRowWord G x (slackConservationRow G p v false) ++
        boxedSlackRowWord G x (slackConservationRow G p v true)) := by
  have hInterior := pair_interior_vertex_machine_computes G p v
  have hZero := zero_conservation_row_machine_computes G p v
  have hConservation := concatenate_outputs_machine_computes (divergence_row_machine_computes G p v false false)
    (divergence_row_machine_computes G p v true false)
  let interior := pairDivergenceRowWord G p v false false ++ pairDivergenceRowWord G p v true false
  let terminal := zeroConservationRowWord G ++ zeroConservationRowWord G
  let active := decide (¬ (v = p.val.1 ∨ v = p.val.2))
  have hSelect := select_framed_word_machine_computes active interior terminal
  have hOutput : (if active then interior else terminal) =
      boxedSlackRowWord G x (slackConservationRow G p v false) ++
        boxedSlackRowWord G x (slackConservationRow G p v true) := by
    rw [boxed_conservation_row_word, boxed_conservation_row_word]
    by_cases h : v = p.val.1 ∨ v = p.val.2 <;> simp [active, interior, terminal, h]
  rw [hOutput] at hSelect
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hInterior
      (pair_output_machine_computes _ _ _ _ _ hConservation (concatenate_outputs_machine_computes hZero hZero))) hSelect

private def slackPairConservationRows (G : Instance) (p : SlackFlowPair G) : List (BoxedSlackRow G) :=
  (slackPotentialColumns G).map (fun v => slackConservationRow G p v.1 v.2)

private noncomputable def pairConservationRowsMachine : PolyMachine :=
  let copy := mapWordMachine (fun b => [b]) []
  let vertices := composePolyMachines pairDivergenceDimsMachine keepFrameContextMachine
  let ranks := composePolyMachines vertices (composePolyMachines insideIndexMachine encodeBinaryRanksMachine)
  let jobs := composePolyMachines (pairOutputMachine copy ranks) prefixFramedBatchMachine
  composePolyMachines jobs (batchMachine (composePolyMachines swapFrameMachine vertexConservationRowsMachine))

private theorem pair_conservation_rows_machine_computes (G : Instance) (x : Point G) (p : SlackFlowPair G) :
    pairConservationRowsMachine.computes (pairDivergenceDataWord G p)
      ((slackPairConservationRows G p).flatMap (boxedSlackRowWord G x)) := by
  let data := pairDivergenceDataWord G p
  let vertices := List.finRange G.n
  let input (v : Fin G.n) := slackContextWord data (natWord v.val)
  let output (v : Fin G.n) :=
    boxedSlackRowWord G x (slackConservationRow G p v false) ++ boxedSlackRowWord G x (slackConservationRow G p v true)
  have hVertices := compose_poly_machines_computes _ _ _ _ _ (pair_divergence_dims_machine_computes G p)
    (keep_frame_context_machine_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord G.f) (unaryNatWord G.m)))
  have hCopy : (mapWordMachine (fun b => [b]) []).computes data data := by
    simpa only [List.flatMap_singleton', List.append_nil] using map_word_machine_computes (fun b => [b]) [] data
  have hRanks := encode_binary_ranks_machine_computes (vertices.map Fin.val)
  simp only [List.map_map, Function.comp_def] at hRanks
  have hIndices := compose_poly_machines_computes _ _ _ _ _ hVertices
    (compose_poly_machines_computes _ _ _ _ _ (unary_index_batch_machine_computes G.n) hRanks)
  have hPrefix : prefixFramedBatchMachine.computes (slackContextWord data (wordBatch (vertices.map fun v => natWord v.val)))
      (wordBatch (vertices.map input)) := by
    simpa only [input, List.map_map, Function.comp_def] using
      prefix_framed_batch_machine_computes data (vertices.map fun v => natWord v.val)
  have hJobs := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hCopy hIndices) hPrefix
  have hBatch := batch_machine_on_entries (composePolyMachines swapFrameMachine vertexConservationRowsMachine)
    vertices input output (fun v _ => compose_poly_machines_computes _ _ _ _ _
      (swap_frame_machine_computes data (natWord v.val)) (vertex_conservation_rows_machine_computes G x p v))
  have hOrder : vertices.flatMap output = (slackPairConservationRows G p).flatMap (boxedSlackRowWord G x) := by
    simp only [vertices, output, slackPairConservationRows, slackPotentialColumns, listBothOrientations,
      List.flatMap_map, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [hOrder] at hBatch
  exact compose_poly_machines_computes _ _ _ _ _ hJobs hBatch

private noncomputable def pairSourceValueRowMachine : PolyMachine :=
  let source := composePolyMachines keepFrameContextMachine encodedEdgeHeadMachine
  composePolyMachines (composePolyMachines (framePolyMachine source false) swapFrameMachine)
    (divergenceRowMachine false true)

private theorem pair_source_value_row_machine_computes (G : Instance) (x : Point G) (p : SlackFlowPair G) :
    pairSourceValueRowMachine.computes (pairDivergenceDataWord G p) (boxedSlackRowWord G x (slackSourceValueRow G p)) := by
  let coords := slackLPPairIndex G p
  let settings := slackContextWord
    (slackContextWord (unaryNatWord (slackPairFlowBefore p)) (unaryNatWord (slackPairFlowAfter p)))
    (boxedPairArcFieldsWord G p)
  have hHead := encoded_edge_head_machine_computes p.val.1.val p.val.2.val []
  rw [List.append_nil] at hHead
  have hSource := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes coords (slackContextWord (slackUnaryDimensionsWord G.n G.f G.m) settings))
    hHead
  have hInput := compose_poly_machines_computes _ _ _ _ _ (frame_machine_retains_input _ _ _ hSource)
    (swap_frame_machine_computes (pairDivergenceDataWord G p) (natWord p.val.2.val))
  rw [boxed_source_value_row_word]
  exact compose_poly_machines_computes _ _ _ _ _ hInput
    (divergence_row_machine_computes G p p.val.2 false true)

private noncomputable def boxedPairRowBlockMachine : PolyMachine :=
  let divergence := concatenateOutputsMachine pairConservationRowsMachine pairSourceValueRowMachine
  concatenateOutputsMachine boxedPairCapacityRowsMachine (composePolyMachines pairDivergenceDataMachine divergence)

private theorem boxed_pair_row_block_machine_computes (G : Instance) (x : Point G) (p : SlackFlowPair G) :
    boxedPairRowBlockMachine.computes (boxedSlackPairJobWord G x p) ((slackPairRowBlock G p).flatMap (boxedSlackRowWord G x)) := by
  have hDivergence := compose_poly_machines_computes _ _ _ _ _ (pair_divergence_data_machine_computes G x p)
    (concatenate_outputs_machine_computes (pair_conservation_rows_machine_computes G x p)
      (pair_source_value_row_machine_computes G x p))
  have h := concatenate_outputs_machine_computes (boxed_pair_capacity_rows_machine_computes G x p) hDivergence
  change boxedPairRowBlockMachine.computes _ (((slackPairCapacityRows G p ++ slackPairConservationRows G p) ++
    [slackSourceValueRow G p]).flatMap (boxedSlackRowWord G x))
  simpa only [boxedPairRowBlockMachine, List.flatMap_append, List.flatMap_singleton, List.append_assoc] using h

private noncomputable def boxedSlackLPEncoder : PolyMachine :=
  boxedSlackLPPreparer (boxedSlackPairRowsMachine boxedPairRowBlockMachine)

/-- From the graph, guide, and shore, emit the complete matrix LP with its dimensions,
objective, right-hand sides, and coefficients, in the prescribed order. -/
private theorem boxed_slack_lp_encoder_computes (G : Instance) (x : Point G) (Z : Shore G) :
    boxedSlackLPEncoder.computes (graphWord G ++ pointWord x ++ shoreWord Z) (boxedSlackLPWord G x Z) :=
  boxed_slack_lp_preparer_from_pair_blocks boxedPairRowBlockMachine G x Z (boxed_pair_row_block_machine_computes G x)

end BoundedWeights.ExactLP
