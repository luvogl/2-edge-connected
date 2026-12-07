module

public import Solution.Optimization.ExactLP.Separation.PairCutContractionEncoding
public import Solution.Optimization.ExactLP.Separation.PairCutRanks
import all Solution.Optimization.ExactLP.Machines.BinaryIndices
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Separation.PairCutContractionEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutDimensionEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutLPMatrix
import all Solution.Optimization.ExactLP.Separation.PairCutLPOrder
import all Solution.Optimization.ExactLP.Separation.PairCutLPSolver
import all Solution.Optimization.ExactLP.Separation.PairCutRanks
import all Solution.Optimization.ExactLP.Separation.PairCutSparseEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutSparseRows
import all Solution.Optimization.ExactLP.Separation.PairCutTerminalEncoding
import all Solution.Optimization.ExactLP.Slack.FlowLP
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Slack.InputParsing
import all Solution.Optimization.ExactLP.Slack.LPCertificate
import all Solution.Optimization.ExactLP.Slack.ResidualQueries

/-! # Encoding path-gap rows from the paid edges of the graph -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def pairCutPathGraphFieldsWord (G : Instance) : Word :=
  slackContextWord (graphWord G) (slackUnaryDimensionsWord G.n G.f G.m)

private def pairCutPathEntryWord (G : Instance) (e : Fin G.m) : Word :=
  slackContextWord (unaryNatWord e.val) (pairCutPathGraphFieldsWord G)

private noncomputable def pathEntryGraphMachine : PolyMachine :=
  composePolyMachines takeFramePayloadMachine keepFrameContextMachine

private noncomputable def pathEntryDimensionsMachine : PolyMachine :=
  composePolyMachines takeFramePayloadMachine takeFramePayloadMachine

private theorem path_entry_fields_machine_computes (G : Instance) (e : Fin G.m) :
    pathEntryGraphMachine.computes (pairCutPathEntryWord G e) (graphWord G) ∧
    pathEntryDimensionsMachine.computes (pairCutPathEntryWord G e) (slackUnaryDimensionsWord G.n G.f G.m) := by
  let dims := slackUnaryDimensionsWord G.n G.f G.m
  have h := take_frame_payload_computes (unaryNatWord e.val) (slackContextWord (graphWord G) dims)
  exact ⟨compose_poly_machines_computes _ _ _ _ _ h (keep_frame_context_machine_computes (graphWord G) dims),
    compose_poly_machines_computes _ _ _ _ _ h (take_frame_payload_computes (graphWord G) dims)⟩

private noncomputable def pathEntryEdgeMachine : PolyMachine :=
  let free := composePolyMachines (composePolyMachines pathEntryDimensionsMachine takeFramePayloadMachine)
    keepFrameContextMachine
  let addr := composePolyMachines (unarySumMachine free keepFrameContextMachine) countFlagsMachine
  composePolyMachines (concatenateOutputsMachine addr pathEntryGraphMachine) graphEdgeLookupMachine

private theorem path_entry_edge_machine_computes (G : Instance) (e : Fin G.m) :
    pathEntryEdgeMachine.computes (pairCutPathEntryWord G e)
      (encodeEdgeWord ((G.link e).1.val, (G.link e).2.val)) := by
  let fields := pairCutPathGraphFieldsWord G
  obtain ⟨hGraph, hDims⟩ := path_entry_fields_machine_computes G e
  have hCounts := compose_poly_machines_computes _ _ _ _ _ hDims
    (take_frame_payload_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord G.f) (unaryNatWord G.m)))
  have hFree := compose_poly_machines_computes _ _ _ _ _ hCounts
    (keep_frame_context_machine_computes (unaryNatWord G.f) (unaryNatWord G.m))
  have hOrdinal := unary_sum_machine_computes hFree (keep_frame_context_machine_computes (unaryNatWord e.val) fields)
  have hBinary := compose_poly_machines_computes _ _ _ _ _ hOrdinal (count_unary_nat_word_machine_computes (G.f + e.val))
  exact compose_poly_machines_computes _ _ _ _ _ (concatenate_outputs_machine_computes hBinary hGraph)
    (graph_edge_lookup_machine_computes G (.inr e))

private noncomputable def pathEntryVertexAddressesMachine (second negative : Bool) : PolyMachine :=
  let original := composePolyMachines pathEntryEdgeMachine (if second then encodedEdgeHeadMachine else takeEncodedNatMachine)
  let vertices := composePolyMachines pathEntryDimensionsMachine keepFrameContextMachine
  let subdiv := composePolyMachines (unarySumMachine vertices keepFrameContextMachine) countFlagsMachine
  let tail := if second then subdiv else original
  let head := if second then original else subdiv
  if negative then pairOutputMachine head tail else pairOutputMachine tail head

private theorem path_entry_vertex_addresses_machine_computes (G : Instance) (e : Fin G.m) (second negative : Bool) :
    let a := pairCutSparseAddresses G (pathGapSparseTerms G (e, second) negative)
    (pathEntryVertexAddressesMachine second negative).computes (pairCutPathEntryWord G e)
      (pairedAddressWord a.vertexNegative a.vertexPositive) := by
  let a := pairCutSparseAddresses G (pathGapSparseTerms G (e, second) negative)
  let fields := pairCutPathGraphFieldsWord G
  let l := (G.link e).1.val
  let r := (G.link e).2.val
  have hEdge := path_entry_edge_machine_computes G e
  have hTail := take_encoded_nat_machine_computes l (natWord r)
  have hHead := encoded_edge_head_machine_computes l r []
  simp only [List.append_nil] at hHead
  have hOriginal (b : Bool) :
      (composePolyMachines pathEntryEdgeMachine (if b then encodedEdgeHeadMachine else takeEncodedNatMachine)).computes
        (pairCutPathEntryWord G e) (natWord (if b then r else l)) := by
    cases b
    · exact compose_poly_machines_computes _ _ _ _ _ hEdge hTail
    · exact compose_poly_machines_computes _ _ _ _ _ hEdge hHead
  have hN := compose_poly_machines_computes _ _ _ _ _ (path_entry_fields_machine_computes G e).2
    (keep_frame_context_machine_computes (unaryNatWord G.n)
      (slackContextWord (unaryNatWord G.f) (unaryNatWord G.m)))
  have hSubdivision := compose_poly_machines_computes _ _ _ _ _
    (unary_sum_machine_computes hN (keep_frame_context_machine_computes (unaryNatWord e.val) fields))
    (count_unary_nat_word_machine_computes (G.n + e.val))
  have hAddresses : pairedAddressWord a.vertexNegative a.vertexPositive =
      (if negative then
        (if second then pairedAddressWord r (G.n + e.val) else pairedAddressWord (G.n + e.val) l)
        else (if second then pairedAddressWord (G.n + e.val) r else pairedAddressWord l (G.n + e.val))) := by
    cases second <;> cases negative <;> simp only [a, pairCutSparseAddresses, pathGapSparseTerms,
      scopedAddress, pair_cut_vertex_idxOf, pairCutVertexRank, l, r, ite_true, ite_false, Bool.false_eq_true]
  change PolyMachine.computes _ _ (pairedAddressWord a.vertexNegative a.vertexPositive)
  rw [hAddresses]
  cases second <;> cases negative
  · exact pair_output_machine_computes _ _ _ _ _ (hOriginal false) hSubdivision
  · exact pair_output_machine_computes _ _ _ _ _ hSubdivision (hOriginal false)
  · exact pair_output_machine_computes _ _ _ _ _ hSubdivision (hOriginal true)
  · exact pair_output_machine_computes _ _ _ _ _ (hOriginal true) hSubdivision

private noncomputable def pathEntryPathAddressesMachine (second : Bool) : PolyMachine :=
  let pathCount := composePolyMachines pathEntryDimensionsMachine pairCutPathCountMachine
  let absent := composePolyMachines pathCount countFlagsMachine
  let rawRank := unarySumMachine keepFrameContextMachine keepFrameContextMachine
  let tick := mapWordMachine (fun _ => []) (unaryNatWord (if second then 1 else 0))
  let rank := composePolyMachines (unarySumMachine rawRank tick) countFlagsMachine
  pairOutputMachine absent rank

private theorem path_entry_path_addresses_machine_computes (G : Instance) (e : Fin G.m) (second negative : Bool) :
    let a := pairCutSparseAddresses G (pathGapSparseTerms G (e, second) negative)
    (pathEntryPathAddressesMachine second).computes (pairCutPathEntryWord G e)
      (pairedAddressWord a.pathNegative a.pathPositive) := by
  let a := pairCutSparseAddresses G (pathGapSparseTerms G (e, second) negative)
  let fields := pairCutPathGraphFieldsWord G
  let input := pairCutPathEntryWord G e
  let k := if second then 1 else 0
  have hCount := compose_poly_machines_computes _ _ _ _ _ (path_entry_fields_machine_computes G e).2
    (pair_cut_path_count_machine_computes G)
  have hAbsent := compose_poly_machines_computes _ _ _ _ _ hCount
    (count_unary_nat_word_machine_computes (pairCutPaths G).length)
  have hi := keep_frame_context_machine_computes (unaryNatWord e.val) fields
  have hCountRank := unary_sum_machine_computes (unary_sum_machine_computes hi hi)
    (constant_word_machine_computes input (unaryNatWord k))
  have hRank := compose_poly_machines_computes _ _ _ _ _ hCountRank
    (count_unary_nat_word_machine_computes (e.val + e.val + k))
  have hAddr : a.pathPositive = e.val + e.val + k := by
    simp only [a, pairCutSparseAddresses, pathGapSparseTerms, scopedAddress, pair_cut_path_idxOf,
      pairCutPathRank, two_mul, k]
  change PolyMachine.computes _ _ (pairedAddressWord (pairCutPaths G).length a.pathPositive)
  rw [hAddr]
  exact pair_output_machine_computes _ _ _ _ _ hAbsent hRank

private noncomputable def pathGapRowFromGraphMachine (second negative : Bool) : PolyMachine :=
  let dims := composePolyMachines pathEntryDimensionsMachine pairCutSparseDimensionsMachine
  let fields := assembleSparseRowFieldsMachine dims (mapWordMachine (fun _ => []) (ratWord 0))
    (pathEntryVertexAddressesMachine second negative) (pathEntryPathAddressesMachine second)
  composePolyMachines fields pairCutSparseRowMachine

private theorem path_gap_row_from_graph_machine_computes (G : Instance) (x : Point G) (s t : G.GadgetVertex)
    (e : Fin G.m) (second negative : Bool) :
    (pathGapRowFromGraphMachine second negative).computes (pairCutPathEntryWord G e)
      (encodeListedLPRow (pairCutListedRow G x s t (.pathGap (e, second) negative))) := by
  let a := pairCutSparseAddresses G (pathGapSparseTerms G (e, second) negative)
  have hDims := compose_poly_machines_computes _ _ _ _ _ (path_entry_fields_machine_computes G e).2
    (pair_cut_sparse_dimensions_machine_computes G)
  have hFields := assemble_sparse_row_fields_machine_computes G a hDims
    (constant_word_machine_computes (pairCutPathEntryWord G e) (ratWord 0))
    (path_entry_vertex_addresses_machine_computes G e second negative)
    (path_entry_path_addresses_machine_computes G e second negative)
  exact compose_poly_machines_computes _ _ _ _ _ hFields
    (pair_cut_path_gap_row_machine_computes G x s t (e, second) negative)

private noncomputable def pathGapRowsForLinkMachine : PolyMachine :=
  concatenateOutputsMachine (pathGapRowFromGraphMachine false false)
    (concatenateOutputsMachine (pathGapRowFromGraphMachine false true)
      (concatenateOutputsMachine (pathGapRowFromGraphMachine true false) (pathGapRowFromGraphMachine true true)))

private def pathGapRowsForLinkWord (G : Instance) (x : Point G) (s t : G.GadgetVertex) (e : Fin G.m) : Word :=
  [(false, false), (false, true), (true, false), (true, true)].flatMap fun (b, sign) =>
    encodeListedLPRow (pairCutListedRow G x s t (.pathGap (e, b) sign))

private theorem path_gap_rows_for_link_machine_computes (G : Instance) (x : Point G) (s t : G.GadgetVertex)
    (e : Fin G.m) :
    pathGapRowsForLinkMachine.computes (pairCutPathEntryWord G e) (pathGapRowsForLinkWord G x s t e) := by
  have h := path_gap_row_from_graph_machine_computes G x s t e
  have hBlock := concatenate_outputs_machine_computes (h false false)
    (concatenate_outputs_machine_computes (h false true)
      (concatenate_outputs_machine_computes (h true false) (h true true)))
  simpa only [pathGapRowsForLinkMachine, pathGapRowsForLinkWord, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] using hBlock

private noncomputable def pairCutGraphPathGapRowsMachine : PolyMachine :=
  let prepare := pairOutputMachine (mapWordMachine (fun b => [b]) []) graphUnaryDimensionsMachine
  let count := composePolyMachines takeFramePayloadMachine pairCutPaidCountMachine
  composePolyMachines (composePolyMachines prepare (pairOutputMachine count (mapWordMachine (fun b => [b]) [])))
    (unaryIndexedBatchMachine pathGapRowsForLinkMachine)

/-- Read labelled link endpoints and emit both signed gap rows for each
subdivision edge, in the listed LP order. -/
private theorem pair_cut_graph_path_gap_rows_machine_computes (G : Instance) (x : Point G) (s t : G.GadgetVertex) :
    pairCutGraphPathGapRowsMachine.computes (graphWord G)
      (((listBothOrientations (pairCutPaths G)).map (fun (e, b) => PairCutRow.pathGap e b)).flatMap
        (fun r => encodeListedLPRow (pairCutListedRow G x s t r))) := by
  let fields := pairCutPathGraphFieldsWord G
  have hCopy (w : Word) : (mapWordMachine (fun b => [b]) []).computes w w := by
    simpa using map_word_machine_computes (fun b => [b]) [] w
  have hPrep := pair_output_machine_computes _ _ _ _ _ (hCopy (graphWord G))
    (graph_unary_dimensions_machine_computes G)
  have hCount := compose_poly_machines_computes _ _ _ _ _
    (take_frame_payload_computes (graphWord G) (slackUnaryDimensionsWord G.n G.f G.m))
    (pair_cut_paid_count_machine_computes G)
  have hBatch := unary_indexed_batch_machine_computes pathGapRowsForLinkMachine G.m fields
    (pathGapRowsForLinkWord G x s t) (path_gap_rows_for_link_machine_computes G x s t)
  have h := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hPrep (pair_output_machine_computes _ _ _ _ _ hCount (hCopy fields)))
    hBatch
  simp only [pairCutPaths, listBothOrientations, List.flatMap_map, List.flatMap_assoc, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  change PolyMachine.computes _ _ ((List.finRange G.m).flatMap (pathGapRowsForLinkWord G x s t))
  exact h

end BoundedWeights.ExactLP
