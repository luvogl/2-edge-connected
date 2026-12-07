module

public import Solution.Optimization.ExactLP.Slack.InputParsing
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Slack.InputParsing

/-! # Indexing and reading flow operands for least-slack recovery -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def unaryNatWord (n : ℕ) : Word := List.replicate n true

private theorem unary_nat_word_append (a b : ℕ) : unaryNatWord a ++ unaryNatWord b = unaryNatWord (a + b) :=
  (List.replicate_add a b true).symm

private noncomputable def unaryLengthMachine : PolyMachine :=
  mapWordMachine (fun _ => [true]) []

private theorem unary_length_machine_computes (w : Word) :
    unaryLengthMachine.computes w (unaryNatWord w.length) := by
  have h : w.flatMap (fun _ => [true]) = unaryNatWord w.length := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      simp only [List.flatMap_cons, List.singleton_append, ih, unaryNatWord, List.length_cons, List.replicate_succ]
  simpa only [unaryLengthMachine, List.append_nil, h] using map_word_machine_computes (fun _ => [true]) [] w

private noncomputable def boundedNatToUnaryMachine : PolyMachine :=
  composePolyMachines binaryCountEntriesMachine unaryLengthMachine

private theorem bounded_nat_to_unary_machine_computes (n : ℕ) (budget : Word) (h : n ≤ budget.length) :
    boundedNatToUnaryMachine.computes (natWord n ++ budget) (unaryNatWord n) := by
  have hCount := binary_count_entries_machine_computes n budget h
  rw [word_batch_empty_entries] at hCount
  have hLength := unary_length_machine_computes (List.replicate n false)
  rw [List.length_replicate] at hLength
  exact compose_poly_machines_computes _ _ _ _ _ hCount hLength

private theorem count_unary_nat_word_machine_computes (n : ℕ) :
    countFlagsMachine.computes (unaryNatWord n) (natWord n) := by
  simpa only [unaryNatWord, List.countP_replicate, id_eq, ite_true] using
    count_flags_machine_computes (unaryNatWord n)

private noncomputable def unarySumMachine (left right : PolyMachine) : PolyMachine :=
  composePolyMachines (pairOutputMachine left right) stripPrefixMachine

private theorem unary_sum_machine_computes {left right : PolyMachine} {input : Word} {a b : ℕ}
    (hleft : left.computes input (unaryNatWord a)) (hright : right.computes input (unaryNatWord b)) :
    (unarySumMachine left right).computes input (unaryNatWord (a + b)) := by
  rw [← unary_nat_word_append]
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hleft hright)
    (strip_prefix_machine_computes _ _)

private noncomputable def repeatUnaryMachine : PolyMachine :=
  let entries := composePolyMachines takeFramePayloadMachine (mapWordMachine (fun _ => [false]) [])
  let copies := composePolyMachines (pairOutputMachine keepFrameContextMachine entries) sharedBatchMachine
  composePolyMachines copies (batchMachine (mapWordMachine (fun bit => [bit]) []))

private theorem repeat_unary_machine_computes (a b : ℕ) :
    repeatUnaryMachine.computes (slackContextWord (unaryNatWord a) (unaryNatWord b)) (unaryNatWord (a * b)) := by
  let ticks := unaryNatWord a
  let emptyEntries := List.replicate b ([] : Word)
  have hEmpty : (unaryNatWord b).flatMap (fun _ => [false]) ++ [] = wordBatch emptyEntries := by
    rw [List.append_nil, show emptyEntries = List.replicate b ([] : Word) from rfl, word_batch_empty_entries]
    induction b with
    | zero => rfl
    | succ b ih =>
      simp only [unaryNatWord, List.replicate_succ, List.flatMap_cons, List.singleton_append, unaryNatWord] at ih ⊢
      rw [ih]
  have hEntries := map_word_machine_computes (fun _ => [false]) [] (unaryNatWord b)
  rw [hEmpty] at hEntries
  have hCopies := shared_batch_machine_computes ticks emptyEntries
  have hWords : sharedBatchWord ticks emptyEntries = wordBatch ((List.replicate b ()).map fun _ => ticks) := by
    simp [sharedBatchWord, emptyEntries, List.map_replicate]
  rw [hWords] at hCopies
  have hFlatten := batch_machine_on_entries (mapWordMachine (fun bit => [bit]) []) (List.replicate b ())
    (fun _ => ticks) (fun _ => ticks) (fun _ _ => by
      have hId (w : Word) : w.flatMap (fun bit => [bit]) ++ [] = w := by
        induction w with
        | nil => rfl
        | cons bit w ih =>
          simpa only [List.flatMap_cons, List.singleton_append, List.cons_append, List.cons.injEq, List.nil_append, true_and] using ih
      simpa only [hId] using map_word_machine_computes (fun bit => [bit]) [] ticks)
  have hOut (count : ℕ) : (List.replicate count ()).flatMap (fun _ => ticks) = unaryNatWord (a * count) := by
    induction count with
    | zero => simp [unaryNatWord]
    | succ b ih =>
      rw [List.replicate_succ, List.flatMap_cons, ih, Nat.mul_succ, Nat.add_comm (a * b)]
      exact unary_nat_word_append a (a * b)
  rw [hOut b] at hFlatten
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _
      (pair_output_machine_computes _ _ _ _ _ (keep_frame_context_machine_computes ticks (unaryNatWord b))
        (compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes ticks (unaryNatWord b)) hEntries))
      hCopies) hFlatten

private noncomputable def unaryProductMachine (left right : PolyMachine) : PolyMachine :=
  composePolyMachines (pairOutputMachine left right) repeatUnaryMachine

private theorem unary_product_machine_computes {left right : PolyMachine} {input : Word} {a b : ℕ}
    (hleft : left.computes input (unaryNatWord a)) (hright : right.computes input (unaryNatWord b)) :
    (unaryProductMachine left right).computes input (unaryNatWord (a * b)) :=
  compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hleft hright)
    (repeat_unary_machine_computes a b)

private def slackUnaryDimensionsWord (n f m : ℕ) : Word :=
  slackContextWord (unaryNatWord n) (slackContextWord (unaryNatWord f) (unaryNatWord m))

private noncomputable def graphUnarySizeMachine (field : PolyMachine) : PolyMachine :=
  let code := composePolyMachines keepFrameContextMachine (composePolyMachines takeFramePayloadMachine field)
  let budget := takeFramePayloadMachine
  composePolyMachines (composePolyMachines (pairOutputMachine code budget) stripPrefixMachine) boundedNatToUnaryMachine

private theorem graph_unary_size_machine_computes (field : PolyMachine) (G : Instance) (k : ℕ)
    (hk : k ≤ G.f + G.m)
    (hfield : field.computes (slackContextWord (natWord G.f) (natWord G.m)) (natWord k)) :
    (graphUnarySizeMachine field).computes (slackGraphMetadataWord G) (unaryNatWord k) := by
  let counts := slackContextWord (natWord G.f) (natWord G.m)
  let size := List.replicate G.n false
  let edges := wordBatch ((graphEdgeEndpoints G).map encodeEdgeWord)
  have hBudget : G.f + G.m ≤ edges.length := by
    have h := word_batch_nonshort ((graphEdgeEndpoints G).map encodeEdgeWord)
    simpa only [List.length_map, graph_edge_endpoints_length, edges] using h
  have hCode := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (slackContextWord size counts) edges)
    (compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes size counts) hfield)
  have hInput := pair_output_machine_computes _ _ _ _ _ hCode
    (take_frame_payload_computes (slackContextWord size counts) edges)
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hInput (strip_prefix_machine_computes (natWord k) edges))
    (bounded_nat_to_unary_machine_computes k edges (hk.trans hBudget))

private noncomputable def slackUnaryDimensionsMachine : PolyMachine :=
  let width := composePolyMachines
    (composePolyMachines keepFrameContextMachine keepFrameContextMachine) unaryLengthMachine
  pairOutputMachine width (pairOutputMachine
    (graphUnarySizeMachine keepFrameContextMachine) (graphUnarySizeMachine takeFramePayloadMachine))

private theorem slack_unary_dimensions_machine_computes (G : Instance) :
    slackUnaryDimensionsMachine.computes (slackGraphMetadataWord G) (slackUnaryDimensionsWord G.n G.f G.m) := by
  let counts := slackContextWord (natWord G.f) (natWord G.m)
  let size := List.replicate G.n false
  let edges := wordBatch ((graphEdgeEndpoints G).map encodeEdgeWord)
  have h := unary_length_machine_computes size
  rw [show size.length = G.n by simp only [size, List.length_replicate]] at h
  have hWidth := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _
      (keep_frame_context_machine_computes (slackContextWord size counts) edges)
      (keep_frame_context_machine_computes size counts)) h
  have hFree := graph_unary_size_machine_computes _ G G.f (Nat.le_add_right _ _)
    (keep_frame_context_machine_computes (natWord G.f) (natWord G.m))
  have hPaid := graph_unary_size_machine_computes _ G G.m (Nat.le_add_left _ _)
    (take_frame_payload_computes (natWord G.f) (natWord G.m))
  exact pair_output_machine_computes _ _ _ _ _ hWidth
    (pair_output_machine_computes _ _ _ _ _ hFree hPaid)

private noncomputable def unaryFlowArcCountMachine : PolyMachine :=
  let width := keepFrameContextMachine
  let free := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let paid := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let edgesAndVertices := unarySumMachine (unarySumMachine free paid) width
  unarySumMachine edgesAndVertices edgesAndVertices

private theorem unary_flow_arc_count_machine_computes (n f m : ℕ) :
    unaryFlowArcCountMachine.computes (slackUnaryDimensionsWord n f m)
      (unaryNatWord (2 * (f + m) + 2 * n)) := by
  let width := unaryNatWord n
  let free := unaryNatWord f
  let paid := unaryNatWord m
  have hWidth := keep_frame_context_machine_computes width (slackContextWord free paid)
  have hCounts := take_frame_payload_computes width (slackContextWord free paid)
  have hFree := compose_poly_machines_computes _ _ _ _ _ hCounts (keep_frame_context_machine_computes free paid)
  have hPaid := compose_poly_machines_computes _ _ _ _ _ hCounts (take_frame_payload_computes free paid)
  have hTotal := unary_sum_machine_computes (unary_sum_machine_computes hFree hPaid) hWidth
  have h := unary_sum_machine_computes hTotal hTotal
  rwa [show f + m + n + (f + m + n) = 2 * (f + m) + 2 * n by omega] at h

/-- Two constants, the guide, and the potential columns precede the flow blocks. -/
private def slackPairFlowBase (n f m z s : ℕ) : ℕ :=
  m + 2 + 2 * n + (z * n + s) * (2 * (f + m) + 2 * n)

private theorem slack_flow_operand_offset_eq (G : Instance) (z s : Fin G.n) (arc : SlackNetworkArc G) :
    slackOperandOffset (SlackOperandReference.column (.inr ((z, s), arc))) =
      slackPairFlowBase G.n G.f G.m z.val s.val + slackFlowArcOffset arc := by
  simp only [slackOperandOffset, slackLPColumnOffset, slackPairFlowBase]
  omega

private noncomputable def slackPairFlowBaseMachine : PolyMachine :=
  let inside := boundedNatToUnaryMachine
  let outside := composePolyMachines takeFramePayloadMachine boundedNatToUnaryMachine
  let width := composePolyMachines dropEncodedEdgeMachine keepFrameContextMachine
  let counts := composePolyMachines dropEncodedEdgeMachine takeFramePayloadMachine
  let paid := composePolyMachines counts takeFramePayloadMachine
  let arcCount := composePolyMachines dropEncodedEdgeMachine unaryFlowArcCountMachine
  let pairIndex := unarySumMachine (unaryProductMachine inside width) outside
  let constants := mapWordMachine (fun _ => []) [true, true]
  let columnPrefix := unarySumMachine (unarySumMachine paid constants) (unarySumMachine width width)
  unarySumMachine columnPrefix (unaryProductMachine pairIndex arcCount)

/-- Use unary arithmetic only on graph dimensions and bounded vertex indices.
The result is the first guide/LP-table position of this ordered pair's flow block. -/
private theorem slack_pair_flow_base_machine_computes (n f m z s : ℕ) (hz : z < n) (hs : s < n) :
    slackPairFlowBaseMachine.computes (encodeEdgeWord (z, s) ++ slackUnaryDimensionsWord n f m)
      (unaryNatWord (slackPairFlowBase n f m z s)) := by
  let width := unaryNatWord n
  let counts := slackContextWord (unaryNatWord f) (unaryNatWord m)
  let dims := slackUnaryDimensionsWord n f m
  let rest := natWord s ++ dims
  let input := encodeEdgeWord (z, s) ++ dims
  have hInput : input = natWord z ++ rest := by
    simp only [input, rest, encodeEdgeWord, List.append_assoc]
  have hDimsLen : n ≤ dims.length := by
    simp only [dims, slackUnaryDimensionsWord, slack_context_word_length, unaryNatWord, List.length_replicate]
    omega
  have hInside := bounded_nat_to_unary_machine_computes z rest (by
    simp only [rest, List.length_append]
    omega)
  rw [← hInput] at hInside
  have hFirst : takeFramePayloadMachine.computes input rest := by
    rw [hInput, nat_word_append_context]
    exact take_frame_payload_computes _ _
  have hOutside := compose_poly_machines_computes _ _ _ _ _ hFirst
    (bounded_nat_to_unary_machine_computes s dims (hs.le.trans hDimsLen))
  have hDims := drop_encoded_edge_machine_computes (z, s) dims
  have hWidth := compose_poly_machines_computes _ _ _ _ _ hDims
    (keep_frame_context_machine_computes width counts)
  have hCounts := compose_poly_machines_computes _ _ _ _ _ hDims
    (take_frame_payload_computes width counts)
  have hPaid := compose_poly_machines_computes _ _ _ _ _ hCounts
    (take_frame_payload_computes (unaryNatWord f) (unaryNatWord m))
  have hArcCount := compose_poly_machines_computes _ _ _ _ _ hDims (unary_flow_arc_count_machine_computes n f m)
  have hPair := unary_sum_machine_computes (unary_product_machine_computes hInside hWidth) hOutside
  have hConstants : (mapWordMachine (fun _ => []) [true, true]).computes input (unaryNatWord 2) := by
    have hEmpty (w : Word) : w.flatMap (fun _ => ([] : Word)) = [] := by
      induction w with
      | nil => rfl
      | cons bit w ih => simpa only [List.flatMap_cons, List.nil_append] using ih
    simpa only [hEmpty, List.nil_append, unaryNatWord, List.replicate_succ, List.replicate_zero] using
      map_word_machine_computes (fun _ => []) [true, true] input
  have hPrefix := unary_sum_machine_computes (unary_sum_machine_computes hPaid hConstants)
    (unary_sum_machine_computes hWidth hWidth)
  rw [← two_mul n] at hPrefix
  have h := unary_sum_machine_computes hPrefix (unary_product_machine_computes hPair hArcCount)
  simpa only [slackPairFlowBaseMachine, slackPairFlowBase, Nat.add_assoc] using h

private def pairFlowBaseWord (n f m z s : ℕ) : Word :=
  slackContextWord (encodeEdgeWord (z, s)) (unaryNatWord (slackPairFlowBase n f m z s))

private noncomputable def pairFlowBaseEntryMachine : PolyMachine :=
  composePolyMachines (pairOutputMachine takeEncodedEdgeMachine slackPairFlowBaseMachine) batchEntryMachine

private theorem pair_flow_base_entry_machine_computes (n f m z s : ℕ) (hz : z < n) (hs : s < n) :
    pairFlowBaseEntryMachine.computes (encodeEdgeWord (z, s) ++ slackUnaryDimensionsWord n f m)
      (batchEntryWord (pairFlowBaseWord n f m z s)) :=
  compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _
    (take_encoded_edge_machine_computes (z, s) (slackUnaryDimensionsWord n f m))
    (slack_pair_flow_base_machine_computes n f m z s hz hs))
    (batch_entry_machine_computes _)

private def slackPairFlowBasesWord (G : Instance) (Z : Shore G) : Word :=
  wordBatch ((slackFlowShorePairs Z).map fun p => pairFlowBaseWord G.n G.f G.m p.1.val p.2.val)

private noncomputable def slackPairFlowBasesMachine : PolyMachine :=
  let dims := composePolyMachines keepFrameContextMachine slackUnaryDimensionsMachine
  let pairs := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let jobs := composePolyMachines (pairOutputMachine dims pairs) sharedBatchMachine
  composePolyMachines jobs (batchMachine pairFlowBaseEntryMachine)

private theorem slack_pair_flow_bases_machine_computes (G : Instance) (Z : Shore G) :
    slackPairFlowBasesMachine.computes
      (slackContextWord (slackGraphMetadataWord G) (slackContextWord (shoreWord Z) (shorePairIndicesWord Z)))
      (slackPairFlowBasesWord G Z) := by
  let pairs := slackFlowShorePairs Z
  let target := slackContextWord (shoreWord Z) (shorePairIndicesWord Z)
  let dims := slackUnaryDimensionsWord G.n G.f G.m
  let encode (p : Fin G.n × Fin G.n) := encodeEdgeWord (p.1.val, p.2.val)
  let output (p : Fin G.n × Fin G.n) := batchEntryWord (pairFlowBaseWord G.n G.f G.m p.1.val p.2.val)
  have hDims := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (slackGraphMetadataWord G) target)
    (slack_unary_dimensions_machine_computes G)
  have hIndices := compose_poly_machines_computes _ _ _ _ _
    (take_frame_payload_computes (slackGraphMetadataWord G) target)
    (take_frame_payload_computes (shoreWord Z) (shorePairIndicesWord Z))
  have hShare : sharedBatchMachine.computes (slackContextWord dims (shorePairIndicesWord Z))
      (wordBatch (pairs.map fun p => encode p ++ dims)) := by
    simpa only [shorePairIndicesWord, pairs, encode, encodeEdgeWord, sharedBatchWord, List.map_map,
      Function.comp_def] using shared_batch_machine_computes dims (pairs.map encode)
  have hBatch := batch_machine_on_entries pairFlowBaseEntryMachine pairs (fun p => encode p ++ dims) output
    (fun p _ => pair_flow_base_entry_machine_computes G.n G.f G.m p.1.val p.2.val p.1.isLt p.2.isLt)
  have hOut : pairs.flatMap output = slackPairFlowBasesWord G Z := by
    simp only [pairs, output, slackPairFlowBasesWord, wordBatch, List.flatMap_map]
  rw [hOut] at hBatch
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hDims hIndices) hShare)
    hBatch

private noncomputable def slackRecoveryFlowOffsetsMachine : PolyMachine :=
  let shore := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let offsets := pairOutputMachine keepFrameContextMachine (pairOutputMachine shore slackPairFlowBasesMachine)
  composePolyMachines prepareSlackRecoveryMetadataMachine (mapFrameContextMachine offsets)

/-- Compute the base lookup address of every requested flow block from the
recovery input, preserving the graph data, shore, guide, and serialized assignment. -/
private theorem slack_recovery_flow_offsets_machine_computes (G : Instance) (x : Point G) (Z : Shore G)
    (body : Word) :
    slackRecoveryFlowOffsetsMachine.computes (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) body)
      (slackContextWord
        (slackContextWord (slackGraphMetadataWord G) (slackContextWord (shoreWord Z) (slackPairFlowBasesWord G Z)))
        (slackContextWord (pointWord x) body)) := by
  let graph := slackGraphMetadataWord G
  let target := slackContextWord (shoreWord Z) (shorePairIndicesWord Z)
  have hGraph := keep_frame_context_machine_computes graph target
  have hShore := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes graph target)
    (keep_frame_context_machine_computes (shoreWord Z) (shorePairIndicesWord Z))
  have hOffsets := pair_output_machine_computes _ _ _ _ _ hGraph
    (pair_output_machine_computes _ _ _ _ _ hShore (slack_pair_flow_bases_machine_computes G Z))
  exact compose_poly_machines_computes _ _ _ _ _ (prepare_slack_recovery_metadata_machine_computes G x Z body)
    (map_frame_context_computes _ _ (slackContextWord (pointWord x) body) _ hOffsets)

private noncomputable def flowOperandAddressMachine : PolyMachine :=
  composePolyMachines stripPrefixMachine countFlagsMachine

private theorem flow_operand_address_machine_computes (G : Instance) (z s : Fin G.n) (arc : SlackNetworkArc G) :
    flowOperandAddressMachine.computes
      (slackContextWord (unaryNatWord (slackPairFlowBase G.n G.f G.m z.val s.val))
        (unaryNatWord (slackFlowArcOffset arc)))
      (natWord (slackOperandOffset (SlackOperandReference.column (.inr ((z, s), arc))))) := by
  rw [slack_flow_operand_offset_eq]
  have h := count_unary_nat_word_machine_computes (slackPairFlowBase G.n G.f G.m z.val s.val + slackFlowArcOffset arc)
  rw [← unary_nat_word_append] at h
  exact compose_poly_machines_computes _ _ _ _ _ (strip_prefix_machine_computes _ _) h

private theorem slack_flow_arc_offset_eq_index (G : Instance) (arc : SlackNetworkArc G) :
    slackFlowArcOffset arc = (slackFlowArcOrder G).idxOf arc := by
  let arcs := slackFlowArcOrder G
  obtain ⟨h, getArc⟩ := List.getElem?_eq_some_iff.mp (slack_flow_arc_get_some G arc)
  have nodup : arcs.Nodup := by
    simpa only [arcs, slack_flow_arc_order_eq] using slack_flow_arc_order_nodup' G
  exact (nodup.idxOf_getElem _ h).symm.trans (congrArg arcs.idxOf getArc)

private theorem slack_arc_order_offsets (G : Instance) :
    (slackFlowArcOrder G).map slackFlowArcOffset = List.range (slackFlowArcOrder G).length := by
  let arcs := slackFlowArcOrder G
  have nodup : arcs.Nodup := by
    simpa only [arcs, slack_flow_arc_order_eq] using slack_flow_arc_order_nodup' G
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range]
  · intro i hi hj
    simpa only [List.getElem_map, List.getElem_range, slack_flow_arc_offset_eq_index] using
      nodup.idxOf_getElem i (by simpa only [List.length_map] using hi)

private def slackFlowArcRanksWord (G : Instance) : Word :=
  wordBatch ((slackFlowArcOrder G).map (fun arc => shoreSelectorIndex (slackFlowArcOffset arc)))

private noncomputable def slackFlowArcRanksMachine : PolyMachine :=
  composePolyMachines (composePolyMachines slackUnaryDimensionsMachine unaryFlowArcCountMachine) insideIndexMachine

private theorem slack_flow_arc_ranks_machine_computes (G : Instance) :
    slackFlowArcRanksMachine.computes (slackGraphMetadataWord G) (slackFlowArcRanksWord G) := by
  let count := (slackFlowArcOrder G).length
  have hIndex := inside_index_machine_computes (List.replicate count true)
  rw [inside_index_words_true_ticks, ← List.range_eq_range', ← slack_arc_order_offsets G] at hIndex
  have hRanks : insideIndexMachine.computes (unaryNatWord count) (slackFlowArcRanksWord G) := by
    simpa only [unaryNatWord, slackFlowArcRanksWord, List.map_map, Function.comp_def] using hIndex
  have hCount := unary_flow_arc_count_machine_computes G.n G.f G.m
  rw [← slack_flow_arc_order_length G] at hCount
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (slack_unary_dimensions_machine_computes G) hCount) hRanks

private def flowArcAddressWord (G : Instance) (z s : Fin G.n) (arc : SlackNetworkArc G) : Word :=
  slackContextWord (unaryNatWord (slackFlowArcOffset arc))
    (natWord (slackOperandOffset (SlackOperandReference.column (.inr ((z, s), arc)))))

private noncomputable def flowArcAddressEntryMachine : PolyMachine :=
  let rank := composePolyMachines unaryLookupEntriesMachine unaryLengthMachine
  let address := composePolyMachines (pairOutputMachine dropUnaryHeaderMachine rank) flowOperandAddressMachine
  composePolyMachines (pairOutputMachine rank address) batchEntryMachine

private theorem flow_arc_address_entry_machine_computes (G : Instance) (z s : Fin G.n) (arc : SlackNetworkArc G) :
    flowArcAddressEntryMachine.computes
      (shoreSelectorIndex (slackFlowArcOffset arc) ++ (unaryNatWord (slackPairFlowBase G.n G.f G.m z.val s.val)))
      (batchEntryWord (flowArcAddressWord G z s arc)) := by
  let index := slackFlowArcOffset arc
  let base := unaryNatWord (slackPairFlowBase G.n G.f G.m z.val s.val)
  have hLength := unary_length_machine_computes (List.replicate index false)
  rw [List.length_replicate] at hLength
  have hIndex := compose_poly_machines_computes _ _ _ _ _
    (unary_lookup_entries_machine_computes index base) hLength
  have hFirst := drop_unary_header_machine_computes index base
  have hAddress := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hFirst hIndex) (flow_operand_address_machine_computes G z s arc)
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hIndex hAddress) (batch_entry_machine_computes _)

private def pairFlowArcAddressesWord (G : Instance) (z s : Fin G.n) : Word :=
  slackContextWord (encodeEdgeWord (z.val, s.val)) (wordBatch ((slackFlowArcOrder G).map (flowArcAddressWord G z s)))

private noncomputable def pairFlowArcAddressesMachine : PolyMachine :=
  let indices := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let base := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let jobs := composePolyMachines (pairOutputMachine base keepFrameContextMachine) sharedBatchMachine
  pairOutputMachine indices (composePolyMachines jobs (batchMachine flowArcAddressEntryMachine))

/-- Attach the absolute operand-table address to each labelled arc ordinal. -/
private theorem pair_flow_arc_addresses_machine_computes (G : Instance) (z s : Fin G.n) :
    pairFlowArcAddressesMachine.computes
      (slackContextWord (slackFlowArcRanksWord G) (pairFlowBaseWord G.n G.f G.m z.val s.val))
      (pairFlowArcAddressesWord G z s) := by
  let arcs := slackFlowArcOrder G
  let ranks := slackFlowArcRanksWord G
  let pair := encodeEdgeWord (z.val, s.val)
  let base := unaryNatWord (slackPairFlowBase G.n G.f G.m z.val s.val)
  let input (arc : SlackNetworkArc G) := shoreSelectorIndex (slackFlowArcOffset arc) ++ base
  have hRest := take_frame_payload_computes ranks (slackContextWord pair base)
  have hPair := compose_poly_machines_computes _ _ _ _ _ hRest (keep_frame_context_machine_computes pair base)
  have hBase := compose_poly_machines_computes _ _ _ _ _ hRest (take_frame_payload_computes pair base)
  have hRanks := keep_frame_context_machine_computes ranks (slackContextWord pair base)
  have hShare : sharedBatchMachine.computes (slackContextWord base ranks) (wordBatch (arcs.map input)) := by
    simpa only [ranks, slackFlowArcRanksWord, sharedBatchWord, arcs, input, List.map_map, Function.comp_def] using
      shared_batch_machine_computes base (arcs.map fun arc => shoreSelectorIndex (slackFlowArcOffset arc))
  have hAddresses := batch_machine_on_entries flowArcAddressEntryMachine arcs input
    (fun arc => batchEntryWord (flowArcAddressWord G z s arc)) (fun arc _ =>
      flow_arc_address_entry_machine_computes G z s arc)
  have hFlat : (arcs.flatMap fun arc => batchEntryWord (flowArcAddressWord G z s arc)) =
      wordBatch (arcs.map (flowArcAddressWord G z s)) := by
    simp only [wordBatch, List.flatMap_map]
  rw [hFlat] at hAddresses
  exact pair_output_machine_computes _ _ _ _ _ hPair
    (compose_poly_machines_computes _ _ _ _ _
      (compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hBase hRanks) hShare)
      hAddresses)

private def slackFlowArcAddressBatchWord (G : Instance) (Z : Shore G) : Word :=
  wordBatch ((slackFlowShorePairs Z).map fun p => pairFlowArcAddressesWord G p.1 p.2)

private noncomputable def slackFlowArcAddressBatchMachine : PolyMachine :=
  let rankHeader := composePolyMachines (composePolyMachines keepFrameContextMachine slackFlowArcRanksMachine) batchEntryMachine
  let pairBases := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let jobs := composePolyMachines (pairOutputMachine rankHeader pairBases) prefixBatchMachine
  composePolyMachines jobs (batchMachine (composePolyMachines pairFlowArcAddressesMachine batchEntryMachine))

private theorem slack_flow_arc_address_batch_machine_computes (G : Instance) (Z : Shore G) :
    slackFlowArcAddressBatchMachine.computes
      (slackContextWord (slackGraphMetadataWord G) (slackContextWord (shoreWord Z) (slackPairFlowBasesWord G Z)))
      (slackFlowArcAddressBatchWord G Z) := by
  let graph := slackGraphMetadataWord G
  let target := slackContextWord (shoreWord Z) (slackPairFlowBasesWord G Z)
  let ranks := slackFlowArcRanksWord G
  let pairs := slackFlowShorePairs Z
  let pairBase (p : Fin G.n × Fin G.n) := pairFlowBaseWord G.n G.f G.m p.1.val p.2.val
  let output (p : Fin G.n × Fin G.n) := batchEntryWord (pairFlowArcAddressesWord G p.1 p.2)
  let entry := composePolyMachines pairFlowArcAddressesMachine batchEntryMachine
  have hGraph := keep_frame_context_machine_computes graph target
  have hRanks := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hGraph (slack_flow_arc_ranks_machine_computes G))
    (batch_entry_machine_computes ranks)
  have hPairs := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes graph target)
    (take_frame_payload_computes (shoreWord Z) (slackPairFlowBasesWord G Z))
  have hJobs := prefix_batch_machine_computes (batchEntryWord ranks) (pairs.map pairBase)
  have hInputs : (pairs.map pairBase).map (batchEntryWord ranks ++ ·) =
      pairs.map (fun p => slackContextWord ranks (pairBase p)) := by
    simp only [List.map_map, Function.comp_def, batchEntryWord, slackContextWord, List.append_assoc,
      List.cons_append]
  rw [hInputs] at hJobs
  have hBatch := batch_machine_on_entries entry pairs (fun p => slackContextWord ranks (pairBase p)) output
    (fun p _ => compose_poly_machines_computes _ _ _ _ _
      (pair_flow_arc_addresses_machine_computes G p.1 p.2) (batch_entry_machine_computes _))
  have hFlat : pairs.flatMap output = slackFlowArcAddressBatchWord G Z := by
    simp only [pairs, output, slackFlowArcAddressBatchWord, wordBatch, List.flatMap_map]
  rw [hFlat] at hBatch
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hRanks hPairs) hJobs)
    hBatch

private noncomputable def slackRecoveryFlowAddressesMachine : PolyMachine :=
  let shore := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let address := pairOutputMachine keepFrameContextMachine (pairOutputMachine shore slackFlowArcAddressBatchMachine)
  composePolyMachines slackRecoveryFlowOffsetsMachine (mapFrameContextMachine address)

/-- Enumerate the absolute flow-operand address of every labelled arc for
every ordered shore pair directly from the serialized recovery input. -/
private theorem slack_recovery_flow_addresses_machine_computes (G : Instance) (x : Point G) (Z : Shore G)
    (body : Word) :
    slackRecoveryFlowAddressesMachine.computes (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) body)
      (slackContextWord
        (slackContextWord (slackGraphMetadataWord G) (slackContextWord (shoreWord Z) (slackFlowArcAddressBatchWord G Z)))
        (slackContextWord (pointWord x) body)) := by
  let graph := slackGraphMetadataWord G
  let target := slackContextWord (shoreWord Z) (slackPairFlowBasesWord G Z)
  have hGraph := keep_frame_context_machine_computes graph target
  have hShore := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes graph target)
    (keep_frame_context_machine_computes (shoreWord Z) (slackPairFlowBasesWord G Z))
  have hAddresses := pair_output_machine_computes _ _ _ _ _ hGraph
    (pair_output_machine_computes _ _ _ _ _ hShore (slack_flow_arc_address_batch_machine_computes G Z))
  exact compose_poly_machines_computes _ _ _ _ _ (slack_recovery_flow_offsets_machine_computes G x Z body)
    (map_frame_context_computes _ _ (slackContextWord (pointWord x) body) _ hAddresses)

private def flowArcValueWord (G : Instance) (X : SlackFlowColumn G → ℚ) (z s : Fin G.n) (arc : SlackNetworkArc G) : Word :=
  slackContextWord (unaryNatWord (slackFlowArcOffset arc)) (ratWord (X (.inr ((z, s), arc))))

private noncomputable def flowArcValueEntryMachine : PolyMachine :=
  composePolyMachines (framePolyMachine rationalLookupMachine true) batchEntryMachine

private theorem flow_arc_value_entry_machine_computes (G : Instance) (x : Point G) (X : SlackFlowColumn G → ℚ)
    (z s : Fin G.n) (arc : SlackNetworkArc G) :
    flowArcValueEntryMachine.computes (flowArcAddressWord G z s arc ++ slackOperandTableWord G x X)
      (batchEntryWord (flowArcValueWord G X z s arc)) := by
  let ref := SlackOperandReference.column (.inr ((z, s), arc))
  let rank := unaryNatWord (slackFlowArcOffset arc)
  let index := slackOperandOffset ref
  let table := slackOperandTableWord G x X
  let values := slackOperandValues G x X
  obtain ⟨hi, hValue⟩ := List.getElem?_eq_some_iff.mp (slack_operand_get_some G x X ref)
  have hLookup := rational_lookup_machine_computes values index hi
  rw [hValue] at hLookup
  have hInput : flowArcAddressWord G z s arc ++ table = slackContextWord rank (natWord index ++ table) := by
    simp only [flowArcAddressWord, slackContextWord, rank, index, ref, List.append_assoc, List.cons_append]
  rw [hInput]
  exact compose_poly_machines_computes _ _ _ _ _
    (frame_machine_maps_payload _ rank _ _ hLookup) (batch_entry_machine_computes _)

private def pairFlowArcValuesWord (G : Instance) (X : SlackFlowColumn G → ℚ) (z s : Fin G.n) : Word :=
  slackContextWord (encodeEdgeWord (z.val, s.val)) (wordBatch ((slackFlowArcOrder G).map (flowArcValueWord G X z s)))

private noncomputable def pairFlowArcValuesMachine : PolyMachine :=
  let indices := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let requests := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let jobs := composePolyMachines (pairOutputMachine keepFrameContextMachine requests) sharedBatchMachine
  pairOutputMachine indices (composePolyMachines jobs (batchMachine flowArcValueEntryMachine))

private theorem pair_flow_arc_values_machine_computes (G : Instance) (x : Point G) (X : SlackFlowColumn G → ℚ)
    (z s : Fin G.n) :
    pairFlowArcValuesMachine.computes (slackContextWord (slackOperandTableWord G x X) (pairFlowArcAddressesWord G z s))
      (pairFlowArcValuesWord G X z s) := by
  let arcs := slackFlowArcOrder G
  let table := slackOperandTableWord G x X
  let pair := encodeEdgeWord (z.val, s.val)
  let requests := wordBatch (arcs.map (flowArcAddressWord G z s))
  let input (arc : SlackNetworkArc G) := flowArcAddressWord G z s arc ++ table
  have hRest := take_frame_payload_computes table (slackContextWord pair requests)
  have hPair := compose_poly_machines_computes _ _ _ _ _ hRest (keep_frame_context_machine_computes pair requests)
  have hRequests := compose_poly_machines_computes _ _ _ _ _ hRest (take_frame_payload_computes pair requests)
  have hTable := keep_frame_context_machine_computes table (slackContextWord pair requests)
  have hShare : sharedBatchMachine.computes (slackContextWord table requests) (wordBatch (arcs.map input)) := by
    simpa only [requests, sharedBatchWord, input, List.map_map, Function.comp_def] using
      shared_batch_machine_computes table (arcs.map (flowArcAddressWord G z s))
  have hValues := batch_machine_on_entries flowArcValueEntryMachine arcs input
    (fun arc => batchEntryWord (flowArcValueWord G X z s arc)) (fun arc _ =>
      flow_arc_value_entry_machine_computes G x X z s arc)
  have hFlat : (arcs.flatMap fun arc => batchEntryWord (flowArcValueWord G X z s arc)) =
      wordBatch (arcs.map (flowArcValueWord G X z s)) := by
    simp only [wordBatch, List.flatMap_map]
  rw [hFlat] at hValues
  exact pair_output_machine_computes _ _ _ _ _ hPair
    (compose_poly_machines_computes _ _ _ _ _
      (compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hTable hRequests) hShare)
      hValues)

private def slackFlowArcValueBatchWord (G : Instance) (Z : Shore G) (X : SlackFlowColumn G → ℚ) : Word :=
  wordBatch ((slackFlowShorePairs Z).map fun p => pairFlowArcValuesWord G X p.1 p.2)

private noncomputable def slackFlowArcValueBatchMachine : PolyMachine :=
  let table := composePolyMachines (composePolyMachines takeFramePayloadMachine slackOperandTableMachine) batchEntryMachine
  let addresses := composePolyMachines keepFrameContextMachine
    (composePolyMachines takeFramePayloadMachine takeFramePayloadMachine)
  let jobs := composePolyMachines (pairOutputMachine table addresses) prefixBatchMachine
  composePolyMachines jobs (batchMachine (composePolyMachines pairFlowArcValuesMachine batchEntryMachine))

private theorem slack_flow_arc_value_batch_machine_computes (G : Instance) (x : Point G) (Z : Shore G)
    (X : SlackFlowColumn G → ℚ) :
    slackFlowArcValueBatchMachine.computes
      (slackContextWord
        (slackContextWord (slackGraphMetadataWord G) (slackContextWord (shoreWord Z) (slackFlowArcAddressBatchWord G Z)))
        (slackContextWord (pointWord x) (slackLPAssignmentWord G X)))
      (slackFlowArcValueBatchWord G Z X) := by
  let addresses := slackFlowArcAddressBatchWord G Z
  let shore := slackContextWord (shoreWord Z) addresses
  let graph := slackGraphMetadataWord G
  let context := slackContextWord graph shore
  let guideAndAssignment := slackContextWord (pointWord x) (slackLPAssignmentWord G X)
  let table := slackOperandTableWord G x X
  let pairs := slackFlowShorePairs Z
  let queries (p : Fin G.n × Fin G.n) := pairFlowArcAddressesWord G p.1 p.2
  let output (p : Fin G.n × Fin G.n) := batchEntryWord (pairFlowArcValuesWord G X p.1 p.2)
  let entry := composePolyMachines pairFlowArcValuesMachine batchEntryMachine
  have hTable := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes context guideAndAssignment)
      (slack_operand_table_machine_computes G x X))
    (batch_entry_machine_computes table)
  have hAddresses := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes context guideAndAssignment)
    (compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes graph shore)
      (take_frame_payload_computes (shoreWord Z) addresses))
  have hJobs := prefix_batch_machine_computes (batchEntryWord table) (pairs.map queries)
  have hInputs : (pairs.map queries).map (batchEntryWord table ++ ·) =
      pairs.map (fun p => slackContextWord table (queries p)) := by
    simp only [List.map_map, Function.comp_def, batchEntryWord, slackContextWord, List.append_assoc, List.cons_append]
  rw [hInputs] at hJobs
  have hBatch := batch_machine_on_entries entry pairs (fun p => slackContextWord table (queries p)) output
    (fun p _ => compose_poly_machines_computes _ _ _ _ _
      (pair_flow_arc_values_machine_computes G x X p.1 p.2) (batch_entry_machine_computes _))
  have hFlat : pairs.flatMap output = slackFlowArcValueBatchWord G Z X := by
    simp only [pairs, output, slackFlowArcValueBatchWord, wordBatch, List.flatMap_map]
  rw [hFlat] at hBatch
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hTable hAddresses) hJobs)
    hBatch

private noncomputable def slackRecoveryFlowValuesMachine : PolyMachine :=
  composePolyMachines slackRecoveryFlowAddressesMachine slackFlowArcValueBatchMachine

/-- Recover the ordered batches of arc flows from a canonically serialized LP solution.
Each flow retains its arc ordinal and its inside/outside vertex pair. -/
private theorem slack_recovery_flow_values_machine_computes (G : Instance) (x : Point G) (Z : Shore G)
    (values : List ℚ) (hWidth : values.length = (slackLPColumnOrder G).length) :
    slackRecoveryFlowValuesMachine.computes
      (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) (values.flatMap ratWord))
      (slackFlowArcValueBatchWord G Z (slackLPAssignmentFromList G values)) := by
  let X := slackLPAssignmentFromList G values
  have hValues : slackLPAssignmentWord G X = values.flatMap ratWord := by
    unfold slackLPAssignmentWord
    rw [← List.flatMap_map, slack_lp_ordered_map_from_assignment G values hWidth]
  have hAddresses := slack_recovery_flow_addresses_machine_computes G x Z (slackLPAssignmentWord G X)
  have hLookup := slack_flow_arc_value_batch_machine_computes G x Z X
  rw [hValues] at hAddresses hLookup
  exact compose_poly_machines_computes _ _ _ _ _ hAddresses hLookup

end BoundedWeights.ExactLP
