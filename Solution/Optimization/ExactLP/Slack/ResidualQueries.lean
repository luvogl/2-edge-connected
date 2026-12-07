module

public import Solution.Optimization.ExactLP.Slack.FlowQueries
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Slack.FlowQueries

/-! # Encoding the comparisons and endpoints of residual arcs -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private noncomputable def concatenateOutputsMachine (left right : PolyMachine) : PolyMachine :=
  composePolyMachines (pairOutputMachine left right) stripPrefixMachine

private theorem concatenate_outputs_machine_computes {left right : PolyMachine} {input leftWord rightWord : Word}
    (hLeft : left.computes input leftWord) (hRight : right.computes input rightWord) :
    (concatenateOutputsMachine left right).computes input (leftWord ++ rightWord) :=
  compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hLeft hRight)
    (strip_prefix_machine_computes leftWord rightWord)

private theorem constant_word_machine_computes (input output : Word) :
    (mapWordMachine (fun _ => []) output).computes input output := by
  have hEmpty (w : Word) : w.flatMap (fun _ => ([] : Word)) = [] := by
    induction w with
    | nil => rfl
    | cons bit w ih => simpa only [List.flatMap_cons, List.nil_append] using ih
  simpa only [hEmpty, List.nil_append] using map_word_machine_computes (fun _ => []) output input

private noncomputable def selectFramedWordMachine : PolyMachine :=
  let flag := keepFrameContextMachine
  let opposite := composePolyMachines flag (mapWordMachine (fun bit => [!bit]) [])
  let yes := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let no := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let selectYes := composePolyMachines (concatenateOutputsMachine flag yes) guardWordMachine
  let selectNo := composePolyMachines (concatenateOutputsMachine opposite no) guardWordMachine
  concatenateOutputsMachine selectYes selectNo

/-- Select either framed word, allowing the alternatives to have different lengths. -/
private theorem select_framed_word_machine_computes (flag : Bool) (yes no : Word) :
    selectFramedWordMachine.computes (slackContextWord [flag] (slackContextWord yes no))
      (if flag then yes else no) := by
  have hFlag := keep_frame_context_machine_computes [flag] (slackContextWord yes no)
  have hRest := take_frame_payload_computes [flag] (slackContextWord yes no)
  have hYes := compose_poly_machines_computes _ _ _ _ _ hRest (keep_frame_context_machine_computes yes no)
  have hNo := compose_poly_machines_computes _ _ _ _ _ hRest (take_frame_payload_computes yes no)
  have hOpp := map_word_machine_computes (fun bit => [!bit]) [] [flag]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hOpp
  have hSelectYes := compose_poly_machines_computes _ _ _ _ _
    (concatenate_outputs_machine_computes hFlag hYes) (guard_word_machine_computes flag yes)
  have hSelectNo := compose_poly_machines_computes _ _ _ _ _
    (concatenate_outputs_machine_computes (compose_poly_machines_computes _ _ _ _ _ hFlag hOpp) hNo)
    (guard_word_machine_computes (!flag) no)
  have h := concatenate_outputs_machine_computes hSelectYes hSelectNo
  cases flag <;> simpa only [selectFramedWordMachine, Bool.not_false, Bool.not_true, ite_true, ite_false, Bool.false_eq_true,
    List.append_nil, List.nil_append] using h

private noncomputable def natEqualityMachine : PolyMachine :=
  let left := composePolyMachines keepFrameContextMachine keepFrameContextMachine
  let right := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let comparisons := composePolyMachines (pairOutputMachine left right) unsignedComparisonBitsMachine
  let negated := composePolyMachines comparisons (mapWordMachine (fun bit => [!bit]) [])
  composePolyMachines negated allWordMachine

private theorem nat_equality_machine_computes (a b : ℕ) :
    natEqualityMachine.computes (slackContextWord (natWord a) (natWord b)) [decide (a = b)] := by
  let left := Computability.encodeNat a
  let right := Computability.encodeNat b
  have hLeft := keep_frame_context_machine_computes left []
  have hRight := keep_frame_context_machine_computes right []
  rw [← nat_word_append_context, List.append_nil] at hLeft hRight
  have hFields := pair_output_machine_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes (natWord a) (natWord b)) hLeft)
    (compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes (natWord a) (natWord b)) hRight)
  have hBits := unsigned_comparison_bits_machine_computes left right
  simp only [left, right, binary_word_value_encode] at hBits
  let lt : Bool := decide (a < b)
  let gt : Bool := decide (b < a)
  have hNeg := map_word_machine_computes (fun bit => [!bit]) [] [lt, gt]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.singleton_append] at hNeg
  have hAll := all_word_machine_computes [!lt, !gt]
  have hEq : [!lt, !gt].all id = decide (a = b) := by
    rcases lt_trichotomy a b with h | h | h
    · simp [lt, gt, h, Nat.not_lt_of_ge h.le, h.ne]
    · subst b
      simp [lt, gt]
    · simp [lt, gt, h, Nat.not_lt_of_ge h.le, h.ne.symm]
  rw [hEq] at hAll
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _
      (compose_poly_machines_computes _ _ _ _ _ hFields hBits) hNeg) hAll

private noncomputable def rootedCapacityAddressMachine : PolyMachine :=
  let outside := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let nominal := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let check := composePolyMachines (pairOutputMachine keepFrameContextMachine outside) natEqualityMachine
  let alternatives := pairOutputMachine (mapWordMachine (fun _ => []) (natWord 0)) nominal
  composePolyMachines (pairOutputMachine check alternatives) selectFramedWordMachine

private theorem rooted_capacity_address_machine_computes (head outside nominal : ℕ) :
    rootedCapacityAddressMachine.computes
      (slackContextWord (natWord head) (slackContextWord (natWord outside) (natWord nominal)))
      (natWord (if head = outside then 0 else nominal)) := by
  let rest := slackContextWord (natWord outside) (natWord nominal)
  let input := slackContextWord (natWord head) rest
  have hHead := keep_frame_context_machine_computes (natWord head) rest
  have hRest := take_frame_payload_computes (natWord head) rest
  have hOutside := compose_poly_machines_computes _ _ _ _ _ hRest
    (keep_frame_context_machine_computes (natWord outside) (natWord nominal))
  have hNominal := compose_poly_machines_computes _ _ _ _ _ hRest
    (take_frame_payload_computes (natWord outside) (natWord nominal))
  have hTest := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hHead hOutside) (nat_equality_machine_computes head outside)
  have hAlternatives := pair_output_machine_computes _ _ _ _ _
    (constant_word_machine_computes input (natWord 0)) hNominal
  have hSelect := select_framed_word_machine_computes (decide (head = outside)) (natWord 0) (natWord nominal)
  have hSelected : (if decide (head = outside) then natWord 0 else natWord nominal) =
      natWord (if head = outside then 0 else nominal) := by
    by_cases he : head = outside <;> simp [he]
  rw [hSelected] at hSelect
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hTest hAlternatives) hSelect

private def arcOperandFieldsWord (tail head flow capacity : ℕ) : Word :=
  slackContextWord (natWord tail) (slackContextWord (natWord head)
    (slackContextWord (natWord flow) (natWord capacity)))

private noncomputable def arcOperandHeadMachine : PolyMachine :=
  composePolyMachines takeFramePayloadMachine keepFrameContextMachine

private noncomputable def arcOperandAddressesMachine : PolyMachine :=
  composePolyMachines takeFramePayloadMachine takeFramePayloadMachine

private theorem arc_operand_head_machine_computes (tail head flow capacity : ℕ) :
    arcOperandHeadMachine.computes (arcOperandFieldsWord tail head flow capacity) (natWord head) :=
  compose_poly_machines_computes _ _ _ _ _
    (take_frame_payload_computes (natWord tail) (slackContextWord (natWord head) (slackContextWord (natWord flow) (natWord capacity))))
    (keep_frame_context_machine_computes (natWord head) (slackContextWord (natWord flow) (natWord capacity)))

private theorem arc_operand_addresses_machine_computes (tail head flow capacity : ℕ) :
    arcOperandAddressesMachine.computes (arcOperandFieldsWord tail head flow capacity)
      (slackContextWord (natWord flow) (natWord capacity)) :=
  compose_poly_machines_computes _ _ _ _ _
    (take_frame_payload_computes (natWord tail) (slackContextWord (natWord head) (slackContextWord (natWord flow) (natWord capacity))))
    (take_frame_payload_computes (natWord head) (slackContextWord (natWord flow) (natWord capacity)))

private noncomputable def arcComparisonPrefixMachine (backwards : Bool) : PolyMachine :=
  let tail := if backwards then arcOperandHeadMachine else keepFrameContextMachine
  let flow := composePolyMachines arcOperandAddressesMachine keepFrameContextMachine
  let capacity := composePolyMachines arcOperandAddressesMachine takeFramePayloadMachine
  let left := if backwards then mapWordMachine (fun _ => []) (natWord 0) else flow
  let right := if backwards then flow else capacity
  pairOutputMachine tail (pairOutputMachine left (composePolyMachines right batchEntryMachine))

private theorem arc_comparison_prefix_machine_computes (tail head flow capacity : ℕ) (backwards : Bool) :
    (arcComparisonPrefixMachine backwards).computes (arcOperandFieldsWord tail head flow capacity)
      (if backwards then operandQueryPrefix head 0 flow else operandQueryPrefix tail flow capacity) := by
  let input := arcOperandFieldsWord tail head flow capacity
  have hTail := keep_frame_context_machine_computes (natWord tail)
    (slackContextWord (natWord head) (slackContextWord (natWord flow) (natWord capacity)))
  have hHead := arc_operand_head_machine_computes tail head flow capacity
  have hAddresses := arc_operand_addresses_machine_computes tail head flow capacity
  have hFlow := compose_poly_machines_computes _ _ _ _ _ hAddresses
    (keep_frame_context_machine_computes (natWord flow) (natWord capacity))
  have hCap := compose_poly_machines_computes _ _ _ _ _ hAddresses
    (take_frame_payload_computes (natWord flow) (natWord capacity))
  have pack {m1 m2 m3 : PolyMachine} {v l r : ℕ}
      (h1 : m1.computes input (natWord v)) (h2 : m2.computes input (natWord l))
      (h3 : m3.computes input (natWord r)) :
      (pairOutputMachine m1 (pairOutputMachine m2 (composePolyMachines m3 batchEntryMachine))).computes input
        (operandQueryPrefix v l r) := by
    have h := pair_output_machine_computes _ _ _ _ _ h1 (pair_output_machine_computes _ _ _ _ _ h2
      (compose_poly_machines_computes _ _ _ _ _ h3 (batch_entry_machine_computes (natWord r))))
    have hWord := operand_query_prefix_append v l r []
    rw [List.append_nil] at hWord
    rw [hWord]
    simpa only [batchEntryWord, slackContextWord, List.append_nil] using h
  cases backwards
  · exact pack hTail hFlow hCap
  · exact pack hHead (constant_word_machine_computes input (natWord 0)) hFlow

private noncomputable def arcResidualPrefixesMachine : PolyMachine :=
  concatenateOutputsMachine (composePolyMachines (arcComparisonPrefixMachine false) batchEntryMachine)
    (composePolyMachines (arcComparisonPrefixMachine true) batchEntryMachine)

private theorem arc_residual_prefixes_machine_computes (tail head flow capacity : ℕ) :
    arcResidualPrefixesMachine.computes (arcOperandFieldsWord tail head flow capacity)
      (wordBatch [operandQueryPrefix tail flow capacity, operandQueryPrefix head 0 flow]) := by
  have hForward := arc_comparison_prefix_machine_computes tail head flow capacity false
  have hBackward := arc_comparison_prefix_machine_computes tail head flow capacity true
  simp only [Bool.false_eq_true, ite_false, ite_true] at hForward hBackward
  have h := concatenate_outputs_machine_computes
    (compose_poly_machines_computes _ _ _ _ _ hForward (batch_entry_machine_computes _))
    (compose_poly_machines_computes _ _ _ _ _ hBackward (batch_entry_machine_computes _))
  simpa only [arcResidualPrefixesMachine, wordBatch, List.flatMap_cons, List.flatMap_nil, List.append_nil] using h

private noncomputable def arcResidualHeadsMachine : PolyMachine :=
  let headQuery := composePolyMachines (addWordPrefixMachine (batchEntryWord [true])) batchEntryMachine
  concatenateOutputsMachine (composePolyMachines arcOperandHeadMachine headQuery)
    (composePolyMachines keepFrameContextMachine headQuery)

private theorem arc_residual_heads_machine_computes (tail head flow capacity : ℕ) :
    arcResidualHeadsMachine.computes (arcOperandFieldsWord tail head flow capacity)
      (wordBatch [binaryEndpointQueryWord true head, binaryEndpointQueryWord true tail]) := by
  have hQuery (v : ℕ) : (composePolyMachines (addWordPrefixMachine (batchEntryWord [true])) batchEntryMachine).computes
      (natWord v) (batchEntryWord (binaryEndpointQueryWord true v)) :=
    compose_poly_machines_computes _ _ _ _ _ (add_word_prefix_machine_computes (batchEntryWord [true]) (natWord v))
      (batch_entry_machine_computes _)
  have hTail := keep_frame_context_machine_computes (natWord tail)
    (slackContextWord (natWord head) (slackContextWord (natWord flow) (natWord capacity)))
  have hHead := arc_operand_head_machine_computes tail head flow capacity
  have h := concatenate_outputs_machine_computes
    (compose_poly_machines_computes _ _ _ _ _ hHead (hQuery head))
    (compose_poly_machines_computes _ _ _ _ _ hTail (hQuery tail))
  simpa only [arcResidualHeadsMachine, wordBatch, List.flatMap_cons, List.flatMap_nil, List.append_nil] using h

private def slackArcOperandFieldsWord (G : Instance) (z s : Fin G.n) (arc : SlackNetworkArc G) : Word :=
  arcOperandFieldsWord (slackNetworkTail G s arc).val (slackNetworkHead G z arc).val
    (slackOperandOffset (.column (.inr ((z, s), arc)))) (slackOperandOffset (slackCapacityReference G s arc))

/-- One arc yields the forward and backward comparison prefixes in decoder order. -/
private theorem slack_arc_residual_prefixes_machine_computes (G : Instance) (z s : Fin G.n) (arc : SlackNetworkArc G) :
    arcResidualPrefixesMachine.computes (slackArcOperandFieldsWord G z s arc)
      (wordBatch [slackFlowOperandQueryPrefix G z s (arc, false), slackFlowOperandQueryPrefix G z s (arc, true)]) :=
  arc_residual_prefixes_machine_computes _ _ _ _

private theorem slack_arc_residual_heads_machine_computes (G : Instance) (z s : Fin G.n) (arc : SlackNetworkArc G) :
    arcResidualHeadsMachine.computes (slackArcOperandFieldsWord G z s arc)
      (endpointQueriesWord (residualHeadQueries [(arc, false), (arc, true)] (slackNetworkTail G s) (slackNetworkHead G z))) :=
  arc_residual_heads_machine_computes _ _ _ _

private def unrootedPhysicalCapacityAddress {G : Instance} : Edge G → ℕ
  | .inl _ => 1
  | .inr e => e.val + 2

private def physicalArcDescriptorWord (G : Instance) (a : Arc G) : Word :=
  let ends := G.arcEnds a
  slackContextWord (unaryNatWord (slackFlowArcOffset (.inl a)))
    (slackContextWord (encodeEdgeWord (ends.1.val, ends.2.val)) (natWord (unrootedPhysicalCapacityAddress a.1)))

private noncomputable def encodedEdgeHeadMachine : PolyMachine :=
  composePolyMachines takeFramePayloadMachine takeEncodedNatMachine

private theorem encoded_edge_head_machine_computes (tail head : ℕ) (rest : Word) :
    encodedEdgeHeadMachine.computes (encodeEdgeWord (tail, head) ++ rest) (natWord head) := by
  have hDrop := take_frame_payload_computes (Computability.encodeNat tail) (natWord head ++ rest)
  rw [← nat_word_append_context] at hDrop
  have h := compose_poly_machines_computes _ _ _ _ _ hDrop (take_encoded_nat_machine_computes head rest)
  simpa only [encodedEdgeHeadMachine, encodeEdgeWord, List.append_assoc] using h

private noncomputable def orientedEncodedEdgeMachine (reverse : Bool) : PolyMachine :=
  if reverse then concatenateOutputsMachine encodedEdgeHeadMachine takeEncodedNatMachine else takeEncodedEdgeMachine

private theorem oriented_encoded_edge_machine_computes (tail head : ℕ) (reverse : Bool) :
    (orientedEncodedEdgeMachine reverse).computes (encodeEdgeWord (tail, head))
      (encodeEdgeWord (if reverse then (head, tail) else (tail, head))) := by
  cases reverse
  · simpa only [orientedEncodedEdgeMachine, Bool.false_eq_true, ite_false, List.append_nil] using
      take_encoded_edge_machine_computes (tail, head) []
  · have hHead := encoded_edge_head_machine_computes tail head []
    rw [List.append_nil] at hHead
    simpa only [orientedEncodedEdgeMachine, ite_true, encodeEdgeWord] using
      concatenate_outputs_machine_computes hHead (take_encoded_nat_machine_computes tail (natWord head))

private noncomputable def physicalArcDescriptorMachine (paid reverse : Bool) : PolyMachine :=
  let rank := composePolyMachines unaryLookupEntriesMachine unaryLengthMachine
  let offset := composePolyMachines dropUnaryHeaderMachine keepFrameContextMachine
  let graph := composePolyMachines dropUnaryHeaderMachine takeFramePayloadMachine
  let physical := unarySumMachine offset rank
  let address := composePolyMachines physical countFlagsMachine
  let endpoints := composePolyMachines
    (composePolyMachines (concatenateOutputsMachine address graph) graphEdgeLookupMachine)
    (orientedEncodedEdgeMachine reverse)
  let direction := mapWordMachine (fun _ => []) (unaryNatWord reverse.toNat)
  let ordinal := unarySumMachine (unarySumMachine physical physical) direction
  let capacity := if paid then
      composePolyMachines (unarySumMachine rank (mapWordMachine (fun _ => []) (unaryNatWord 2))) countFlagsMachine
    else mapWordMachine (fun _ => []) (natWord 1)
  pairOutputMachine ordinal (pairOutputMachine endpoints capacity)

/-- Encode the two ordered endpoints and the nominal capacity-table address
of a physical arc, preserving the distinct ordinal of every edge label. -/
private theorem physical_arc_descriptor_machine_computes (G : Instance) (e : Edge G) (paid reverse : Bool)
    (start rank : ℕ) (hRank : start + rank = slackPhysicalEdgeOffset e)
    (hCapacity : (if paid then rank + 2 else 1) = unrootedPhysicalCapacityAddress e) :
    (physicalArcDescriptorMachine paid reverse).computes
      (shoreSelectorIndex rank ++ slackContextWord (unaryNatWord start) (graphWord G))
      (physicalArcDescriptorWord G (e, reverse)) := by
  let rest := slackContextWord (unaryNatWord start) (graphWord G)
  let input := shoreSelectorIndex rank ++ rest
  have hRankLength := unary_length_machine_computes (List.replicate rank false)
  rw [List.length_replicate] at hRankLength
  have hLocal := compose_poly_machines_computes _ _ _ _ _
    (unary_lookup_entries_machine_computes rank rest) hRankLength
  have hRest := drop_unary_header_machine_computes rank rest
  have hStart := compose_poly_machines_computes _ _ _ _ _ hRest
    (keep_frame_context_machine_computes (unaryNatWord start) (graphWord G))
  have hGraph := compose_poly_machines_computes _ _ _ _ _ hRest
    (take_frame_payload_computes (unaryNatWord start) (graphWord G))
  have hPhysical := unary_sum_machine_computes hStart hLocal
  rw [hRank] at hPhysical
  have hAddress := compose_poly_machines_computes _ _ _ _ _ hPhysical
    (count_unary_nat_word_machine_computes _)
  have hEnds := compose_poly_machines_computes _ _ _ _ _
    (concatenate_outputs_machine_computes hAddress hGraph) (graph_edge_lookup_machine_computes G e)
  have hOrient := oriented_encoded_edge_machine_computes (G.ends e).1.val (G.ends e).2.val reverse
  have hOrder : (if reverse then ((G.ends e).2.val, (G.ends e).1.val) else ((G.ends e).1.val, (G.ends e).2.val)) =
      ((G.arcEnds (e, reverse)).1.val, (G.arcEnds (e, reverse)).2.val) := by
    cases reverse <;> rfl
  rw [hOrder] at hOrient
  have hOrdinal := unary_sum_machine_computes (unary_sum_machine_computes hPhysical hPhysical)
    (constant_word_machine_computes input (unaryNatWord reverse.toNat))
  have hOrdinalEq : slackPhysicalEdgeOffset e + slackPhysicalEdgeOffset e + reverse.toNat =
      slackFlowArcOffset (.inl (e, reverse)) := by
    simp only [slackFlowArcOffset, two_mul]
  rw [hOrdinalEq] at hOrdinal
  have hCap := compose_poly_machines_computes _ _ _ _ _
    (unary_sum_machine_computes hLocal (constant_word_machine_computes input (unaryNatWord 2)))
    (count_unary_nat_word_machine_computes (rank + 2))
  have hCapacityMachine : (if paid then
      composePolyMachines (unarySumMachine (composePolyMachines unaryLookupEntriesMachine unaryLengthMachine)
        (mapWordMachine (fun _ => []) (unaryNatWord 2))) countFlagsMachine
      else mapWordMachine (fun _ => []) (natWord 1)).computes input
        (natWord (unrootedPhysicalCapacityAddress e)) := by
    rw [← hCapacity]
    cases paid
    · exact constant_word_machine_computes input (natWord 1)
    · exact hCap
  exact pair_output_machine_computes _ _ _ _ _ hOrdinal (pair_output_machine_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hEnds hOrient) hCapacityMachine)

private noncomputable def physicalArcDescriptorEntryMachine (paid : Bool) : PolyMachine :=
  concatenateOutputsMachine (composePolyMachines (physicalArcDescriptorMachine paid false) batchEntryMachine)
    (composePolyMachines (physicalArcDescriptorMachine paid true) batchEntryMachine)

private theorem physical_arc_descriptor_entry_machine_computes (G : Instance) (e : Edge G) (paid : Bool)
    (start rank : ℕ) (hRank : start + rank = slackPhysicalEdgeOffset e)
    (hCapacity : (if paid then rank + 2 else 1) = unrootedPhysicalCapacityAddress e) :
    (physicalArcDescriptorEntryMachine paid).computes
      (shoreSelectorIndex rank ++ slackContextWord (unaryNatWord start) (graphWord G))
      (wordBatch [physicalArcDescriptorWord G (e, false), physicalArcDescriptorWord G (e, true)]) := by
  have h := concatenate_outputs_machine_computes
    (compose_poly_machines_computes _ _ _ _ _
      (physical_arc_descriptor_machine_computes G e paid false start rank hRank hCapacity) (batch_entry_machine_computes _))
    (compose_poly_machines_computes _ _ _ _ _
      (physical_arc_descriptor_machine_computes G e paid true start rank hRank hCapacity) (batch_entry_machine_computes _))
  simpa only [physicalArcDescriptorEntryMachine, wordBatch, List.flatMap_cons, List.flatMap_nil, List.append_nil] using h

private noncomputable def physicalArcRangeMachine (paid : Bool) : PolyMachine :=
  let ranks := composePolyMachines takeFramePayloadMachine insideIndexMachine
  let jobs := composePolyMachines (pairOutputMachine keepFrameContextMachine ranks) sharedBatchMachine
  composePolyMachines jobs (batchMachine (physicalArcDescriptorEntryMachine paid))

private theorem physical_arc_range_machine_computes (G : Instance) (paid : Bool) (start count : ℕ)
    (label : Fin count → Edge G)
    (hRank : ∀ i, start + i.val = slackPhysicalEdgeOffset (label i))
    (hCapacity : ∀ i, (if paid then i.val + 2 else 1) = unrootedPhysicalCapacityAddress (label i)) :
    (physicalArcRangeMachine paid).computes
      (slackContextWord (slackContextWord (unaryNatWord start) (graphWord G)) (unaryNatWord count))
      (wordBatch ((listBothOrientations ((List.finRange count).map label)).map (physicalArcDescriptorWord G))) := by
  let indices := List.finRange count
  let context := slackContextWord (unaryNatWord start) (graphWord G)
  let ticks := unaryNatWord count
  let ranks := indices.map fun i => shoreSelectorIndex i.val
  let input (i : Fin count) := shoreSelectorIndex i.val ++ context
  let output (i : Fin count) := wordBatch [physicalArcDescriptorWord G (label i, false),
    physicalArcDescriptorWord G (label i, true)]
  have hVal : indices.map Fin.val = List.range count := by
    apply List.ext_getElem
    · simp only [indices, List.length_map, List.length_finRange, List.length_range]
    · intro i hi hj
      simp only [indices, List.getElem_map, List.getElem_finRange, List.getElem_range]
      rfl
  have hWords := inside_index_machine_computes (List.replicate count true)
  rw [inside_index_words_true_ticks, ← List.range_eq_range', ← hVal, List.map_map] at hWords
  have hRanks := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes context ticks) hWords
  have hShare : sharedBatchMachine.computes (slackContextWord context (wordBatch ranks))
      (wordBatch (indices.map input)) := by
    simpa only [ranks, input, sharedBatchWord, List.map_map, Function.comp_def] using
      shared_batch_machine_computes context ranks
  have hEntries := batch_machine_on_entries (physicalArcDescriptorEntryMachine paid) indices input output (fun i _ =>
    physical_arc_descriptor_entry_machine_computes G (label i) paid start i.val (hRank i) (hCapacity i))
  have hOutput : indices.flatMap output =
      wordBatch ((listBothOrientations (indices.map label)).map (physicalArcDescriptorWord G)) := by
    simp only [wordBatch, output, listBothOrientations, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_flatMap, List.flatMap_map, List.map_cons, List.map_nil,
      List.flatMap_assoc]
  rw [hOutput] at hEntries
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _
      (pair_output_machine_computes _ _ _ _ _ (keep_frame_context_machine_computes context ticks) hRanks) hShare) hEntries

private noncomputable def graphUnaryDimensionsMachine : PolyMachine :=
  composePolyMachines slackGraphMetadataMachine slackUnaryDimensionsMachine

private theorem graph_unary_dimensions_machine_computes (G : Instance) :
    graphUnaryDimensionsMachine.computes (graphWord G) (slackUnaryDimensionsWord G.n G.f G.m) :=
  compose_poly_machines_computes _ _ _ _ _ (slack_graph_metadata_machine_computes G) (slack_unary_dimensions_machine_computes G)

private noncomputable def graphEdgeRangeMachine (paid : Bool) : PolyMachine :=
  let counts := composePolyMachines graphUnaryDimensionsMachine takeFramePayloadMachine
  let free := composePolyMachines counts keepFrameContextMachine
  let start := if paid then free else mapWordMachine (fun _ => []) []
  let count := if paid then composePolyMachines counts takeFramePayloadMachine else free
  let shared := composePolyMachines (framePolyMachine start false) swapFrameMachine
  pairOutputMachine shared count

private theorem graph_edge_range_machine_computes (G : Instance) (paid : Bool) :
    (graphEdgeRangeMachine paid).computes (graphWord G)
      (slackContextWord (slackContextWord (unaryNatWord (if paid then G.f else 0)) (graphWord G))
        (unaryNatWord (if paid then G.m else G.f))) := by
  let counts := slackContextWord (unaryNatWord G.f) (unaryNatWord G.m)
  have hCounts := compose_poly_machines_computes _ _ _ _ _ (graph_unary_dimensions_machine_computes G)
    (take_frame_payload_computes (unaryNatWord G.n) counts)
  have hFree := compose_poly_machines_computes _ _ _ _ _ hCounts
    (keep_frame_context_machine_computes (unaryNatWord G.f) (unaryNatWord G.m))
  have hPaid := compose_poly_machines_computes _ _ _ _ _ hCounts
    (take_frame_payload_computes (unaryNatWord G.f) (unaryNatWord G.m))
  cases paid
  · have hStart : (mapWordMachine (fun _ => []) []).computes (graphWord G) (unaryNatWord 0) :=
      constant_word_machine_computes (graphWord G) []
    exact pair_output_machine_computes _ _ _ _ _
      (compose_poly_machines_computes _ _ _ _ _ (frame_machine_retains_input _ _ _ hStart)
        (swap_frame_machine_computes _ _)) hFree
  · exact pair_output_machine_computes _ _ _ _ _
      (compose_poly_machines_computes _ _ _ _ _ (frame_machine_retains_input _ _ _ hFree)
        (swap_frame_machine_computes _ _)) hPaid

private def physicalArcOrder (G : Instance) : List (Arc G) :=
  listBothOrientations (originalSlackEdgeOrder G)

private def physicalArcBatchWord (G : Instance) : Word :=
  wordBatch ((physicalArcOrder G).map (physicalArcDescriptorWord G))

private noncomputable def physicalArcBatchMachine : PolyMachine :=
  let entries := fun paid => composePolyMachines (graphEdgeRangeMachine paid) (physicalArcRangeMachine paid)
  concatenateOutputsMachine (entries false) (entries true)

/-- Read and orient every free edge and every paid link from the graph word. -/
private theorem physical_arc_batch_machine_computes (G : Instance) :
    physicalArcBatchMachine.computes (graphWord G) (physicalArcBatchWord G) := by
  have hFree := compose_poly_machines_computes _ _ _ _ _ (graph_edge_range_machine_computes G false)
    (physical_arc_range_machine_computes G false 0 G.f Sum.inl (fun _ => Nat.zero_add _) (fun _ => rfl))
  have hPaid := compose_poly_machines_computes _ _ _ _ _ (graph_edge_range_machine_computes G true)
    (physical_arc_range_machine_computes G true G.f G.m Sum.inr (fun _ => rfl) (fun _ => rfl))
  have h := concatenate_outputs_machine_computes hFree hPaid
  simpa only [physicalArcBatchMachine, physicalArcBatchWord, physicalArcOrder, originalSlackEdgeOrder,
    listBothOrientations, wordBatch, List.flatMap_append, List.map_append] using h

private noncomputable def physicalArcOperandFieldsMachine : PolyMachine :=
  let descriptor := keepFrameContextMachine
  let pair := takeFramePayloadMachine
  let details := composePolyMachines descriptor takeFramePayloadMachine
  let ends := composePolyMachines details keepFrameContextMachine
  let tail := composePolyMachines ends takeEncodedNatMachine
  let head := composePolyMachines ends encodedEdgeHeadMachine
  let outside := composePolyMachines pair (composePolyMachines keepFrameContextMachine encodedEdgeHeadMachine)
  let nominal := composePolyMachines details takeFramePayloadMachine
  let capacity := composePolyMachines (pairOutputMachine head (pairOutputMachine outside nominal)) rootedCapacityAddressMachine
  let base := composePolyMachines pair takeFramePayloadMachine
  let ordinal := composePolyMachines descriptor keepFrameContextMachine
  let address := composePolyMachines (pairOutputMachine base ordinal) flowOperandAddressMachine
  pairOutputMachine tail (pairOutputMachine head (pairOutputMachine address capacity))

private theorem physical_arc_operand_fields_machine_computes (G : Instance) (z s : Fin G.n) (arc : Arc G) :
    physicalArcOperandFieldsMachine.computes
      (slackContextWord (physicalArcDescriptorWord G arc) (pairFlowBaseWord G.n G.f G.m z.val s.val))
      (slackArcOperandFieldsWord G z s (.inl arc)) := by
  let ends := G.arcEnds arc
  let edge := encodeEdgeWord (ends.1.val, ends.2.val)
  let nominal := natWord (unrootedPhysicalCapacityAddress arc.1)
  let ordinal := unaryNatWord (slackFlowArcOffset (.inl arc))
  let details := slackContextWord edge nominal
  let descriptor := slackContextWord ordinal details
  let coordinates := encodeEdgeWord (z.val, s.val)
  let base := unaryNatWord (slackPairFlowBase G.n G.f G.m z.val s.val)
  let pair := slackContextWord coordinates base
  have hDesc := keep_frame_context_machine_computes descriptor pair
  have hPair := take_frame_payload_computes descriptor pair
  have hDetails := compose_poly_machines_computes _ _ _ _ _ hDesc
    (take_frame_payload_computes ordinal details)
  have hEnds := compose_poly_machines_computes _ _ _ _ _ hDetails
    (keep_frame_context_machine_computes edge nominal)
  have hFirst := take_encoded_nat_machine_computes ends.1.val (natWord ends.2.val)
  have hSecond := encoded_edge_head_machine_computes ends.1.val ends.2.val []
  rw [List.append_nil] at hSecond
  have hTail := compose_poly_machines_computes _ _ _ _ _ hEnds hFirst
  have hHead := compose_poly_machines_computes _ _ _ _ _ hEnds hSecond
  have hS := encoded_edge_head_machine_computes z.val s.val []
  rw [List.append_nil] at hS
  have hOutside := compose_poly_machines_computes _ _ _ _ _ hPair
    (compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes coordinates base) hS)
  have hNominal := compose_poly_machines_computes _ _ _ _ _ hDetails
    (take_frame_payload_computes edge nominal)
  have hCapacity := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hHead (pair_output_machine_computes _ _ _ _ _ hOutside hNominal))
    (rooted_capacity_address_machine_computes ends.2.val s.val (unrootedPhysicalCapacityAddress arc.1))
  have hIndex : (if ends.2.val = s.val then 0 else unrootedPhysicalCapacityAddress arc.1) =
      slackOperandOffset (slackCapacityReference G s (.inl arc)) := by
    by_cases hEq : ends.2 = s
    · simp only [hEq, ite_true, slackCapacityReference, ← show ends = G.arcEnds arc from rfl,
        slackOperandOffset]
    · have hVal : ends.2.val ≠ s.val := fun h => hEq (Fin.ext h)
      simp only [hVal, ite_false, slackCapacityReference, ← show ends = G.arcEnds arc from rfl, hEq]
      cases arc.1 <;> rfl
  rw [hIndex] at hCapacity
  have hOrdinal := compose_poly_machines_computes _ _ _ _ _ hDesc
    (keep_frame_context_machine_computes ordinal details)
  have hBase := compose_poly_machines_computes _ _ _ _ _ hPair (take_frame_payload_computes coordinates base)
  have hAddress := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hBase hOrdinal) (flow_operand_address_machine_computes G z s (.inl arc))
  have h := pair_output_machine_computes _ _ _ _ _ hTail (pair_output_machine_computes _ _ _ _ _ hHead
    (pair_output_machine_computes _ _ _ _ _ hAddress hCapacity))
  simpa only [physicalArcOperandFieldsMachine, physicalArcDescriptorWord, slackArcOperandFieldsWord, arcOperandFieldsWord,
    slackNetworkTail, slackNetworkHead, Sum.elim_inl, pairFlowBaseWord, descriptor, details, ordinal, edge, nominal,
    ends, pair, base, coordinates] using h

private def potentialArcDescriptorWord (G : Instance) (p : Fin G.n × Bool) : Word :=
  slackContextWord (unaryNatWord (slackFlowArcOffset (.inr p)))
    (slackContextWord (natWord p.1.val)
      (slackContextWord [p.2] (natWord (slackOperandOffset (.column (.inl p))))))

private noncomputable def potentialArcDescriptorMachine (negative : Bool) : PolyMachine :=
  let rank := composePolyMachines unaryLookupEntriesMachine unaryLengthMachine
  let counts := composePolyMachines dropUnaryHeaderMachine takeFramePayloadMachine
  let free := composePolyMachines counts keepFrameContextMachine
  let paid := composePolyMachines counts takeFramePayloadMachine
  let edges := unarySumMachine free paid
  let sign := mapWordMachine (fun _ => []) (unaryNatWord negative.toNat)
  let localOffset := unarySumMachine (unarySumMachine rank rank) sign
  let ordinal := unarySumMachine (unarySumMachine edges edges) localOffset
  let column := unarySumMachine (unarySumMachine paid localOffset) (mapWordMachine (fun _ => []) (unaryNatWord 2))
  pairOutputMachine ordinal (pairOutputMachine (composePolyMachines rank countFlagsMachine)
    (pairOutputMachine (mapWordMachine (fun _ => []) [negative]) (composePolyMachines column countFlagsMachine)))

private theorem potential_arc_descriptor_machine_computes (G : Instance) (v : Fin G.n) (negative : Bool) :
    (potentialArcDescriptorMachine negative).computes
      (shoreSelectorIndex v.val ++ slackUnaryDimensionsWord G.n G.f G.m)
      (potentialArcDescriptorWord G (v, negative)) := by
  let dims := slackUnaryDimensionsWord G.n G.f G.m
  let input := shoreSelectorIndex v.val ++ dims
  let counts := slackContextWord (unaryNatWord G.f) (unaryNatWord G.m)
  have hLength := unary_length_machine_computes (List.replicate v.val false)
  rw [List.length_replicate] at hLength
  have hRank := compose_poly_machines_computes _ _ _ _ _
    (unary_lookup_entries_machine_computes v.val dims) hLength
  have hCounts := compose_poly_machines_computes _ _ _ _ _
    (drop_unary_header_machine_computes v.val dims) (take_frame_payload_computes (unaryNatWord G.n) counts)
  have hFree := compose_poly_machines_computes _ _ _ _ _ hCounts
    (keep_frame_context_machine_computes (unaryNatWord G.f) (unaryNatWord G.m))
  have hPaid := compose_poly_machines_computes _ _ _ _ _ hCounts
    (take_frame_payload_computes (unaryNatWord G.f) (unaryNatWord G.m))
  have hEdges := unary_sum_machine_computes hFree hPaid
  have hLocal := unary_sum_machine_computes (unary_sum_machine_computes hRank hRank)
    (constant_word_machine_computes input (unaryNatWord negative.toNat))
  rw [← two_mul v.val] at hLocal
  have hOrdinal := unary_sum_machine_computes (unary_sum_machine_computes hEdges hEdges) hLocal
  rw [← two_mul (G.f + G.m)] at hOrdinal
  have hColumn := unary_sum_machine_computes (unary_sum_machine_computes hPaid hLocal)
    (constant_word_machine_computes input (unaryNatWord 2))
  have hVertex := compose_poly_machines_computes _ _ _ _ _ hRank (count_unary_nat_word_machine_computes v.val)
  have hCapacity := compose_poly_machines_computes _ _ _ _ _ hColumn (count_unary_nat_word_machine_computes _)
  have h := pair_output_machine_computes _ _ _ _ _ hOrdinal (pair_output_machine_computes _ _ _ _ _ hVertex
    (pair_output_machine_computes _ _ _ _ _ (constant_word_machine_computes input [negative]) hCapacity))
  simpa only [potentialArcDescriptorMachine, potentialArcDescriptorWord, slackFlowArcOffset, slackOperandOffset,
    slackLPColumnOffset] using h

private noncomputable def potentialArcDescriptorEntryMachine : PolyMachine :=
  concatenateOutputsMachine (composePolyMachines (potentialArcDescriptorMachine false) batchEntryMachine)
    (composePolyMachines (potentialArcDescriptorMachine true) batchEntryMachine)

private theorem potential_arc_descriptor_entry_machine_computes (G : Instance) (v : Fin G.n) :
    potentialArcDescriptorEntryMachine.computes (shoreSelectorIndex v.val ++ slackUnaryDimensionsWord G.n G.f G.m)
      (wordBatch [potentialArcDescriptorWord G (v, false), potentialArcDescriptorWord G (v, true)]) := by
  have h := concatenate_outputs_machine_computes
    (compose_poly_machines_computes _ _ _ _ _ (potential_arc_descriptor_machine_computes G v false)
      (batch_entry_machine_computes _))
    (compose_poly_machines_computes _ _ _ _ _ (potential_arc_descriptor_machine_computes G v true)
      (batch_entry_machine_computes _))
  simpa only [potentialArcDescriptorEntryMachine, wordBatch, List.flatMap_cons, List.flatMap_nil, List.append_nil] using h

private def potentialArcOrder (G : Instance) : List (Fin G.n × Bool) :=
  listBothOrientations (List.finRange G.n)

private def potentialArcBatchWord (G : Instance) : Word :=
  wordBatch ((potentialArcOrder G).map (potentialArcDescriptorWord G))

private noncomputable def potentialArcBatchMachine : PolyMachine :=
  let ranks := composePolyMachines keepFrameContextMachine insideIndexMachine
  let jobs := composePolyMachines (framePolyMachine ranks false) sharedBatchMachine
  composePolyMachines (composePolyMachines graphUnaryDimensionsMachine jobs)
    (batchMachine potentialArcDescriptorEntryMachine)

/-- The potential arcs follow the physical arcs and use the two LP columns per vertex. -/
private theorem potential_arc_batch_machine_computes (G : Instance) :
    potentialArcBatchMachine.computes (graphWord G) (potentialArcBatchWord G) := by
  let dims := slackUnaryDimensionsWord G.n G.f G.m
  let indices := List.finRange G.n
  let ranks := indices.map fun v => shoreSelectorIndex v.val
  let input (v : Fin G.n) := shoreSelectorIndex v.val ++ dims
  let output (v : Fin G.n) := wordBatch [potentialArcDescriptorWord G (v, false), potentialArcDescriptorWord G (v, true)]
  have hVal : indices.map Fin.val = List.range G.n := by
    apply List.ext_getElem
    · simp only [indices, List.length_map, List.length_finRange, List.length_range]
    · intro i hi hj
      simp only [indices, List.getElem_map, List.getElem_finRange, List.getElem_range]
      rfl
  have hRanks := inside_index_machine_computes (List.replicate G.n true)
  rw [inside_index_words_true_ticks, ← List.range_eq_range', ← hVal, List.map_map] at hRanks
  have hIndices := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord G.f) (unaryNatWord G.m))) hRanks
  have hShare : sharedBatchMachine.computes (slackContextWord dims (wordBatch ranks)) (wordBatch (indices.map input)) := by
    simpa only [ranks, input, sharedBatchWord, List.map_map, Function.comp_def] using
      shared_batch_machine_computes dims ranks
  have hEntries := batch_machine_on_entries potentialArcDescriptorEntryMachine indices input output (fun v _ =>
    potential_arc_descriptor_entry_machine_computes G v)
  have hOutput : indices.flatMap output = potentialArcBatchWord G := by
    simp only [potentialArcBatchWord, potentialArcOrder, indices, wordBatch, output, listBothOrientations,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_flatMap, List.map_cons, List.map_nil,
      List.flatMap_assoc]
  rw [hOutput] at hEntries
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (graph_unary_dimensions_machine_computes G)
      (compose_poly_machines_computes _ _ _ _ _ (frame_machine_retains_input _ dims (wordBatch ranks) hIndices) hShare))
    hEntries

private noncomputable def potentialArcOperandFieldsMachine : PolyMachine :=
  let details := composePolyMachines keepFrameContextMachine takeFramePayloadMachine
  let vertex := composePolyMachines details keepFrameContextMachine
  let tests := composePolyMachines details takeFramePayloadMachine
  let sign := composePolyMachines tests keepFrameContextMachine
  let capacity := composePolyMachines tests takeFramePayloadMachine
  let coordinates := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let inside := composePolyMachines coordinates takeEncodedNatMachine
  let outside := composePolyMachines coordinates encodedEdgeHeadMachine
  let tail := composePolyMachines (pairOutputMachine sign (pairOutputMachine outside vertex)) selectFramedWordMachine
  let head := composePolyMachines (pairOutputMachine sign (pairOutputMachine vertex inside)) selectFramedWordMachine
  let ordinal := composePolyMachines keepFrameContextMachine keepFrameContextMachine
  let base := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let address := composePolyMachines (pairOutputMachine base ordinal) flowOperandAddressMachine
  pairOutputMachine tail (pairOutputMachine head (pairOutputMachine address capacity))

private theorem potential_arc_operand_fields_machine_computes (G : Instance) (z s : Fin G.n) (p : Fin G.n × Bool) :
    potentialArcOperandFieldsMachine.computes
      (slackContextWord (potentialArcDescriptorWord G p) (pairFlowBaseWord G.n G.f G.m z.val s.val))
      (slackArcOperandFieldsWord G z s (.inr p)) := by
  let ordinal := unaryNatWord (slackFlowArcOffset (.inr p))
  let vertex := natWord p.1.val
  let capacity := natWord (slackOperandOffset (.column (.inl p)))
  let tests := slackContextWord [p.2] capacity
  let details := slackContextWord vertex tests
  let descriptor := slackContextWord ordinal details
  let coordinates := encodeEdgeWord (z.val, s.val)
  let base := unaryNatWord (slackPairFlowBase G.n G.f G.m z.val s.val)
  let pair := slackContextWord coordinates base
  have hDesc := keep_frame_context_machine_computes descriptor pair
  have hPair := take_frame_payload_computes descriptor pair
  have hDetails := compose_poly_machines_computes _ _ _ _ _ hDesc (take_frame_payload_computes ordinal details)
  have hVertex := compose_poly_machines_computes _ _ _ _ _ hDetails (keep_frame_context_machine_computes vertex tests)
  have hTests := compose_poly_machines_computes _ _ _ _ _ hDetails (take_frame_payload_computes vertex tests)
  have hSign := compose_poly_machines_computes _ _ _ _ _ hTests (keep_frame_context_machine_computes [p.2] capacity)
  have hCapacity := compose_poly_machines_computes _ _ _ _ _ hTests (take_frame_payload_computes [p.2] capacity)
  have hCoordinates := compose_poly_machines_computes _ _ _ _ _ hPair (keep_frame_context_machine_computes coordinates base)
  have hInside := compose_poly_machines_computes _ _ _ _ _ hCoordinates
    (take_encoded_nat_machine_computes z.val (natWord s.val))
  have hS := encoded_edge_head_machine_computes z.val s.val []
  rw [List.append_nil] at hS
  have hOutside := compose_poly_machines_computes _ _ _ _ _ hCoordinates hS
  have hTail := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hSign (pair_output_machine_computes _ _ _ _ _ hOutside hVertex))
    (select_framed_word_machine_computes p.2 (natWord s.val) vertex)
  have hHead := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hSign (pair_output_machine_computes _ _ _ _ _ hVertex hInside))
    (select_framed_word_machine_computes p.2 vertex (natWord z.val))
  have hOrdinal := compose_poly_machines_computes _ _ _ _ _ hDesc (keep_frame_context_machine_computes ordinal details)
  have hBase := compose_poly_machines_computes _ _ _ _ _ hPair (take_frame_payload_computes coordinates base)
  have hAddress := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hBase hOrdinal) (flow_operand_address_machine_computes G z s (.inr p))
  have h := pair_output_machine_computes _ _ _ _ _ hTail (pair_output_machine_computes _ _ _ _ _ hHead
    (pair_output_machine_computes _ _ _ _ _ hAddress hCapacity))
  simpa only [potentialArcOperandFieldsMachine, potentialArcDescriptorWord, slackArcOperandFieldsWord, arcOperandFieldsWord,
    slackNetworkTail, slackNetworkHead, slackCapacityReference, Sum.elim_inr, apply_ite, vertex, capacity,
    pairFlowBaseWord, descriptor, details, ordinal, tests, pair, base, coordinates] using h

private noncomputable def prefixFramedBatchMachine : PolyMachine :=
  composePolyMachines (mapFrameContextMachine batchEntryMachine) prefixBatchMachine

private theorem prefix_framed_batch_machine_computes (context : Word) (entries : List Word) :
    prefixFramedBatchMachine.computes (slackContextWord context (wordBatch entries))
      (wordBatch (entries.map fun entry => slackContextWord context entry)) := by
  have h := compose_poly_machines_computes _ _ _ _ _
    (map_frame_context_computes batchEntryMachine context (wordBatch entries) (batchEntryWord context)
      (batch_entry_machine_computes context)) (prefix_batch_machine_computes (batchEntryWord context) entries)
  simpa only [prefixFramedBatchMachine, batchEntryWord, slackContextWord, List.append_assoc, List.cons_append] using h

private def arcQueryListsWord (G : Instance) (z s : Fin G.n) (arcs : List (SlackNetworkArc G)) : Word :=
  let residuals := listBothOrientations arcs
  slackContextWord (wordBatch (residuals.map (slackFlowOperandQueryPrefix G z s)))
    (endpointQueriesWord (residualHeadQueries residuals (slackNetworkTail G s) (slackNetworkHead G z)))

private noncomputable def arcQueryListsMachine (prepare : PolyMachine) : PolyMachine :=
  let fields := composePolyMachines swapFrameMachine prepare
  let queries := batchMachine (composePolyMachines fields arcResidualPrefixesMachine)
  let heads := batchMachine (composePolyMachines fields arcResidualHeadsMachine)
  composePolyMachines prefixFramedBatchMachine (pairOutputMachine queries heads)

private theorem arc_query_lists_machine_computes {A : Type*} (G : Instance) (z s : Fin G.n)
    (arcs : List A) (word : A → Word) (arc : A → SlackNetworkArc G) (prepare : PolyMachine)
    (hPrepare : ∀ a ∈ arcs, prepare.computes (slackContextWord (word a) (pairFlowBaseWord G.n G.f G.m z.val s.val))
      (slackArcOperandFieldsWord G z s (arc a))) :
    (arcQueryListsMachine prepare).computes
      (slackContextWord (pairFlowBaseWord G.n G.f G.m z.val s.val) (wordBatch (arcs.map word)))
      (arcQueryListsWord G z s (arcs.map arc)) := by
  let pair := pairFlowBaseWord G.n G.f G.m z.val s.val
  let input (a : A) := slackContextWord pair (word a)
  let queries (a : A) := wordBatch [slackFlowOperandQueryPrefix G z s (arc a, false),
    slackFlowOperandQueryPrefix G z s (arc a, true)]
  let heads (a : A) := endpointQueriesWord (residualHeadQueries [(arc a, false), (arc a, true)]
    (slackNetworkTail G s) (slackNetworkHead G z))
  let fields := composePolyMachines swapFrameMachine prepare
  have hFields (a : A) (ha : a ∈ arcs) : fields.computes (input a) (slackArcOperandFieldsWord G z s (arc a)) :=
    compose_poly_machines_computes _ _ _ _ _ (swap_frame_machine_computes pair (word a)) (hPrepare a ha)
  have hQueries := batch_machine_on_entries (composePolyMachines fields arcResidualPrefixesMachine)
    arcs input queries (fun a ha => compose_poly_machines_computes _ _ _ _ _ (hFields a ha)
      (slack_arc_residual_prefixes_machine_computes G z s (arc a)))
  have hHeads := batch_machine_on_entries (composePolyMachines fields arcResidualHeadsMachine)
    arcs input heads (fun a ha => compose_poly_machines_computes _ _ _ _ _ (hFields a ha)
      (slack_arc_residual_heads_machine_computes G z s (arc a)))
  have hShare : prefixFramedBatchMachine.computes (slackContextWord pair (wordBatch (arcs.map word)))
      (wordBatch (arcs.map input)) := by
    simpa only [input, List.map_map, Function.comp_def] using prefix_framed_batch_machine_computes pair (arcs.map word)
  have hQueriesWord : arcs.flatMap queries =
      wordBatch ((listBothOrientations (arcs.map arc)).map (slackFlowOperandQueryPrefix G z s)) := by
    simp only [queries, listBothOrientations, wordBatch, List.map_flatMap, List.flatMap_assoc, List.flatMap_map,
      List.map_cons, List.map_nil]
  have hHeadsWord : arcs.flatMap heads =
      endpointQueriesWord (residualHeadQueries (listBothOrientations (arcs.map arc)) (slackNetworkTail G s) (slackNetworkHead G z)) := by
    simp only [heads, listBothOrientations, wordBatch, residualHeadQueries, endpointQueriesWord,
      List.map_flatMap, List.flatMap_assoc, List.flatMap_map, List.map_cons, List.map_nil]
  rw [hQueriesWord] at hQueries
  rw [hHeadsWord] at hHeads
  exact compose_poly_machines_computes _ _ _ _ _ hShare (pair_output_machine_computes _ _ _ _ _ hQueries hHeads)

private noncomputable def mergeArcQueryListsMachine : PolyMachine :=
  let left := keepFrameContextMachine
  let right := takeFramePayloadMachine
  let queries := concatenateOutputsMachine (composePolyMachines left keepFrameContextMachine)
    (composePolyMachines right keepFrameContextMachine)
  let heads := concatenateOutputsMachine (composePolyMachines left takeFramePayloadMachine)
    (composePolyMachines right takeFramePayloadMachine)
  pairOutputMachine queries heads

private theorem merge_arc_query_lists_machine_computes (G : Instance) (z s : Fin G.n)
    (a b : List (SlackNetworkArc G)) :
    mergeArcQueryListsMachine.computes (slackContextWord (arcQueryListsWord G z s a) (arcQueryListsWord G z s b))
      (arcQueryListsWord G z s (a ++ b)) := by
  let queries (arcs : List (SlackNetworkArc G)) := wordBatch ((listBothOrientations arcs).map (slackFlowOperandQueryPrefix G z s))
  let heads (arcs : List (SlackNetworkArc G)) := endpointQueriesWord
    (residualHeadQueries (listBothOrientations arcs) (slackNetworkTail G s) (slackNetworkHead G z))
  have hLeft := keep_frame_context_machine_computes (slackContextWord (queries a) (heads a))
    (slackContextWord (queries b) (heads b))
  have hRight := take_frame_payload_computes (slackContextWord (queries a) (heads a))
    (slackContextWord (queries b) (heads b))
  have hQueries := concatenate_outputs_machine_computes
    (compose_poly_machines_computes _ _ _ _ _ hLeft (keep_frame_context_machine_computes (queries a) (heads a)))
    (compose_poly_machines_computes _ _ _ _ _ hRight (keep_frame_context_machine_computes (queries b) (heads b)))
  have hHeads := concatenate_outputs_machine_computes
    (compose_poly_machines_computes _ _ _ _ _ hLeft (take_frame_payload_computes (queries a) (heads a)))
    (compose_poly_machines_computes _ _ _ _ _ hRight (take_frame_payload_computes (queries b) (heads b)))
  have h := pair_output_machine_computes _ _ _ _ _ hQueries hHeads
  simpa only [mergeArcQueryListsMachine, arcQueryListsWord, queries, heads, wordBatch, endpointQueriesWord,
    residualHeadQueries, listBothOrientations, List.flatMap_append, List.map_append] using h

private def graphArcDescriptorWord (G : Instance) : Word :=
  slackContextWord (physicalArcBatchWord G) (potentialArcBatchWord G)

private noncomputable def graphArcDescriptorMachine : PolyMachine :=
  pairOutputMachine physicalArcBatchMachine potentialArcBatchMachine

private theorem graph_arc_descriptor_machine_computes (G : Instance) :
    graphArcDescriptorMachine.computes (graphWord G) (graphArcDescriptorWord G) :=
  pair_output_machine_computes _ _ _ _ _ (physical_arc_batch_machine_computes G) (potential_arc_batch_machine_computes G)

private noncomputable def pairArcQueryListsMachine : PolyMachine :=
  let physical := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let potential := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let physQueries := composePolyMachines (pairOutputMachine keepFrameContextMachine physical)
    (arcQueryListsMachine physicalArcOperandFieldsMachine)
  let potQueries := composePolyMachines (pairOutputMachine keepFrameContextMachine potential)
    (arcQueryListsMachine potentialArcOperandFieldsMachine)
  composePolyMachines (pairOutputMachine physQueries potQueries) mergeArcQueryListsMachine

private theorem pair_arc_query_lists_machine_computes (G : Instance) (z s : Fin G.n) :
    pairArcQueryListsMachine.computes (slackContextWord (pairFlowBaseWord G.n G.f G.m z.val s.val) (graphArcDescriptorWord G))
      (arcQueryListsWord G z s (slackFlowArcOrder G)) := by
  let pair := pairFlowBaseWord G.n G.f G.m z.val s.val
  let phys := physicalArcOrder G
  let pot := potentialArcOrder G
  have hPair := keep_frame_context_machine_computes pair (graphArcDescriptorWord G)
  have hDesc := take_frame_payload_computes pair (graphArcDescriptorWord G)
  have hPhys := compose_poly_machines_computes _ _ _ _ _ hDesc
    (keep_frame_context_machine_computes (physicalArcBatchWord G) (potentialArcBatchWord G))
  have hPot := compose_poly_machines_computes _ _ _ _ _ hDesc
    (take_frame_payload_computes (physicalArcBatchWord G) (potentialArcBatchWord G))
  have hPhysQueries := arc_query_lists_machine_computes G z s phys (physicalArcDescriptorWord G) Sum.inl
    physicalArcOperandFieldsMachine (fun a _ => physical_arc_operand_fields_machine_computes G z s a)
  have hPotQueries := arc_query_lists_machine_computes G z s pot (potentialArcDescriptorWord G) Sum.inr
    potentialArcOperandFieldsMachine (fun p _ => potential_arc_operand_fields_machine_computes G z s p)
  have hLists := pair_output_machine_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hPair hPhys) hPhysQueries)
    (compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hPair hPot) hPotQueries)
  have hMerge := merge_arc_query_lists_machine_computes G z s (phys.map Sum.inl) (pot.map Sum.inr)
  have hOrder : phys.map Sum.inl ++ pot.map Sum.inr = slackFlowArcOrder G := (slack_flow_arc_order_eq G).symm
  rw [hOrder] at hMerge
  exact compose_poly_machines_computes _ _ _ _ _ hLists hMerge

private noncomputable def pairSeedMachine : PolyMachine :=
  let sizing := composePolyMachines keepFrameContextMachine keepFrameContextMachine
  let pair := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let inside := composePolyMachines pair takeEncodedNatMachine
  let query := composePolyMachines inside (addWordPrefixMachine (batchEntryWord [true]))
  composePolyMachines (concatenateOutputsMachine query sizing) binaryEndpointMaskMachine

private theorem pair_seed_machine_computes (G : Instance) (Z : Shore G) (z s : Fin G.n) :
    pairSeedMachine.computes
      (slackContextWord (slackContextWord (shoreWord Z) (graphArcDescriptorWord G)) (pairFlowBaseWord G.n G.f G.m z.val s.val))
      (vertexMask {z}) := by
  let sizing := shoreWord Z
  let context := slackContextWord sizing (graphArcDescriptorWord G)
  let coordinates := encodeEdgeWord (z.val, s.val)
  let base := unaryNatWord (slackPairFlowBase G.n G.f G.m z.val s.val)
  let pair := slackContextWord coordinates base
  have hSizing := compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes context pair)
    (keep_frame_context_machine_computes sizing (graphArcDescriptorWord G))
  have hPair := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes context pair)
    (keep_frame_context_machine_computes coordinates base)
  have hInside := compose_poly_machines_computes _ _ _ _ _ hPair (take_encoded_nat_machine_computes z.val (natWord s.val))
  have hQuery := compose_poly_machines_computes _ _ _ _ _ hInside
    (add_word_prefix_machine_computes (batchEntryWord [true]) (natWord z.val))
  have hLength : sizing.length = G.n := List.length_ofFn
  have hMask := binary_endpoint_mask_machine_computes sizing hLength true z
  simp only [binaryEndpointQueryWord, endpointShore, ite_true] at hMask
  exact compose_poly_machines_computes _ _ _ _ _ (concatenate_outputs_machine_computes hQuery hSizing) hMask

private noncomputable def pairOperandJobEntryMachine : PolyMachine :=
  let descriptors := composePolyMachines keepFrameContextMachine takeFramePayloadMachine
  let lists := composePolyMachines (pairOutputMachine takeFramePayloadMachine descriptors) pairArcQueryListsMachine
  let queries := composePolyMachines lists keepFrameContextMachine
  let heads := composePolyMachines lists (composePolyMachines takeFramePayloadMachine batchEntryMachine)
  composePolyMachines (pairOutputMachine pairSeedMachine (pairOutputMachine queries heads)) batchEntryMachine

/-- Emit the exact job consumed by the residual operand lookup machine. -/
private theorem pair_operand_job_entry_machine_computes (G : Instance) (Z : Shore G) (z s : Fin G.n) :
    pairOperandJobEntryMachine.computes
      (slackContextWord (slackContextWord (shoreWord Z) (graphArcDescriptorWord G)) (pairFlowBaseWord G.n G.f G.m z.val s.val))
      (batchEntryWord (slackOperandJobPrefix G z s)) := by
  let context := slackContextWord (shoreWord Z) (graphArcDescriptorWord G)
  let pair := pairFlowBaseWord G.n G.f G.m z.val s.val
  let arcs := slackResidualArcOrder G
  let queries := wordBatch (arcs.map (slackFlowOperandQueryPrefix G z s))
  let heads := endpointQueriesWord (residualHeadQueries arcs (slackNetworkTail G s) (slackNetworkHead G z))
  have hPair := take_frame_payload_computes context pair
  have hDesc := compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes context pair)
    (take_frame_payload_computes (shoreWord Z) (graphArcDescriptorWord G))
  have hLists := pair_arc_query_lists_machine_computes G z s
  have hOrder : listBothOrientations (slackFlowArcOrder G) = arcs := by
    rw [slack_flow_arc_order_eq G]
    rfl
  simp only [arcQueryListsWord, hOrder] at hLists
  have h := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hPair hDesc) hLists
  have hQueries := compose_poly_machines_computes _ _ _ _ _ h (keep_frame_context_machine_computes queries heads)
  have hHeads := compose_poly_machines_computes _ _ _ _ _ h
    (compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes queries heads) (batch_entry_machine_computes heads))
  have hFields := pair_output_machine_computes _ _ _ _ _ (pair_seed_machine_computes G Z z s)
    (pair_output_machine_computes _ _ _ _ _ hQueries hHeads)
  have hWord := operand_job_prefix_append (vertexMask {z}) queries heads []
  rw [List.append_nil] at hWord
  have hPrefix : slackOperandJobPrefix G z s = slackContextWord (vertexMask {z})
      (slackContextWord queries (batchEntryWord heads)) := by
    simpa only [slackOperandJobPrefix, queries, heads, arcs, batchEntryWord, slackContextWord, List.append_nil] using hWord
  rw [← hPrefix] at hFields
  exact compose_poly_machines_computes _ _ _ _ _ hFields (batch_entry_machine_computes _)

private noncomputable def slackRecoveryJobPrefixesMachine : PolyMachine :=
  let graph := composePolyMachines keepFrameContextMachine slackInputGraphMachine
  let desc := composePolyMachines graph graphArcDescriptorMachine
  let metadata := composePolyMachines slackRecoveryFlowOffsetsMachine keepFrameContextMachine
  let target := composePolyMachines metadata takeFramePayloadMachine
  let sizing := composePolyMachines target keepFrameContextMachine
  let bases := composePolyMachines target takeFramePayloadMachine
  let jobs := composePolyMachines (pairOutputMachine (pairOutputMachine sizing desc) bases) prefixFramedBatchMachine
  composePolyMachines jobs (batchMachine pairOperandJobEntryMachine)

private theorem slack_recovery_job_prefixes_machine_computes (G : Instance) (x : Point G) (Z : Shore G) (body : Word) :
    slackRecoveryJobPrefixesMachine.computes (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) body)
      (wordBatch ((slackFlowShorePairs Z).map fun p => slackOperandJobPrefix G p.1 p.2)) := by
  let wire := graphWord G ++ pointWord x ++ shoreWord Z
  let graph := slackGraphMetadataWord G
  let sizing := shoreWord Z
  let descriptors := graphArcDescriptorWord G
  let bases := slackPairFlowBasesWord G Z
  let target := slackContextWord sizing bases
  let context := slackContextWord sizing descriptors
  let pairs := slackFlowShorePairs Z
  let base (p : Fin G.n × Fin G.n) := pairFlowBaseWord G.n G.f G.m p.1.val p.2.val
  let output (p : Fin G.n × Fin G.n) := batchEntryWord (slackOperandJobPrefix G p.1 p.2)
  have hGraph := slack_input_graph_machine_computes G (pointWord x ++ shoreWord Z)
  rw [← List.append_assoc] at hGraph
  have hDesc := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes wire body) hGraph)
    (graph_arc_descriptor_machine_computes G)
  have hMetadata := compose_poly_machines_computes _ _ _ _ _ (slack_recovery_flow_offsets_machine_computes G x Z body)
    (keep_frame_context_machine_computes (slackContextWord graph target) (slackContextWord (pointWord x) body))
  have hTarget := compose_poly_machines_computes _ _ _ _ _ hMetadata (take_frame_payload_computes graph target)
  have hSizing := compose_poly_machines_computes _ _ _ _ _ hTarget (keep_frame_context_machine_computes sizing bases)
  have hBases := compose_poly_machines_computes _ _ _ _ _ hTarget (take_frame_payload_computes sizing bases)
  have hShare : prefixFramedBatchMachine.computes (slackContextWord context bases)
      (wordBatch (pairs.map fun p => slackContextWord context (base p))) := by
    simpa only [bases, slackPairFlowBasesWord, pairs, base, List.map_map, Function.comp_def] using
      prefix_framed_batch_machine_computes context (pairs.map base)
  have hJobs := batch_machine_on_entries pairOperandJobEntryMachine pairs (fun p => slackContextWord context (base p)) output
    (fun p _ => pair_operand_job_entry_machine_computes G Z p.1 p.2)
  have hOut : pairs.flatMap output = wordBatch (pairs.map fun p => slackOperandJobPrefix G p.1 p.2) := by
    simp only [output, wordBatch, List.flatMap_map]
  rw [hOut] at hJobs
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _
      (pair_output_machine_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hSizing hDesc) hBases) hShare) hJobs

private noncomputable def slackRecoveryOperandJobsMachine : PolyMachine :=
  let guideAndAssignment := composePolyMachines splitSlackRecoveryInputMachine takeFramePayloadMachine
  pairOutputMachine guideAndAssignment slackRecoveryJobPrefixesMachine

private theorem slack_recovery_operand_jobs_machine_computes (G : Instance) (x : Point G) (Z : Shore G)
    (X : SlackFlowColumn G → ℚ) :
    slackRecoveryOperandJobsMachine.computes
      (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) (slackLPAssignmentWord G X))
      (slackOperandJobsWord G x Z X) := by
  let assignment := slackLPAssignmentWord G X
  let context := slackContextWord (graphWord G) (shoreWord Z)
  let table := slackContextWord (pointWord x) assignment
  have hTable := compose_poly_machines_computes _ _ _ _ _ (split_slack_recovery_input_machine_computes G x Z assignment)
    (take_frame_payload_computes context table)
  exact pair_output_machine_computes _ _ _ _ _ hTable (slack_recovery_job_prefixes_machine_computes G x Z assignment)

private noncomputable def slackRecoveryComparisonBatchMachine : PolyMachine :=
  composePolyMachines slackRecoveryOperandJobsMachine slackOperandJobsMachine

/-- Recover all signed residual comparisons and endpoints directly from
the input graph, guide, target shore, and canonically serialized LP solution. -/
private theorem slack_recovery_comparison_batch_machine_computes (G : Instance) (x : Point G) (Z : Shore G)
    (values : List ℚ) (hWidth : values.length = (slackLPColumnOrder G).length) :
    slackRecoveryComparisonBatchMachine.computes
      (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) (values.flatMap ratWord))
      (slackFlowComparisonBatchWord G x Z (slackLPAssignmentFromList G values)) := by
  let X := slackLPAssignmentFromList G values
  have hWord : slackLPAssignmentWord G X = values.flatMap ratWord := by
    unfold slackLPAssignmentWord
    rw [← List.flatMap_map, slack_lp_ordered_map_from_assignment G values hWidth]
  have hJobs := slack_recovery_operand_jobs_machine_computes G x Z X
  rw [hWord] at hJobs
  exact compose_poly_machines_computes _ _ _ _ _ hJobs (slack_operand_jobs_machine_computes G x Z X)

/-- For canonical LP solutions, a machine for the potential and report header
suffices to finish the whole least-slack certificate. -/
private theorem slack_certificate_from_potential_encoder (header : PolyMachine)
    (valid : (G : Instance) → List ℚ → Prop)
    (hHeader : ∀ (G : Instance) (x : Point G) (Z : Shore G) (values : List ℚ),
      values.length = (slackLPColumnOrder G).length → valid G values →
      header.computes (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) (values.flatMap ratWord))
        (slackFlowReportContext G Z (slackPotentialFromAssignment G (slackLPAssignmentFromList G values)))) :
    ∃ finish : PolyMachine, ∀ (G : Instance) (x : Point G) (Z : Shore G) (values : List ℚ) (report : Word),
      values.length = (slackLPColumnOrder G).length → valid G values →
      slackCertificateFromLPWord G x Z (values.flatMap ratWord) = some report →
      finish.computes (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) (values.flatMap ratWord)) report := by
  obtain ⟨emit, hEmit⟩ := slack_flow_report_machine_exists
  let pack := pairOutputMachine header slackRecoveryComparisonBatchMachine
  let reach := composePolyMachines (composePolyMachines slackFlowComparisonBatchMachine residualReachabilityBatchBuilder)
    (batchMachine reachabilityMachine)
  refine ⟨composePolyMachines (composePolyMachines pack (framePolyMachine reach true)) emit, ?_⟩
  intro G x Z values report hWidth hValid hReport
  let X := slackLPAssignmentFromList G values
  let p := slackPotentialFromAssignment G X
  let D := slackFamilyFromLPAssignment G x Z X
  let context := slackFlowReportContext G Z p
  have hPacked := pair_output_machine_computes _ _ _ _ _ (hHeader G x Z values hWidth hValid)
    (slack_recovery_comparison_batch_machine_computes G x Z values hWidth)
  have hReach := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (slack_flow_comparison_batch_machine_computes G x Z X)
      (residual_reachability_batch_builder_computes G x Z X))
    (slack_flow_shore_batch_machine_computes G x Z X)
  have hFamily : readSlackFlowCutFamily Z (slackFlowShoreTableWord G x Z X) = some (D, []) := by
    simpa only [List.append_nil] using read_slack_flow_cut_family_prefix G x Z X []
  have hDecoded := read_slack_lp_assignment_prefix G values hWidth []
  rw [List.append_nil] at hDecoded
  simp only [slackCertificateFromLPWord, hDecoded, Option.bind_some, ite_true, Option.some.injEq] at hReport
  have hEmitReport := hEmit _ _ (render_slack_flow_report G Z p (slackFlowShoreTableWord G x Z X) D hFamily)
  rw [← hReport]
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hPacked (frame_machine_maps_payload reach context _ _ hReach)) hEmitReport

end BoundedWeights.ExactLP
