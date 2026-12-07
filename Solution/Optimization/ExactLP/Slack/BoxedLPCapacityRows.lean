module

public import Solution.Optimization.ExactLP.Slack.BoxedLPPairArcFields
public import Solution.Optimization.ExactLP.Slack.PotentialReport
import all Solution.Optimization.ExactLP.Slack.BoxedLPPairArcFields
import all Solution.Optimization.ExactLP.Slack.PotentialReport
import Solution.Optimization.ExactLP.Imports

/-! # Capacity rows for the ordered pair constraints of the boxed LP -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def slackColumnAddress {G : Instance} (c : SlackFlowColumn G) : ℕ :=
  slackOperandOffset (.column c)

private theorem slack_column_address_injective (G : Instance) : Function.Injective (@slackColumnAddress G) := by
  intro a b hab
  have he : slackLPColumnOffset a = slackLPColumnOffset b := by
    simp only [slackColumnAddress, slackOperandOffset] at hab
    omega
  have ha := slack_lp_column_get_some G a
  rw [he, slack_lp_column_get_some G b] at ha
  exact (Option.some.inj ha).symm

private def slackArcCapacityRow (G : Instance) (p : SlackFlowPair G) (a : SlackNetworkArc G) (upper : Bool) :
    BoxedSlackRow G := .inl (.inr (.inr (p, .inl (a, upper))))

private def addressCoefficient (column operand : ℕ) : ℚ := if column = operand then 1 else 0

private theorem address_coefficient_on_column (G : Instance) (column operand : SlackFlowColumn G) :
    addressCoefficient (slackColumnAddress column) (slackColumnAddress operand) =
      (Pi.single column 1 : SlackFlowColumn G → ℚ) operand := by
  by_cases h : column = operand
  · subst operand
    simp [addressCoefficient]
  · have hAddress : slackColumnAddress column ≠ slackColumnAddress operand :=
      fun eq => h (slack_column_address_injective G eq)
    rw [addressCoefficient, ite_eq_right hAddress, Pi.single_eq_of_ne (Ne.symm h)]

private theorem physical_capacity_offset_lt_column (G : Instance) (s : Fin G.n)
    (a : Arc G) (c : SlackFlowColumn G) :
    slackOperandOffset (slackCapacityReference G s (.inl a)) < slackColumnAddress c := by
  have hColumn : G.m + 2 ≤ slackColumnAddress c := by
    simp only [slackColumnAddress, slackOperandOffset]
    omega
  suffices hCapacity : slackOperandOffset (slackCapacityReference G s (.inl a)) < G.m + 2 from
    hCapacity.trans_le hColumn
  simp only [slackCapacityReference]
  split
  · simp only [slackOperandOffset]
    omega
  · cases h : a.1 with
    | inl e => simp only [slackOperandOffset]; omega
    | inr e =>
      simp only [slackOperandOffset]
      have := e.isLt
      omega

private theorem lower_capacity_matrix (G : Instance) (x : Point G) (p : SlackFlowPair G)
    (a : SlackNetworkArc G) (c : SlackFlowColumn G) :
    boxedSlackLPMatrix G x (slackArcCapacityRow G p a false) c =
      addressCoefficient (slackColumnAddress c) (slackColumnAddress (.inr (p.val, a))) := by
  rw [address_coefficient_on_column]
  rfl

private theorem upper_capacity_matrix (G : Instance) (x : Point G) (p : SlackFlowPair G)
    (a : SlackNetworkArc G) (c : SlackFlowColumn G) :
    boxedSlackLPMatrix G x (slackArcCapacityRow G p a true) c =
      addressCoefficient (slackColumnAddress c) (slackOperandOffset (slackCapacityReference G p.val.2 a)) -
        addressCoefficient (slackColumnAddress c) (slackColumnAddress (.inr (p.val, a))) := by
  rw [address_coefficient_on_column]
  cases a with
  | inl a =>
    have he := (physical_capacity_offset_lt_column G p.val.2 a c).ne.symm
    rw [addressCoefficient, ite_eq_right he, zero_sub]
    simp only [slackArcCapacityRow, boxedSlackLPMatrix, slackLPMatrix, slackLPRow, LinearMap.neg_apply,
      slackLPFlow, LinearMap.proj_apply]
  | inr v =>
    change (slackLPPrice G v.1 v.2 - slackLPFlow G p.val.1 p.val.2 (.inr v)) (Pi.single c 1) = _
    rw [show slackCapacityReference G p.val.2 (.inr v) = .column (.inl v) from rfl]
    change _ = addressCoefficient (slackColumnAddress c) (slackColumnAddress (.inl v)) - _
    rw [address_coefficient_on_column]
    rfl

private theorem upper_capacity_rhs (G : Instance) (x : Point G) (p : SlackFlowPair G) (a : SlackNetworkArc G) :
    boxedSlackLPRhs G x (slackArcCapacityRow G p a true) =
      -slackOperandValue x (fun _ => 0) (slackCapacityReference G p.val.2 a) := by
  rw [slack_capacity_reference_correct]
  cases a with
  | inl a => rfl
  | inr v =>
    obtain ⟨v, b⟩ := v
    change 0 = -(if b then 0 else (0 : ℚ))
    simp only [ite_self, neg_zero]

private noncomputable def columnAddressEntryMachine : PolyMachine :=
  let rank := composePolyMachines unaryLookupEntriesMachine unaryLengthMachine
  let offset := dropUnaryHeaderMachine
  composePolyMachines (unarySumMachine offset rank) (composePolyMachines countFlagsMachine batchEntryMachine)

private theorem column_address_entry_machine_computes (offset rank : ℕ) :
    columnAddressEntryMachine.computes (shoreSelectorIndex rank ++ unaryNatWord offset)
      (batchEntryWord (natWord (offset + rank))) := by
  let padding := unaryNatWord offset
  have hLength := unary_length_machine_computes (List.replicate rank false)
  rw [List.length_replicate] at hLength
  have hRank := compose_poly_machines_computes _ _ _ _ _
    (unary_lookup_entries_machine_computes rank padding) hLength
  have hOffset := drop_unary_header_machine_computes rank padding
  exact compose_poly_machines_computes _ _ _ _ _ (unary_sum_machine_computes hOffset hRank)
    (compose_poly_machines_computes _ _ _ _ _ (count_unary_nat_word_machine_computes (offset + rank))
      (batch_entry_machine_computes _))

private noncomputable def boxedLPColumnAddressesMachine : PolyMachine :=
  let paid := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let offset := unarySumMachine paid (mapWordMachine (fun _ => []) (unaryNatWord 2))
  let queries := composePolyMachines (pairOutputMachine offset slackLPColumnCountMachine) coordinateJobsMachine
  composePolyMachines queries (batchMachine columnAddressEntryMachine)

private def boxedLPColumnAddressesWord (G : Instance) : Word :=
  wordBatch ((slackLPColumnOrder G).map fun c => natWord (slackColumnAddress c))

private theorem boxed_lp_column_address_order (G : Instance) :
    (List.finRange (slackLPColumnOrder G).length).map (fun i => natWord (G.m + 2 + i.val)) =
      (slackLPColumnOrder G).map (fun c => natWord (slackColumnAddress c)) := by
  let cols := slackLPColumnOrder G
  let ranks := List.finRange cols.length
  have hColumns : ranks.map (fun i => cols[i.val]) = cols := by
    change (List.finRange cols.length).map (fun i => cols[i.val]) = cols
    rw [← List.ofFn_eq_map, List.ofFn_getElem]
  calc
    _ = (ranks.map (fun i => cols[i.val])).map (fun c => natWord (slackColumnAddress c)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      have hIndex : (slackLPColumnOrder G).idxOf cols[i.val] = i.val :=
        (slack_lp_column_order_nodup G).idxOf_getElem i.val i.isLt
      simp only [Function.comp_def, slackColumnAddress, slackOperandOffset, ← slack_lp_column_offset_eq, hIndex]
      congr 1
      omega
    _ = _ := congrArg (List.map (fun c => natWord (slackColumnAddress c))) hColumns

private theorem boxed_lp_column_addresses_machine_computes (G : Instance) :
    boxedLPColumnAddressesMachine.computes (slackUnaryDimensionsWord G.n G.f G.m) (boxedLPColumnAddressesWord G) := by
  let cols := slackLPColumnOrder G
  let ranks := List.finRange cols.length
  let input (i : Fin cols.length) := shoreSelectorIndex i.val ++ unaryNatWord (G.m + 2)
  let address (i : Fin cols.length) := natWord (G.m + 2 + i.val)
  have hPaid := compose_poly_machines_computes _ _ _ _ _
    (take_frame_payload_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord G.f) (unaryNatWord G.m)))
    (take_frame_payload_computes (unaryNatWord G.f) (unaryNatWord G.m))
  have hOffset := unary_sum_machine_computes hPaid
    (constant_word_machine_computes (slackUnaryDimensionsWord G.n G.f G.m) (unaryNatWord 2))
  have hJobs := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hOffset (slack_lp_column_count_machine_computes G))
    (coordinate_jobs_machine_computes cols.length (unaryNatWord (G.m + 2)))
  have hEntries := batch_machine_on_entries columnAddressEntryMachine ranks input (fun i => batchEntryWord (address i))
    (fun i _ => column_address_entry_machine_computes (G.m + 2) i.val)
  have hOut : ranks.flatMap (fun i => batchEntryWord (address i)) = boxedLPColumnAddressesWord G := by
    rw [← List.flatMap_map]
    change wordBatch ((List.finRange cols.length).map address) = boxedLPColumnAddressesWord G
    rw [boxed_lp_column_address_order]
    rfl
  rw [hOut] at hEntries
  exact compose_poly_machines_computes _ _ _ _ _ hJobs hEntries

private noncomputable def arcColumnMatchMachine (capacity : Bool) : PolyMachine :=
  let operand := composePolyMachines keepFrameContextMachine
    (if capacity then takeFramePayloadMachine else keepFrameContextMachine)
  composePolyMachines (pairOutputMachine takeFramePayloadMachine operand) natEqualityMachine

private theorem arc_column_match_machine_computes (flow capacity column : ℕ) (useCapacity : Bool) :
    (arcColumnMatchMachine useCapacity).computes
      (slackContextWord (slackContextWord (natWord flow) (natWord capacity)) (natWord column))
      [decide (column = if useCapacity then capacity else flow)] := by
  let addresses := slackContextWord (natWord flow) (natWord capacity)
  have hOperand := keep_frame_context_machine_computes addresses (natWord column)
  have hColumn := take_frame_payload_computes addresses (natWord column)
  have hFlow := compose_poly_machines_computes _ _ _ _ _ hOperand
    (keep_frame_context_machine_computes (natWord flow) (natWord capacity))
  have hCapacity := compose_poly_machines_computes _ _ _ _ _ hOperand
    (take_frame_payload_computes (natWord flow) (natWord capacity))
  cases useCapacity
  · exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hColumn hFlow)
      (nat_equality_machine_computes column flow)
  · exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hColumn hCapacity)
      (nat_equality_machine_computes column capacity)

private noncomputable def arcLowerCoefficientMachine : PolyMachine :=
  composePolyMachines (arcColumnMatchMachine false) (mapWordMachine (fun m => ratWord (if m then 1 else 0)) [])

private theorem arc_lower_coefficient_machine_computes (flow capacity column : ℕ) :
    arcLowerCoefficientMachine.computes
      (slackContextWord (slackContextWord (natWord flow) (natWord capacity)) (natWord column))
      (ratWord (addressCoefficient column flow)) := by
  have h := map_word_machine_computes (fun m => ratWord (if m then 1 else 0)) [] [decide (column = flow)]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, decide_eq_true_eq, ← addressCoefficient.eq_1] at h
  exact compose_poly_machines_computes _ _ _ _ _ (arc_column_match_machine_computes flow capacity column false) h

private noncomputable def arcUpperCoefficientMachine : PolyMachine :=
  let flow := arcColumnMatchMachine false
  let cap := arcColumnMatchMachine true
  let whenFlow := composePolyMachines cap (mapWordMachine (fun m => ratWord (if m then 0 else -1)) [])
  let otherwise := composePolyMachines cap (mapWordMachine (fun m => ratWord (if m then 1 else 0)) [])
  composePolyMachines (pairOutputMachine flow (pairOutputMachine whenFlow otherwise)) selectFramedWordMachine

private theorem arc_upper_coefficient_machine_computes (flow capacity column : ℕ) :
    arcUpperCoefficientMachine.computes
      (slackContextWord (slackContextWord (natWord flow) (natWord capacity)) (natWord column))
      (ratWord (addressCoefficient column capacity - addressCoefficient column flow)) := by
  let m := decide (column = capacity)
  let hasFlow := decide (column = flow)
  let whenFlow := ratWord (if m then 0 else -1)
  let otherwise := ratWord (if m then 1 else 0)
  have hFlow := arc_column_match_machine_computes flow capacity column false
  have hCap := arc_column_match_machine_computes flow capacity column true
  have hYes := map_word_machine_computes (fun b => ratWord (if b then 0 else -1)) [] [m]
  have hNo := map_word_machine_computes (fun b => ratWord (if b then 1 else 0)) [] [m]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hYes hNo
  have hAlternatives := pair_output_machine_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hCap hYes)
    (compose_poly_machines_computes _ _ _ _ _ hCap hNo)
  have hSelect := select_framed_word_machine_computes hasFlow whenFlow otherwise
  have hWord : (if hasFlow then whenFlow else otherwise) =
      ratWord (addressCoefficient column capacity - addressCoefficient column flow) := by
    simp only [hasFlow, whenFlow, otherwise, m, addressCoefficient, decide_eq_true_eq]
    split <;> split <;> simp
  rw [hWord] at hSelect
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hFlow hAlternatives) hSelect

private noncomputable def arcCapacityColumnJobsMachine : PolyMachine :=
  let addresses := composePolyMachines takeFramePayloadMachine arcOperandAddressesMachine
  let columns := composePolyMachines keepFrameContextMachine keepFrameContextMachine
  composePolyMachines (pairOutputMachine addresses columns) prefixFramedBatchMachine

private theorem arc_capacity_column_jobs_machine_computes (columns : List Word) (table : Word)
    (tail head flow capacity : ℕ) :
    arcCapacityColumnJobsMachine.computes
      (slackContextWord (slackContextWord (wordBatch columns) table) (arcOperandFieldsWord tail head flow capacity))
      (wordBatch (columns.map (slackContextWord (slackContextWord (natWord flow) (natWord capacity))))) := by
  let ctx := slackContextWord (wordBatch columns) table
  let fields := arcOperandFieldsWord tail head flow capacity
  have hAddresses := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes ctx fields)
    (arc_operand_addresses_machine_computes tail head flow capacity)
  have hColumns := compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes ctx fields)
    (keep_frame_context_machine_computes (wordBatch columns) table)
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hAddresses hColumns)
    (prefix_framed_batch_machine_computes _ columns)

private noncomputable def arcCapacityRhsMachine : PolyMachine :=
  let addresses := composePolyMachines takeFramePayloadMachine arcOperandAddressesMachine
  let capacity := composePolyMachines addresses takeFramePayloadMachine
  let table := composePolyMachines keepFrameContextMachine takeFramePayloadMachine
  composePolyMachines (concatenateOutputsMachine capacity table)
    (composePolyMachines rationalLookupMachine negateRationalWordMachine)

private theorem arc_capacity_rhs_machine_computes (columns : Word) (values : List ℚ) (tail head flow capacity : ℕ)
    (hCapacity : capacity < values.length) :
    arcCapacityRhsMachine.computes
      (slackContextWord (slackContextWord columns (values.flatMap ratWord)) (arcOperandFieldsWord tail head flow capacity))
      (ratWord (-values[capacity])) := by
  let table := values.flatMap ratWord
  let ctx := slackContextWord columns table
  let fields := arcOperandFieldsWord tail head flow capacity
  have hTable := compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes ctx fields)
    (take_frame_payload_computes columns table)
  have hAddresses := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes ctx fields)
    (arc_operand_addresses_machine_computes tail head flow capacity)
  have hCapacityWord := compose_poly_machines_computes _ _ _ _ _ hAddresses
    (take_frame_payload_computes (natWord flow) (natWord capacity))
  exact compose_poly_machines_computes _ _ _ _ _ (concatenate_outputs_machine_computes hCapacityWord hTable)
    (compose_poly_machines_computes _ _ _ _ _ (rational_lookup_machine_computes values capacity hCapacity)
      (negate_rational_word_machine_computes values[capacity]))

private noncomputable def arcCapacityRowsMachine : PolyMachine :=
  let lower := composePolyMachines arcCapacityColumnJobsMachine (batchMachine arcLowerCoefficientMachine)
  let upper := composePolyMachines arcCapacityColumnJobsMachine (batchMachine arcUpperCoefficientMachine)
  concatenateOutputsMachine (composePolyMachines lower (addWordPrefixMachine (ratWord 0)))
    (concatenateOutputsMachine arcCapacityRhsMachine upper)

private def slackArcCapacityEntryWord (G : Instance) (x : Point G) (p : SlackFlowPair G) (a : SlackNetworkArc G) : Word :=
  slackContextWord (slackContextWord (boxedLPColumnAddressesWord G) (slackOperandTableWord G x (fun _ => 0)))
    (slackArcOperandFieldsWord G p.val.1 p.val.2 a)

private theorem arc_capacity_rows_machine_computes (G : Instance) (x : Point G) (p : SlackFlowPair G)
    (a : SlackNetworkArc G) :
    arcCapacityRowsMachine.computes (slackArcCapacityEntryWord G x p a)
      (boxedSlackRowWord G x (slackArcCapacityRow G p a false) ++
        boxedSlackRowWord G x (slackArcCapacityRow G p a true)) := by
  let cols := slackLPColumnOrder G
  let address (c : SlackFlowColumn G) := natWord (slackColumnAddress c)
  let values := slackOperandValues G x (fun _ => 0)
  let flow := slackColumnAddress (.inr (p.val, a))
  let ref := slackCapacityReference G p.val.2 a
  let cap := slackOperandOffset ref
  let tail := (slackNetworkTail G p.val.2 a).val
  let head := (slackNetworkHead G p.val.1 a).val
  let input (c : SlackFlowColumn G) := slackContextWord (slackContextWord (natWord flow) (natWord cap)) (address c)
  let lo (c : SlackFlowColumn G) := ratWord (addressCoefficient (slackColumnAddress c) flow)
  let hi (c : SlackFlowColumn G) := ratWord (addressCoefficient (slackColumnAddress c) cap -
    addressCoefficient (slackColumnAddress c) flow)
  have hJobs : arcCapacityColumnJobsMachine.computes (slackArcCapacityEntryWord G x p a)
      (wordBatch (cols.map input)) := by
    simpa only [List.map_map, input, Function.comp_def, slackArcCapacityEntryWord, boxedLPColumnAddressesWord,
      slackOperandTableWord, slackArcOperandFieldsWord, cols, address, values, tail, head, flow, cap, ref, slackColumnAddress] using
      arc_capacity_column_jobs_machine_computes (cols.map address) (values.flatMap ratWord) tail head flow cap
  have hLo := batch_machine_on_entries arcLowerCoefficientMachine cols input lo
    (fun c _ => arc_lower_coefficient_machine_computes flow cap (slackColumnAddress c))
  have hHi := batch_machine_on_entries arcUpperCoefficientMachine cols input hi
    (fun c _ => arc_upper_coefficient_machine_computes flow cap (slackColumnAddress c))
  have hLower := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hJobs hLo)
    (add_word_prefix_machine_computes (ratWord 0) (cols.flatMap lo))
  obtain ⟨hCap, hValue⟩ := List.getElem?_eq_some_iff.mp (slack_operand_get_some G x (fun _ => 0) ref)
  have hRhs := arc_capacity_rhs_machine_computes (boxedLPColumnAddressesWord G) values tail head flow cap hCap
  rw [hValue] at hRhs
  have hUpper := concatenate_outputs_machine_computes hRhs (compose_poly_machines_computes _ _ _ _ _ hJobs hHi)
  have hLoWord : boxedSlackRowWord G x (slackArcCapacityRow G p a false) = ratWord 0 ++ cols.flatMap lo := by
    simp only [boxedSlackRowWord, boxedSlackLPRhs, slackArcCapacityRow, slackLPRow, encodeListedLPRow, List.flatMap_map]
    congr 1
    apply congrArg (cols.flatMap ·)
    funext c
    exact congrArg ratWord (lower_capacity_matrix G x p a c)
  have hHiWord : boxedSlackRowWord G x (slackArcCapacityRow G p a true) =
      ratWord (-slackOperandValue x (fun _ => 0) ref) ++ cols.flatMap hi := by
    simp only [boxedSlackRowWord, upper_capacity_rhs, encodeListedLPRow, List.flatMap_map, ref]
    congr 1
    apply congrArg (cols.flatMap ·)
    funext c
    exact congrArg ratWord (upper_capacity_matrix G x p a c)
  rw [hLoWord, hHiWord]
  exact concatenate_outputs_machine_computes hLower hUpper

private def slackPairCapacityRows (G : Instance) (p : SlackFlowPair G) : List (BoxedSlackRow G) :=
  (listBothOrientations (slackFlowArcOrder G)).map (fun a => slackArcCapacityRow G p a.1 a.2)

private noncomputable def boxedPairCapacityRowsMachine : PolyMachine :=
  let columns := composePolyMachines boxedPairDimensionsMachine boxedLPColumnAddressesMachine
  let count := composePolyMachines boxedPairDimensionsMachine slackLPColumnCountMachine
  let zeros := composePolyMachines count (mapWordMachine (fun _ => ratWord 0) [])
  let table := composePolyMachines (pairOutputMachine boxedPairGuideMachine zeros) slackOperandTableMachine
  let jobs := composePolyMachines (pairOutputMachine (pairOutputMachine columns table) boxedPairArcFieldsMachine)
    prefixFramedBatchMachine
  composePolyMachines jobs (batchMachine arcCapacityRowsMachine)

/-- Write the lower and upper capacity inequalities for each arc, including
rooted physical capacities and the potential coordinates on the auxiliary arcs. -/
private theorem boxed_pair_capacity_rows_machine_computes (G : Instance) (x : Point G) (p : SlackFlowPair G) :
    boxedPairCapacityRowsMachine.computes (boxedSlackPairJobWord G x p)
      ((slackPairCapacityRows G p).flatMap (boxedSlackRowWord G x)) := by
  let arcs := slackFlowArcOrder G
  let descriptor := slackArcOperandFieldsWord G p.val.1 p.val.2
  let ctx := slackContextWord (boxedLPColumnAddressesWord G) (slackOperandTableWord G x (fun _ => 0))
  let output (a : SlackNetworkArc G) :=
    boxedSlackRowWord G x (slackArcCapacityRow G p a false) ++ boxedSlackRowWord G x (slackArcCapacityRow G p a true)
  have hDims := boxed_pair_dimensions_machine_computes G x p
  have hCols := compose_poly_machines_computes _ _ _ _ _ hDims (boxed_lp_column_addresses_machine_computes G)
  have hZeros := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hDims (slack_lp_column_count_machine_computes G))
    (constant_rational_encoding_from_ticks (slackLPColumnOrder G).length 0)
  have hAssignment : ((List.replicate (slackLPColumnOrder G).length 0).flatMap ratWord) =
      slackLPAssignmentWord G (fun _ => 0) := by
    simp only [slackLPAssignmentWord, List.flatMap_def, List.map_const', List.map_replicate]
  rw [hAssignment] at hZeros
  have hTable := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (boxed_pair_guide_machine_computes G x p) hZeros)
    (slack_operand_table_machine_computes G x (fun _ => 0))
  have hPrefix : prefixFramedBatchMachine.computes (slackContextWord ctx (boxedPairArcFieldsWord G p))
      (wordBatch (arcs.map (slackArcCapacityEntryWord G x p))) := by
    have h := prefix_framed_batch_machine_computes ctx (arcs.map descriptor)
    rw [List.map_map] at h
    exact h
  have hJobs := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hCols hTable)
      (boxed_pair_arc_fields_machine_computes G x p)) hPrefix
  have hBatch := batch_machine_on_entries arcCapacityRowsMachine arcs (slackArcCapacityEntryWord G x p) output
    (fun a _ => arc_capacity_rows_machine_computes G x p a)
  have hOutput : arcs.flatMap output = (slackPairCapacityRows G p).flatMap (boxedSlackRowWord G x) := by
    simp only [slackPairCapacityRows, listBothOrientations, List.flatMap_map, List.flatMap_assoc,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  rw [hOutput] at hBatch
  exact compose_poly_machines_computes _ _ _ _ _ hJobs hBatch

end BoundedWeights.ExactLP
