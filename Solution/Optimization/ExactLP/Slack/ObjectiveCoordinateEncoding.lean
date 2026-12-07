module

public import Solution.Optimization.ExactLP.Slack.NormalizationEncoding
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Slack.NormalizationEncoding

/-! # Encoding the boxed LP with an objective-value column -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private noncomputable def skipRationalRecordsMachine : PolyMachine :=
  let markers := composePolyMachines keepFrameContextMachine (mapWordMachine (fun _ => [false]) [])
  let jobs := pairOutputMachine takeFramePayloadMachine markers
  composePolyMachines jobs (wordFoldMachine rationalLookupStepMachine)

private theorem skip_rational_records_machine_computes (records : List ℚ) (rest : Word) :
    skipRationalRecordsMachine.computes (slackContextWord (unaryNatWord records.length) (records.flatMap ratWord ++ rest)) rest := by
  let count := records.length
  let ticks := unaryNatWord count
  let input := records.flatMap ratWord ++ rest
  have hEmpty (n : ℕ) : (unaryNatWord n).flatMap (fun _ => [false]) = List.replicate n false := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [unaryNatWord, List.replicate_succ, List.flatMap_cons, List.singleton_append] at ih ⊢
      rw [ih]
  have hMarkers := map_word_machine_computes (fun _ => [false]) [] ticks
  rw [List.append_nil, hEmpty, ← word_batch_empty_entries] at hMarkers
  have hSetup := pair_output_machine_computes _ _ _ _ _ (take_frame_payload_computes ticks input)
    (compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes ticks input) hMarkers)
  have hTrace := record_skip_trace dropRationalMachine ratWord drop_rational_machine_computes
    records rest count (show count ≤ records.length from le_rfl)
  have hDrop : records.drop count = [] := List.drop_eq_nil_of_le le_rfl
  rw [hDrop, List.flatMap_nil, List.nil_append] at hTrace
  exact compose_poly_machines_computes _ _ _ _ _ hSetup (word_fold_machine_computes_nonincreasing _ _ _ _ hTrace)

private noncomputable def takeRationalRecordsMachine : PolyMachine :=
  composePolyMachines (pairOutputMachine skipRationalRecordsMachine takeFramePayloadMachine) trimSuffixMachine

/-- Keep a counted prefix of complete rational records. Suffix trimming
uses the encoded length of the discarded records, preserving the exact bits. -/
private theorem take_rational_records_machine_computes (records : List ℚ) (rest : Word) :
    takeRationalRecordsMachine.computes (slackContextWord (unaryNatWord records.length) (records.flatMap ratWord ++ rest))
      (records.flatMap ratWord) :=
  compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (skip_rational_records_machine_computes records rest)
      (take_frame_payload_computes (unaryNatWord records.length) (records.flatMap ratWord ++ rest)))
    (trim_suffix_machine_computes rest (records.flatMap ratWord) rest rfl)

private theorem unary_index_batch_machine_computes (n : ℕ) :
    insideIndexMachine.computes (unaryNatWord n) (wordBatch ((List.finRange n).map fun i => shoreSelectorIndex i.val)) := by
  have hVal : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_finRange, List.length_range]
    · intro i hi hj
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
      rfl
  have h := inside_index_machine_computes (List.replicate n true)
  rw [inside_index_words_true_ticks, ← List.range_eq_range', ← hVal, List.map_map] at h
  exact h

private noncomputable def mapRationalPrefixMachine (mapper : PolyMachine) : PolyMachine :=
  let ranks := composePolyMachines keepFrameContextMachine (composePolyMachines insideIndexMachine encodeBinaryRanksMachine)
  let jobs := composePolyMachines (pairOutputMachine takeFramePayloadMachine ranks) sharedBatchMachine
  composePolyMachines jobs (batchMachine (composePolyMachines rationalLookupMachine mapper))

/-- Apply a machine separately to each canonical word in a rational prefix. -/
private theorem map_rational_prefix_machine_computes (mapper : PolyMachine) (f : ℚ → Word)
    (hMap : ∀ q, mapper.computes (ratWord q) (f q)) (records rest : List ℚ) :
    (mapRationalPrefixMachine mapper).computes
      (slackContextWord (unaryNatWord records.length) ((records ++ rest).flatMap ratWord))
      (records.flatMap f) := by
  let n := records.length
  let ticks := unaryNatWord n
  let indices := List.finRange n
  let all := records ++ rest
  let table := all.flatMap ratWord
  let input (i : Fin n) := natWord i.val ++ table
  let output (i : Fin n) := f records[i.val]
  have hRank := encode_binary_ranks_machine_computes (indices.map Fin.val)
  simp only [List.map_map, Function.comp_def] at hRank
  have hRanks := compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes ticks table)
    (compose_poly_machines_computes _ _ _ _ _ (unary_index_batch_machine_computes n) hRank)
  have hShare : sharedBatchMachine.computes (slackContextWord table (wordBatch (indices.map (fun i => natWord i.val))))
      (wordBatch (indices.map input)) := by
    simpa only [sharedBatchWord, input, List.map_map, Function.comp_def] using
      shared_batch_machine_computes table (indices.map fun i => natWord i.val)
  have hEntry (i : Fin n) : (composePolyMachines rationalLookupMachine mapper).computes (input i) (output i) := by
    have hi : i.val < all.length := by simp only [all, List.length_append]; exact i.isLt.trans_le (Nat.le_add_right _ _)
    have hLookup := rational_lookup_machine_computes all i.val hi
    rw [show all[i.val] = records[i.val] from List.getElem_append_left i.isLt] at hLookup
    exact compose_poly_machines_computes _ _ _ _ _ hLookup (hMap _)
  have hBatch := batch_machine_on_entries (composePolyMachines rationalLookupMachine mapper) indices input output
    (fun i _ => hEntry i)
  have hOrder : indices.map (fun i : Fin n => records[i.val]) = records := by
    rw [← List.ofFn_eq_map]
    exact List.ofFn_getElem
  have hOut : indices.flatMap output = records.flatMap f := by
    rw [← hOrder]
    simp only [List.flatMap_map, output]
  rw [hOut] at hBatch
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _
      (pair_output_machine_computes _ _ _ _ _ (take_frame_payload_computes ticks table) hRanks) hShare) hBatch

private def listedLPRecords (lp : ListedRationalLP) : List ℚ :=
  lp.1 ++ lp.2.flatMap (fun r => r.1 :: r.2)

private theorem flat_map_listed_lp_rows (rows : List (ℚ × List ℚ)) :
    (rows.flatMap (fun r => r.1 :: r.2)).flatMap ratWord = rows.flatMap encodeListedLPRow := by
  simp only [List.flatMap_assoc, List.flatMap_cons]
  rfl

private theorem listed_lp_word_as_records (lp : ListedRationalLP) :
    listedLPWord lp = natWord lp.1.length ++ (natWord lp.2.length ++ (listedLPRecords lp).flatMap ratWord) := by
  simp only [listedLPWord, listedLPRecords, List.flatMap_append, flat_map_listed_lp_rows, List.append_assoc]

private def listedLPFieldsWord (lp : ListedRationalLP) : Word :=
  slackContextWord (unaryNatWord lp.1.length)
    (slackContextWord (unaryNatWord lp.2.length) ((listedLPRecords lp).flatMap ratWord))

private noncomputable def listedLPFieldsMachine : PolyMachine :=
  let rows := composePolyMachines takeFramePayloadMachine boundedNatToUnaryMachine
  pairOutputMachine boundedNatToUnaryMachine (pairOutputMachine rows dropEncodedEdgeMachine)

private theorem listed_lp_fields_machine_computes (lp : ListedRationalLP) :
    listedLPFieldsMachine.computes (listedLPWord lp) (listedLPFieldsWord lp) := by
  let n := lp.1.length
  let m := lp.2.length
  let table := (listedLPRecords lp).flatMap ratWord
  let rest := natWord m ++ table
  have hTable : table = lp.1.flatMap ratWord ++ lp.2.flatMap encodeListedLPRow := by
    simp only [table, listedLPRecords, List.flatMap_append, flat_map_listed_lp_rows]
  have hN : n ≤ rest.length := by
    have := rational_list_encoding_length lp.1
    simp only [rest, hTable, List.length_append, n]
    omega
  have hM : m ≤ table.length := by
    have := listed_lp_row_count_le_bits lp.2
    simp only [hTable, List.length_append, m]
    omega
  have hInput : listedLPWord lp = natWord n ++ rest := listed_lp_word_as_records lp
  rw [hInput]
  have hNFields := bounded_nat_to_unary_machine_computes n rest hN
  have hSuffix := take_frame_payload_computes (Computability.encodeNat n) rest
  rw [← nat_word_append_context] at hSuffix
  have hMFields := compose_poly_machines_computes _ _ _ _ _ hSuffix (bounded_nat_to_unary_machine_computes m table hM)
  have hPayload := drop_encoded_edge_machine_computes (n, m) table
  simp only [encodeEdgeWord, List.append_assoc] at hPayload
  exact pair_output_machine_computes _ _ _ _ _ hNFields (pair_output_machine_computes _ _ _ _ _ hMFields hPayload)

private theorem listed_lp_rows_record_count (rows : List (ℚ × List ℚ)) (n : ℕ)
    (hWidth : ∀ row ∈ rows, row.2.length = n) :
    (rows.flatMap (fun r => r.1 :: r.2)).length = rows.length * (n + 1) := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have hRow := hWidth row List.mem_cons_self
    have hRest := ih (fun r hr => hWidth r (List.mem_cons_of_mem _ hr))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, hRow, hRest, Nat.succ_mul, Nat.add_comm]

private noncomputable def listedLPRowAtMachine : PolyMachine :=
  let fields := dropUnaryHeaderMachine
  let columns := composePolyMachines fields keepFrameContextMachine
  let records := composePolyMachines fields takeFramePayloadMachine
  let row := composePolyMachines unaryLookupEntriesMachine unaryLengthMachine
  let one := mapWordMachine (fun _ => []) (unaryNatWord 1)
  let width := unarySumMachine columns one
  let offset := unarySumMachine columns (unaryProductMachine row width)
  let suffix := composePolyMachines (pairOutputMachine offset records) skipRationalRecordsMachine
  composePolyMachines (pairOutputMachine width suffix) takeRationalRecordsMachine

private theorem listed_lp_row_at_machine_computes (lp : ListedRationalLP) (hRect : ListedLPRectangular lp)
    (i : Fin lp.2.length) :
    listedLPRowAtMachine.computes
      (shoreSelectorIndex i.val ++ slackContextWord (unaryNatWord lp.1.length) ((listedLPRecords lp).flatMap ratWord))
      (encodeListedLPRow lp.2[i.val]) := by
  let n := lp.1.length
  let ticks := unaryNatWord n
  let records := (listedLPRecords lp).flatMap ratWord
  let fields := slackContextWord ticks records
  let input := shoreSelectorIndex i.val ++ fields
  let row := lp.2[i.val]
  let before := lp.1 ++ (lp.2.take i.val).flatMap (fun r => r.1 :: r.2)
  let after := ((lp.2.drop (i.val + 1)).flatMap (fun r => r.1 :: r.2)).flatMap ratWord
  let rowValues := row.1 :: row.2
  have hLen : row.2.length = n := hRect row (List.getElem_mem _)
  have hRowCount : rowValues.length = n + 1 := by simp only [rowValues, List.length_cons, hLen]
  have hBefore : before.length = n + i.val * (n + 1) := by
    rw [show before.length = n + ((lp.2.take i.val).flatMap (fun r => r.1 :: r.2)).length from List.length_append]
    rw [listed_lp_rows_record_count _ n (fun r hr => hRect r (List.mem_of_mem_take hr)), List.length_take_of_le i.isLt.le]
  have hSplit : records = before.flatMap ratWord ++ (rowValues.flatMap ratWord ++ after) := by
    have hRows : lp.2 = lp.2.take i.val ++ row :: lp.2.drop (i.val + 1) := by
      rw [← List.drop_eq_getElem_cons i.isLt, List.take_append_drop]
    have h := congrArg (fun rows => (lp.1 ++ rows.flatMap (fun r : ℚ × List ℚ => r.1 :: r.2)).flatMap ratWord) hRows
    simpa only [records, listedLPRecords, before, after, rowValues, List.flatMap_append, List.flatMap_cons,
      List.append_assoc] using h
  have hFields := drop_unary_header_machine_computes i.val fields
  have hColumns := compose_poly_machines_computes _ _ _ _ _ hFields (keep_frame_context_machine_computes ticks records)
  have hRecords := compose_poly_machines_computes _ _ _ _ _ hFields (take_frame_payload_computes ticks records)
  have hRankTicks := unary_length_machine_computes (List.replicate i.val false)
  rw [List.length_replicate] at hRankTicks
  have hRank := compose_poly_machines_computes _ _ _ _ _ (unary_lookup_entries_machine_computes i.val fields) hRankTicks
  have hSize := unary_sum_machine_computes hColumns (constant_word_machine_computes input (unaryNatWord 1))
  have hOffset := unary_sum_machine_computes hColumns (unary_product_machine_computes hRank hSize)
  have hSkip := skip_rational_records_machine_computes before (rowValues.flatMap ratWord ++ after)
  rw [hBefore, ← hSplit] at hSkip
  have hSuffix := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hOffset hRecords) hSkip
  have hTake := take_rational_records_machine_computes rowValues after
  rw [hRowCount] at hTake
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hSize hSuffix) hTake

private noncomputable def insertZeroColumnMachine : PolyMachine :=
  concatenateOutputsMachine takeRationalMachine
    (composePolyMachines dropRationalMachine (addWordPrefixMachine (ratWord 0)))

private theorem insert_zero_column_machine_computes (r : ℚ × List ℚ) :
    insertZeroColumnMachine.computes (encodeListedLPRow r) (encodeListedLPRow (r.1, 0 :: r.2)) := by
  have h := concatenate_outputs_machine_computes (take_rational_machine_computes r.1 (r.2.flatMap ratWord))
    (compose_poly_machines_computes _ _ _ _ _ (drop_rational_machine_computes r.1 (r.2.flatMap ratWord))
      (add_word_prefix_machine_computes (ratWord 0) (r.2.flatMap ratWord)))
  simpa only [insertZeroColumnMachine, encodeListedLPRow, List.flatMap_cons] using h

private noncomputable def transformListedLPRowsMachine (rowMachine : PolyMachine) : PolyMachine :=
  let rowCount := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let matrix := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let shared := pairOutputMachine keepFrameContextMachine matrix
  let ranks := composePolyMachines rowCount insideIndexMachine
  let jobs := composePolyMachines (pairOutputMachine shared ranks) sharedBatchMachine
  composePolyMachines jobs (batchMachine (composePolyMachines listedLPRowAtMachine rowMachine))

private theorem transform_listed_lp_rows_machine_computes (lp : ListedRationalLP) (hRect : ListedLPRectangular lp)
    (rowMachine : PolyMachine) (transform : ℚ × List ℚ → ℚ × List ℚ)
    (hRow : ∀ row ∈ lp.2, rowMachine.computes (encodeListedLPRow row) (encodeListedLPRow (transform row))) :
    (transformListedLPRowsMachine rowMachine).computes (listedLPFieldsWord lp)
      ((lp.2.map transform).flatMap encodeListedLPRow) := by
  let n := lp.1.length
  let m := lp.2.length
  let table := (listedLPRecords lp).flatMap ratWord
  let rest := slackContextWord (unaryNatWord m) table
  let shared := slackContextWord (unaryNatWord n) table
  let ranks := List.finRange m
  let input (i : Fin m) := shoreSelectorIndex i.val ++ shared
  let output (i : Fin m) := encodeListedLPRow (transform lp.2[i.val])
  let step := composePolyMachines listedLPRowAtMachine rowMachine
  have hRest := take_frame_payload_computes (unaryNatWord n) rest
  have hMatrix := compose_poly_machines_computes _ _ _ _ _ hRest (take_frame_payload_computes (unaryNatWord m) table)
  have hShared := pair_output_machine_computes _ _ _ _ _ (keep_frame_context_machine_computes (unaryNatWord n) rest) hMatrix
  have hCount := compose_poly_machines_computes _ _ _ _ _ hRest (keep_frame_context_machine_computes (unaryNatWord m) table)
  have hRanks := compose_poly_machines_computes _ _ _ _ _ hCount (unary_index_batch_machine_computes m)
  have hShare : sharedBatchMachine.computes
      (slackContextWord shared (wordBatch (ranks.map fun i => shoreSelectorIndex i.val))) (wordBatch (ranks.map input)) := by
    simpa only [sharedBatchWord, List.map_map, input, Function.comp_def] using
      shared_batch_machine_computes shared (ranks.map fun i => shoreSelectorIndex i.val)
  have hBatch := batch_machine_on_entries step ranks input output (fun i _ =>
    compose_poly_machines_computes _ _ _ _ _
      (listed_lp_row_at_machine_computes lp hRect i) (hRow lp.2[i.val] (List.getElem_mem i.isLt)))
  have hOrder : (ranks.map (fun i : Fin m => lp.2[i.val])) = lp.2 := by
    rw [← List.ofFn_eq_map]
    exact List.ofFn_getElem
  have hOut : ranks.flatMap output = (lp.2.map transform).flatMap encodeListedLPRow := by
    rw [← hOrder]
    simp only [output, List.flatMap_map, List.map_map, Function.comp_def]
  rw [hOut] at hBatch
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hShared hRanks) hShare) hBatch

private noncomputable def extendListedLPRowsMachine : PolyMachine :=
  transformListedLPRowsMachine insertZeroColumnMachine

private theorem extend_listed_lp_rows_machine_computes (lp : ListedRationalLP) (hRect : ListedLPRectangular lp) :
    extendListedLPRowsMachine.computes (listedLPFieldsWord lp)
      ((lp.2.map (fun r => (r.1, 0 :: r.2))).flatMap encodeListedLPRow) :=
  transform_listed_lp_rows_machine_computes lp hRect insertZeroColumnMachine _
    (fun row _ => insert_zero_column_machine_computes row)

private noncomputable def offsetUnaryCountMachine (extra : ℕ) : PolyMachine :=
  composePolyMachines (addWordPrefixMachine (unaryNatWord extra)) countFlagsMachine

private theorem offset_unary_count_machine_computes (n extra : ℕ) :
    (offsetUnaryCountMachine extra).computes (unaryNatWord n) (natWord (n + extra)) := by
  have h := add_word_prefix_machine_computes (unaryNatWord extra) (unaryNatWord n)
  rw [unary_nat_word_append, Nat.add_comm extra n] at h
  exact compose_poly_machines_computes _ _ _ _ _ h (count_unary_nat_word_machine_computes (n + extra))

private noncomputable def liftedLPCountsMachine : PolyMachine :=
  let width := composePolyMachines keepFrameContextMachine (offsetUnaryCountMachine 1)
  let rows := composePolyMachines (composePolyMachines takeFramePayloadMachine keepFrameContextMachine)
    (offsetUnaryCountMachine 2)
  concatenateOutputsMachine width rows

private theorem lifted_lp_counts_machine_computes (lp : ListedRationalLP) :
    liftedLPCountsMachine.computes (listedLPFieldsWord lp) (natWord (lp.1.length + 1) ++ natWord (lp.2.length + 2)) := by
  let n := unaryNatWord lp.1.length
  let m := unaryNatWord lp.2.length
  let table := (listedLPRecords lp).flatMap ratWord
  have hCols := compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes n (slackContextWord m table))
    (offset_unary_count_machine_computes lp.1.length 1)
  have hRows := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes n (slackContextWord m table))
      (keep_frame_context_machine_computes m table)) (offset_unary_count_machine_computes lp.2.length 2)
  exact concatenate_outputs_machine_computes hCols hRows

private noncomputable def liftedLPObjectiveMachine : PolyMachine :=
  composePolyMachines (composePolyMachines keepFrameContextMachine (mapWordMachine (fun _ => ratWord 0) []))
    (addWordPrefixMachine (ratWord 1))

private theorem lifted_lp_objective_machine_computes (lp : ListedRationalLP) :
    liftedLPObjectiveMachine.computes (listedLPFieldsWord lp) ((listedObjectiveCoordinateLP lp).1.flatMap ratWord) :=
  compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _
      (keep_frame_context_machine_computes (unaryNatWord lp.1.length)
        (slackContextWord (unaryNatWord lp.2.length) ((listedLPRecords lp).flatMap ratWord)))
      (constant_rational_encoding_from_ticks lp.1.length 0))
    (add_word_prefix_machine_computes (ratWord 1) ((List.replicate lp.1.length (0 : ℚ)).flatMap ratWord))

private noncomputable def liftedLPLinkingRowsMachine : PolyMachine :=
  let records := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let objective := pairOutputMachine keepFrameContextMachine records
  let positive := composePolyMachines objective takeRationalRecordsMachine
  let negative := composePolyMachines objective (mapRationalPrefixMachine negateRationalWordMachine)
  concatenateOutputsMachine (composePolyMachines positive (addWordPrefixMachine (ratWord 0 ++ ratWord (-1))))
    (composePolyMachines negative (addWordPrefixMachine (ratWord 0 ++ ratWord 1)))

private theorem lifted_lp_linking_rows_machine_computes (lp : ListedRationalLP) :
    liftedLPLinkingRowsMachine.computes (listedLPFieldsWord lp)
      (encodeListedLPRow (0, (-1) :: lp.1) ++ encodeListedLPRow (0, 1 :: lp.1.map Neg.neg)) := by
  let n := unaryNatWord lp.1.length
  let rows := lp.2.flatMap (fun r : ℚ × List ℚ => r.1 :: r.2)
  let table := (listedLPRecords lp).flatMap ratWord
  let rest := slackContextWord (unaryNatWord lp.2.length) table
  have hRecords := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes n rest)
    (take_frame_payload_computes (unaryNatWord lp.2.length) table)
  have hObjective := pair_output_machine_computes _ _ _ _ _ (keep_frame_context_machine_computes n rest) hRecords
  have hPos := take_rational_records_machine_computes lp.1 (rows.flatMap ratWord)
  rw [← List.flatMap_append] at hPos
  have hNeg := map_rational_prefix_machine_computes _ _ negate_rational_word_machine_computes lp.1 rows
  have hPositive := compose_poly_machines_computes _ _ _ _ _ hObjective hPos
  have hNegative := compose_poly_machines_computes _ _ _ _ _ hObjective hNeg
  have hForward := compose_poly_machines_computes _ _ _ _ _ hPositive
    (add_word_prefix_machine_computes (ratWord 0 ++ ratWord (-1)) (lp.1.flatMap ratWord))
  have hBackward := compose_poly_machines_computes _ _ _ _ _ hNegative
    (add_word_prefix_machine_computes (ratWord 0 ++ ratWord 1) (lp.1.flatMap fun q => ratWord (-q)))
  have h := concatenate_outputs_machine_computes hForward hBackward
  simpa only [liftedLPLinkingRowsMachine, encodeListedLPRow, List.flatMap_cons, List.flatMap_map, Function.comp_def,
    List.append_assoc, listedLPFieldsWord, n, rest, table] using h

private noncomputable def listedObjectiveCoordinateLPEncoder : PolyMachine :=
  let output := concatenateOutputsMachine liftedLPCountsMachine
    (concatenateOutputsMachine liftedLPObjectiveMachine
      (concatenateOutputsMachine liftedLPLinkingRowsMachine extendListedLPRowsMachine))
  composePolyMachines listedLPFieldsMachine output

/-- Read a rectangular LP and prepend the objective-value column. Its
coefficient is zero in every old row, and the two new rows enforce equality. -/
private theorem listed_objective_coordinate_lp_encoder_computes (lp : ListedRationalLP) (hRect : ListedLPRectangular lp) :
    listedObjectiveCoordinateLPEncoder.computes (listedLPWord lp) (listedLPWord (listedObjectiveCoordinateLP lp)) := by
  have hFields := listed_lp_fields_machine_computes lp
  have hOutput := concatenate_outputs_machine_computes (lifted_lp_counts_machine_computes lp)
    (concatenate_outputs_machine_computes (lifted_lp_objective_machine_computes lp)
      (concatenate_outputs_machine_computes (lifted_lp_linking_rows_machine_computes lp)
        (extend_listed_lp_rows_machine_computes lp hRect)))
  have hWord : (natWord (lp.1.length + 1) ++ natWord (lp.2.length + 2)) ++
      (((listedObjectiveCoordinateLP lp).1.flatMap ratWord) ++
        ((encodeListedLPRow (0, (-1) :: lp.1) ++ encodeListedLPRow (0, 1 :: lp.1.map Neg.neg)) ++
          (lp.2.map (fun r => (r.1, 0 :: r.2))).flatMap encodeListedLPRow)) =
      listedLPWord (listedObjectiveCoordinateLP lp) := by
    simp only [listedLPWord, listedObjectiveCoordinateLP, List.length_cons, List.length_replicate, List.length_map,
      List.flatMap_cons, List.append_assoc, Nat.add_assoc]
  rw [hWord] at hOutput
  exact compose_poly_machines_computes _ _ _ _ _ hFields hOutput

/-- Once the initial LP word can be written, a bounded rational LP
optimizer suffices for the exact least-slack certificate. -/
private theorem least_slack_from_boxed_lp_preparer (prepare optimize : PolyMachine)
    (hPrepare : ∀ (G : Instance) (x : Point G) (Z : Shore G), G.BaseFeasible x →
      prepare.computes (graphWord G ++ pointWord x ++ shoreWord Z) (boxedSlackLPWord G x Z))
    (hOptimize : ComputesBoundedListedLPs optimize) :
    ∃ machine : PolyMachine, ∀ (G : Instance) (x : Point G), G.BaseFeasible x →
      ∀ U : Shore G, ∃ (p : Fin G.n → ℚ) (D : List (Shore G)),
        D.Nodup ∧ G.admissibleFamily D.toFinset ∧ G.sameCutParity D.toFinset U ∧
        G.slackPotential x p ∧ (∑ v ∈ U, p v) = G.leastSlack x U ∧
        G.familySlack x D.toFinset = G.leastSlack x U ∧
        machine.computes (graphWord G ++ pointWord x ++ shoreWord (G := G) U)
          ((List.ofFn p).flatMap ratWord ++ shoreListWord (G := G) D) := by
  refine least_slack_from_boxed_lps prepare listedObjectiveCoordinateLPEncoder optimize hPrepare ?_ hOptimize
  intro G x Z
  rw [boxed_slack_lp_word_eq_listed]
  exact listed_objective_coordinate_lp_encoder_computes (listedBoxedSlackLP G x Z) (boxed_slack_lp_rectangular G x Z)

end BoundedWeights.ExactLP
