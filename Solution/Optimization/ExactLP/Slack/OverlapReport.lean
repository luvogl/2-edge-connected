module

public import Solution.Optimization.ExactLP.Machines.StridedRows
public import Solution.Optimization.ExactLP.Slack.PruningTasks
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Machines.StridedRows
import all Solution.Optimization.ExactLP.Slack.PruningTasks

/-! # Overlap components and expansion of the recovered shore report -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset
open Function Turing

private def shoreOutsidePositions {n : ℕ} (Z : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun s => decide (s ∉ Z)

private theorem slack_flow_shore_pairs_nodup {n : ℕ} (Z : Finset (Fin n)) : (slackFlowShorePairs Z).Nodup :=
  ((List.nodup_finRange n).filter _).product ((List.nodup_finRange n).filter _)

private theorem slack_shore_ordered_table {n : ℕ} (Z : Finset (Fin n)) (rows : List (Finset (Fin n)))
    (h : rows.length = (slackFlowShorePairs Z).length) :
    (slackFlowShorePairs Z).map (fun p => slackShoreTableAt (slackFlowShorePairs Z) rows p.1 p.2) = rows := by
  apply List.ext_getElem (by simp only [List.length_map, h])
  intro i hi hj
  have hp : i < (slackFlowShorePairs Z).length := h ▸ hj
  simp only [List.getElem_map, slackShoreTableAt, Prod.eta,
    (slack_flow_shore_pairs_nodup Z).idxOf_getElem i hp, List.getElem?_eq_getElem hj, Option.getD_some]

private theorem strided_sink_rows {n : ℕ} (Z : Finset (Fin n)) (rows : List (Finset (Fin n)))
    (h : rows.length = (slackFlowShorePairs Z).length) (i : ℕ) (hi : i < (shoreOutsidePositions Z).length) :
    stridedRows ((shoreOutsidePositions Z).length - 1) i (rows.map vertexMask) =
      (shoreInsidePositions Z).map (fun z =>
        vertexMask (slackShoreTableAt (slackFlowShorePairs Z) rows z (shoreOutsidePositions Z)[i])) := by
  let sinks := shoreOutsidePositions Z
  have hRows : rows.map vertexMask = (shoreInsidePositions Z).flatMap fun z =>
      sinks.map (fun s => vertexMask (slackShoreTableAt (slackFlowShorePairs Z) rows z s)) := by
    conv_lhs => rw [← slack_shore_ordered_table Z rows h]
    simp only [slackFlowShorePairs, listCartesian, List.map_flatMap, List.map_map, Function.comp_def,
      shoreInsidePositions, sinks, shoreOutsidePositions]
  rw [hRows]
  exact strided_rows_cartesian_at (shoreInsidePositions Z) sinks i hi _

private theorem flat_map_outside_ticks {n : ℕ} (Z : Finset (Fin n)) :
    (vertexMask Z).flatMap (fun inside => if inside then [] else [true]) =
      List.replicate (shoreOutsidePositions Z).length true := by
  have hMask : vertexMask Z = (List.finRange n).map (fun v => decide (v ∈ Z)) := by
    apply List.ext_getElem
    · simp only [vertexMask, List.length_ofFn, List.length_map, List.length_finRange]
    · intro i hi hj
      simp only [vertexMask, List.getElem_ofFn, List.getElem_map, List.getElem_finRange]
      rfl
  rw [hMask]
  simp only [shoreOutsidePositions, List.flatMap_map]
  induction List.finRange n with
  | nil => rfl
  | cons v vs ih =>
    by_cases hv : v ∈ Z <;> simp [hv, List.replicate_succ] at ih ⊢ <;> exact ih

private theorem inside_index_words_true_ticks (start count : ℕ) :
    insideIndexWords start (List.replicate count true) = (List.range' start count).map shoreSelectorIndex := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    simp [insideIndexWords, List.range'_succ, List.replicate_succ, ih]

private noncomputable def overlapSinkTicksMachine : PolyMachine :=
  composePolyMachines keepFrameContextMachine (mapWordMachine (fun inside => if inside then [] else [true]) [])

private theorem overlap_sink_ticks_machine_computes {n : ℕ} (Z : Finset (Fin n)) (payload : Word) :
    overlapSinkTicksMachine.computes (slackContextWord (vertexMask Z) payload)
      (List.replicate (shoreOutsidePositions Z).length true) := by
  have hTicks := map_word_machine_computes (fun inside => if inside then [] else [true]) [] (vertexMask Z)
  rw [List.append_nil, flat_map_outside_ticks] at hTicks
  exact compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes (vertexMask Z) payload) hTicks

private noncomputable def overlapSinkStrideMachine : PolyMachine :=
  composePolyMachines
    (composePolyMachines overlapSinkTicksMachine dropHeadMachine)
    (mapWordMachine (fun bit => [bit]) [false])

private theorem overlap_sink_stride_machine_computes {n : ℕ} (Z : Finset (Fin n)) (payload : Word) :
    overlapSinkStrideMachine.computes (slackContextWord (vertexMask Z) payload)
      (shoreSelectorIndex ((shoreOutsidePositions Z).length - 1)) := by
  let count := (shoreOutsidePositions Z).length
  let ticks := List.replicate count true
  have hTail : ticks.tail = List.replicate (count - 1) true := by
    change (List.replicate count true).tail = _
    cases count <;> simp [List.replicate_succ]
  have hDelim := map_word_machine_computes (fun bit => [bit]) [false] ticks.tail
  have hIdentity (bits : Word) : bits.flatMap (fun bit => [bit]) = bits := by
    induction bits with
    | nil => rfl
    | cons b bits ih => simp [ih]
  rw [hIdentity, hTail] at hDelim
  have hDrop := drop_head_machine_computes ticks
  rw [hTail] at hDrop
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (overlap_sink_ticks_machine_computes Z payload) hDrop) hDelim

private noncomputable def overlapSinkQueriesMachine : PolyMachine :=
  let shared := composePolyMachines (pairOutputMachine overlapSinkStrideMachine normalizedShoreMatrixMachine) stripPrefixMachine
  let offsets := composePolyMachines overlapSinkTicksMachine insideIndexMachine
  composePolyMachines (pairOutputMachine shared offsets) sharedBatchMachine

private theorem overlap_sink_queries_machine_computes {n : ℕ} (Z : Finset (Fin n)) (potential : Word)
    (rows : List (Finset (Fin n))) :
    let count := (shoreOutsidePositions Z).length
    overlapSinkQueriesMachine.computes
      (slackContextWord (vertexMask Z) (slackContextWord potential (maskMatrixWord (rows.map vertexMask))))
      (wordBatch ((List.range count).map fun i => stridedRowWord i (count - 1) (rows.map vertexMask))) := by
  intro count
  let table := maskMatrixWord (rows.map vertexMask)
  let payload := slackContextWord potential table
  let stride := shoreSelectorIndex (count - 1)
  let offsets := (List.range count).map shoreSelectorIndex
  have hStride := overlap_sink_stride_machine_computes Z payload
  have hTable := normalized_shore_matrix_machine_computes (vertexMask Z) potential (rows.map vertexMask)
  have hShared := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hStride hTable) (strip_prefix_machine_computes stride table)
  have hIndex := inside_index_machine_computes (List.replicate count true)
  rw [inside_index_words_true_ticks, ← List.range_eq_range'] at hIndex
  have hOffsets := compose_poly_machines_computes _ _ _ _ _ (overlap_sink_ticks_machine_computes Z payload) hIndex
  have hBroadcast := shared_batch_machine_computes (stride ++ table) offsets
  have hWord : sharedBatchWord (stride ++ table) offsets =
      wordBatch ((List.range count).map fun i => stridedRowWord i (count - 1) (rows.map vertexMask)) := by
    simp only [sharedBatchWord, offsets, List.map_map, Function.comp_def, table, stride, shoreSelectorIndex,
      stridedRowWord, List.append_assoc, List.cons_append, List.nil_append]
  rw [hWord] at hBroadcast
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hShared hOffsets) hBroadcast

private noncomputable def overlapSinkGroupsMachine : PolyMachine :=
  composePolyMachines overlapSinkQueriesMachine
    (batchMachine (composePolyMachines stridedRowMachine batchEntryMachine))

/-- Group the shore table by its outside vertex, retaining source order
within each group. Each group is one entry in the resulting batch. -/
private theorem overlap_sink_groups_machine_computes (wire : Word) {n : ℕ} (Z : Finset (Fin n))
    (potential : Word) (rows : List (Finset (Fin n)))
    (hRead : readNormalizedShoreReport wire = some ⟨n, Z, potential, rows⟩) :
    overlapSinkGroupsMachine.computes wire (wordBatch ((shoreOutsidePositions Z).map fun s =>
      maskMatrixWord ((shoreInsidePositions Z).map fun z =>
        vertexMask (slackShoreTableAt (slackFlowShorePairs Z) rows z s)))) := by
  let sinks := shoreOutsidePositions Z
  let count := sinks.length
  let group (s : Fin n) := maskMatrixWord ((shoreInsidePositions Z).map fun z =>
    vertexMask (slackShoreTableAt (slackFlowShorePairs Z) rows z s))
  let input (i : ℕ) := stridedRowWord i (count - 1) (rows.map vertexMask)
  let output (i : ℕ) := batchEntryWord (maskMatrixWord (stridedRows (count - 1) i (rows.map vertexMask)))
  let m := composePolyMachines stridedRowMachine batchEntryMachine
  obtain ⟨hLength, hWire⟩ := read_normalized_shore_report_sound wire Z potential rows hRead
  have hQueries := overlap_sink_queries_machine_computes Z potential rows
  rw [← hWire] at hQueries
  have hJobs (ranks : List ℕ) : List.Forall₂ m.computes (ranks.map input) (ranks.map output) := by
    induction ranks with
    | nil => exact .nil
    | cons i ranks ih =>
      exact .cons (compose_poly_machines_computes _ _ _ _ _
        (strided_row_machine_computes i (count - 1) (rows.map vertexMask)) (batch_entry_machine_computes _)) ih
  have hOrder : (List.range count).map output = (sinks.map group).map batchEntryWord := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, count]
    · intro i hi hj
      have hs : i < sinks.length := by simpa only [List.length_map, List.length_range, count] using hi
      simp only [List.getElem_map, List.getElem_range, output, group, count, sinks]
      rw [strided_sink_rows Z rows hLength i hs]
  have hCompute := batch_machine_computes m _ _ (hJobs (List.range count))
  rw [hOrder] at hCompute
  have hBatch : ((sinks.map group).map batchEntryWord).flatten = wordBatch (sinks.map group) := by
    simp only [wordBatch, List.flatten_eq_flatMap, List.flatMap_map, id_eq]
  rw [hBatch] at hCompute
  exact compose_poly_machines_computes _ _ _ _ _ hQueries hCompute

private noncomputable def overlapAdjacencyRowMachine : PolyMachine :=
  composePolyMachines (addWordPrefixMachine [true, false])
    (composePolyMachines reachabilityMachine (mapWordMachine (fun bit => [true, bit]) [false]))

private theorem overlap_adjacency_row_machine_computes (table : List Word) (column : Word)
    (h : ∀ row ∈ table, row.length = column.length) :
    overlapAdjacencyRowMachine.computes (maskRowWord column ++ maskMatrixWord table)
      (maskRowWord (maskStep table column)) := by
  exact compose_poly_machines_computes _ _ _ _ _
    (add_word_prefix_machine_computes [true, false] _)
    (compose_poly_machines_computes _ _ _ _ _ (reachability_machine_computes_rectangular table column h)
      (map_word_machine_computes (fun bit => [true, bit]) [false] (maskStep table column)))

private noncomputable def overlapAdjacencyMachine : PolyMachine :=
  composePolyMachines (composePolyMachines (framePolyMachine (compareJobMachine none) false) sharedBatchMachine)
    (batchMachine overlapAdjacencyRowMachine)

/-- Form the adjacency matrix by testing which pairs of vertex columns
have a common true bit. Each test uses one rectangular reachability pass. -/
private theorem overlap_adjacency_machine_computes (columns : List Word) (width : ℕ)
    (h : ∀ column ∈ columns, column.length = width) :
    overlapAdjacencyMachine.computes (maskMatrixWord columns)
      (maskMatrixWord (columns.map (maskStep columns))) := by
  let matrix := maskMatrixWord columns
  let prefixes := columns.map maskRowWord
  let input (column : Word) := maskRowWord column ++ matrix
  let output (column : Word) := maskRowWord (maskStep columns column)
  have hSplit := compare_job_machine_computes none columns
  rw [comparison_job_words_unmarked] at hSplit
  have hBroadcast : sharedBatchMachine.computes (slackContextWord matrix (wordBatch prefixes))
      (wordBatch (columns.map input)) := by
    simpa only [sharedBatchWord, prefixes, input, List.map_map, Function.comp_def] using
      shared_batch_machine_computes matrix prefixes
  have hEntries (xs : List Word) (hx : ∀ column ∈ xs, column ∈ columns) :
      List.Forall₂ overlapAdjacencyRowMachine.computes (xs.map input) (xs.map output) := by
    induction xs with
    | nil => exact .nil
    | cons c xs ih =>
      have hc := h c (hx c List.mem_cons_self)
      exact .cons (overlap_adjacency_row_machine_computes columns c
        (fun row hr => (h row hr).trans hc.symm)) (ih fun row hr => hx row (List.mem_cons_of_mem c hr))
  have hFinish : (batchMachine overlapAdjacencyRowMachine).computes (wordBatch (columns.map input))
      (maskMatrixWord (columns.map (maskStep columns))) := by
    simpa only [maskMatrixWord, output, List.flatten_eq_flatMap, List.flatMap_map, id_eq] using
      batch_machine_computes overlapAdjacencyRowMachine _ _ (hEntries columns fun _ hc => hc)
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _
      (frame_machine_retains_input _ matrix (wordBatch prefixes) hSplit) hBroadcast) hFinish

private def overlapPieceColumn {n : ℕ} (pieces : List (Finset (Fin n))) (v : Fin n) : Word :=
  pieces.map fun A => decide (v ∈ A)

private def overlapPieceAdjacent {n : ℕ} (pieces : List (Finset (Fin n))) (v w : Fin n) : Bool :=
  pieces.any fun A => decide (v ∈ A ∧ w ∈ A)

private theorem mask_product_piece_columns {n : ℕ} (pieces : List (Finset (Fin n))) (v w : Fin n) :
    maskProduct (overlapPieceColumn pieces v) (overlapPieceColumn pieces w) = overlapPieceAdjacent pieces v w := by
  induction pieces with
  | nil => rfl
  | cons A pieces ih =>
    simp only [maskProduct, overlapPieceColumn, overlapPieceAdjacent, List.map_cons, List.zipWith_cons_cons,
      List.any_cons, id_eq] at ih ⊢
    rw [ih]
    by_cases hv : v ∈ A <;> by_cases hw : w ∈ A <;> simp [hv, hw]

private theorem overlap_adjacency_columns_compute {n : ℕ} (pieces : List (Finset (Fin n))) :
    overlapAdjacencyMachine.computes (maskMatrixWord (List.ofFn (overlapPieceColumn pieces)))
      (maskMatrixWord (adjacencyRows (overlapPieceAdjacent pieces))) := by
  let columns := List.ofFn (overlapPieceColumn pieces)
  have hSize (column : Word) (hc : column ∈ columns) : column.length = pieces.length := by
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hc
    exact List.length_map _
  have hRows : columns.map (maskStep columns) = adjacencyRows (overlapPieceAdjacent pieces) := by
    simp only [columns, adjacencyRows, maskStep, List.map_ofFn, Function.comp_def,
      mask_product_piece_columns, overlapPieceAdjacent, and_comm]
    rfl
  rw [← hRows]
  exact overlap_adjacency_machine_computes columns pieces.length hSize

private def overlapSinkPieces {n : ℕ} (Z : Finset (Fin n)) (M : Fin n → Fin n → Finset (Fin n)) (s : Fin n) :
    List (Finset (Fin n)) :=
  (shoreInsidePositions Z).map fun z => M z s

private def overlapPieceGrowth {n : ℕ} (Z : Finset (Fin n)) (M : Fin n → Finset (Fin n)) (A : Finset (Fin n)) :
    Finset (Fin n) :=
  (Z.filter fun z => (M z ∩ A).Nonempty).biUnion M

private theorem overlap_piece_adjacency_grows {n : ℕ} (Z : Finset (Fin n))
    (M : Fin n → Fin n → Finset (Fin n)) (s : Fin n) (A : Finset (Fin n)) (v : Fin n) :
    (∃ w, overlapPieceAdjacent (overlapSinkPieces Z M s) v w = true ∧ w ∈ A) ↔
      v ∈ overlapPieceGrowth Z (fun z => M z s) A := by
  simp only [overlapPieceAdjacent, List.any_eq_true, overlapSinkPieces, List.mem_map, shoreInsidePositions,
    List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, overlapPieceGrowth, mem_biUnion, mem_filter]
  constructor
  · rintro ⟨w, ⟨P, ⟨z, hz, rfl⟩, hv, hw⟩, ha⟩
    exact ⟨z, ⟨hz, ⟨w, mem_inter.mpr ⟨hw, ha⟩⟩⟩, hv⟩
  · rintro ⟨z, ⟨hz, w, hw⟩, hv⟩
    exact ⟨w, ⟨M z s, ⟨z, hz, rfl⟩, hv, (mem_inter.mp hw).1⟩, (mem_inter.mp hw).2⟩

private theorem overlap_piece_growth_supported {n : ℕ} (Z : Finset (Fin n))
    (M : Fin n → Finset (Fin n)) (A : Finset (Fin n)) :
    overlapPieceGrowth Z M A ⊆ Z.biUnion M := by
  intro v hv
  obtain ⟨z, hz, h⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨z, (mem_filter.mp hz).1, h⟩

private theorem overlap_piece_growth_eq {n : ℕ} (Z : Finset (Fin n)) (M : Fin n → Finset (Fin n))
    (A : Finset (Fin n)) (hA : A ⊆ Z.biUnion M) :
    extendByIntersecting Z M A = overlapPieceGrowth Z M A := by
  unfold extendByIntersecting
  apply union_eq_right.mpr
  intro v hv
  obtain ⟨z, hz, hvz⟩ := mem_biUnion.mp (hA hv)
  exact mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨hz, ⟨v, mem_inter.mpr ⟨hvz, hv⟩⟩⟩, hvz⟩

/-- Every reached vertex lies in a piece. On those vertices the common-piece
test already supplies the diagonal edges used by overlap expansion. -/
private theorem overlap_piece_growth_iterates {n : ℕ} (Z : Finset (Fin n)) (M : Fin n → Finset (Fin n))
    (A : Finset (Fin n)) (hA : A ⊆ Z.biUnion M) (rounds : ℕ) :
    (overlapPieceGrowth Z M)^[rounds] A = (extendByIntersecting Z M)^[rounds] A := by
  induction rounds generalizing A with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, overlap_piece_growth_eq Z M A hA]
    exact ih _ (overlap_piece_growth_supported Z M A)

private theorem overlap_shore_from_piece_adjacency {n : ℕ} (Z : Finset (Fin n))
    (M : Fin n → Fin n → Finset (Fin n)) (z s : Fin n) (hz : z ∈ Z) :
    reachabilityMachine.computes
      (reachabilityWord n (adjacencyRows (overlapPieceAdjacent (overlapSinkPieces Z M s))) (vertexMask (M z s)))
      (vertexMask (overlapShore Z M z s)) := by
  have hA : M z s ⊆ Z.biUnion (fun i => M i s) := fun v hv => mem_biUnion.mpr ⟨z, hz, hv⟩
  have hReach := adjacency_reachability_computes _ _ (overlap_piece_adjacency_grows Z M s) (M z s) n
  rw [overlap_piece_growth_iterates Z (fun i => M i s) _ hA n] at hReach
  simpa only [overlapShore, Fintype.card_fin] using hReach

private noncomputable def padTaggedRowsMachine : PolyMachine :=
  composePolyMachines (compareJobMachine none) (batchMachine (addWordPrefixMachine [true, false]))

private theorem pad_tagged_rows_machine_computes (rows : List Word) :
    padTaggedRowsMachine.computes (maskMatrixWord rows) (maskMatrixWord (rows.map (false :: ·))) := by
  have hSplit := compare_job_machine_computes none rows
  rw [comparison_job_words_unmarked] at hSplit
  have hEntries (xs : List Word) : List.Forall₂ (addWordPrefixMachine [true, false]).computes
      (xs.map maskRowWord) (xs.map fun row => maskRowWord (false :: row)) := by
    induction xs with
    | nil => exact .nil
    | cons row xs ih => exact .cons (add_word_prefix_machine_computes [true, false] (maskRowWord row)) ih
  have hPad := batch_machine_computes _ _ _ (hEntries rows)
  simp only [List.flatten_eq_flatMap, List.flatMap_map, id_eq] at hPad
  have hEncoded : maskMatrixWord (rows.map (false :: ·)) = rows.flatMap (fun row => maskRowWord (false :: row)) :=
    List.flatMap_map _ _ _
  rw [hEncoded]
  exact compose_poly_machines_computes _ _ _ _ _ hSplit hPad

private theorem selectors_after_false_values (start count : ℕ) :
    selectorsAfter 0 start (List.replicate count false) = (List.range' start count).map (columnPairSelector false 0) := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    simp only [List.replicate_succ, selectorsAfter, Bool.false_eq_true, ite_false, List.range'_succ,
      Nat.add_one, List.map_cons, ih]

private noncomputable def transposeColumnQueriesMachine : PolyMachine :=
  composePolyMachines
    (composePolyMachines (mapWordMachine (fun _ => [false]) []) (addWordPrefixMachine [false, true]))
    selectorScanMachine

private theorem transpose_column_queries_machine_computes (sizing : Word) :
    transposeColumnQueriesMachine.computes sizing
      (wordBatch ((List.range sizing.length).map (columnPairSelector false 0))) := by
  have hFalse (w : Word) : w.flatMap (fun _ => [false]) = List.replicate w.length false := by
    induction w with
    | nil => rfl
    | cons b w ih => simp only [List.flatMap_cons, List.singleton_append, ih, List.length_cons, List.replicate_succ]
  have hMap := map_word_machine_computes (fun _ => [false]) [] sizing
  rw [List.append_nil, hFalse] at hMap
  let ticks := List.replicate sizing.length false
  have hScan := selector_scan_machine_computes [] ticks
  simp only [List.length_nil, List.nil_append, selectorsBefore, selectors_after_false_values,
    ticks, ← List.range_eq_range'] at hScan
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hMap (add_word_prefix_machine_computes [false, true] ticks))
    hScan

private noncomputable def transposeTaggedRowsMachine : PolyMachine :=
  let pad := composePolyMachines takeFramePayloadMachine padTaggedRowsMachine
  let selectors := composePolyMachines keepFrameContextMachine transposeColumnQueriesMachine
  composePolyMachines (composePolyMachines (pairOutputMachine pad selectors) sharedBatchMachine)
    (batchMachine (columnPairMachine (fun _ second => second)))

private theorem transpose_tagged_rows_machine_computes (sizing : Word) (rows : List Word)
    (hSize : ∀ row ∈ rows, row.length = sizing.length) :
    transposeTaggedRowsMachine.computes (slackContextWord sizing (maskMatrixWord rows))
      (maskMatrixWord ((List.range sizing.length).map fun i => rows.map fun row => row[i]?.getD false)) := by
  let width := sizing.length
  let padded := rows.map (false :: ·)
  let selectors := (List.range width).map (columnPairSelector false 0)
  let test : Bool → Bool → Bool := fun _ second => second
  let input (i : ℕ) := columnPairWord false 0 i padded
  let output (i : ℕ) := maskRowWord (rows.map fun row => row[i]?.getD false)
  have hPad := compose_poly_machines_computes _ _ _ _ _
    (take_frame_payload_computes sizing (maskMatrixWord rows)) (pad_tagged_rows_machine_computes rows)
  have hQueries := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes sizing (maskMatrixWord rows))
    (transpose_column_queries_machine_computes sizing)
  have hBroadcast : sharedBatchMachine.computes (slackContextWord (maskMatrixWord padded) (wordBatch selectors))
      (wordBatch ((List.range width).map input)) := by
    simpa only [sharedBatchWord, selectors, List.map_map, Function.comp_def, column_pair_selector_append, input] using
      shared_batch_machine_computes (maskMatrixWord padded) selectors
  have hColumn (i : ℕ) (hi : i < width) : (columnPairMachine test).computes (input i) (output i) := by
    have hBound (row : Word) (hr : row ∈ padded) : 0 + i + 1 < row.length := by
      obtain ⟨original, ho, rfl⟩ := List.mem_map.mp hr
      simp only [List.length_cons, hSize original ho, Nat.zero_add]
      exact Nat.succ_lt_succ hi
    have hOut : padded.map (columnPairValue test false 0 i) = rows.map (fun row => row[i]?.getD false) := by
      simp only [padded, List.map_map, Function.comp_def, columnPairValue, columnPairTest, Bool.false_eq_true,
        ite_false, test, Nat.zero_add, List.getElem?_cons_succ]
    change (columnPairMachine test).computes (input i) (maskRowWord (rows.map fun row => row[i]?.getD false))
    rw [← hOut]
    exact column_pair_machine_computes test false 0 i padded hBound
  have hEntries (xs : List ℕ) (hs : ∀ i ∈ xs, i < width) :
      List.Forall₂ (columnPairMachine test).computes (xs.map input) (xs.map output) := by
    induction xs with
    | nil => exact .nil
    | cons i xs ih =>
      exact .cons (hColumn i (hs i List.mem_cons_self)) (ih fun j hj => hs j (List.mem_cons_of_mem i hj))
  have hFinish := batch_machine_computes _ _ _
    (hEntries (List.range width) fun i hi => List.mem_range.mp hi)
  simp only [List.flatten_eq_flatMap, List.flatMap_map, id_eq, output] at hFinish
  have hEncoded : maskMatrixWord ((List.range sizing.length).map fun i => rows.map fun row => row[i]?.getD false) =
      (List.range width).flatMap (fun i => maskRowWord (rows.map fun row => row[i]?.getD false)) :=
    List.flatMap_map _ _ _
  rw [hEncoded]
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hPad hQueries) hBroadcast) hFinish

/-- Recover all vertex columns of a sink's shore table. A dummy first bit
lets the existing column-pair machine read each real column in order. -/
private theorem transpose_shore_rows_machine_computes {n : ℕ} (sizing : Word) (hs : sizing.length = n)
    (pieces : List (Finset (Fin n))) :
    transposeTaggedRowsMachine.computes (slackContextWord sizing (maskMatrixWord (pieces.map vertexMask)))
      (maskMatrixWord (List.ofFn (overlapPieceColumn pieces))) := by
  have hWidth (row : Word) (hr : row ∈ pieces.map vertexMask) : row.length = sizing.length := by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
    rw [hs]
    exact List.length_ofFn
  have hColumns : ((List.range sizing.length).map fun i => (pieces.map vertexMask).map fun row => row[i]?.getD false) =
      List.ofFn (overlapPieceColumn pieces) := by
    rw [hs]
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, List.length_ofFn]
    · intro i hi hj
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, overlapPieceColumn, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro A _
      exact vertex_mask_get A ⟨i, by simpa only [List.length_ofFn] using hj⟩
  rw [← hColumns]
  exact transpose_tagged_rows_machine_computes sizing _ hWidth

private noncomputable def overlapGroupAdjacencyMachine : PolyMachine :=
  composePolyMachines transposeTaggedRowsMachine overlapAdjacencyMachine

private theorem overlap_group_adjacency_machine_computes {n : ℕ} (sizing : Word) (hs : sizing.length = n)
    (pieces : List (Finset (Fin n))) :
    overlapGroupAdjacencyMachine.computes (slackContextWord sizing (maskMatrixWord (pieces.map vertexMask)))
      (maskMatrixWord (adjacencyRows (overlapPieceAdjacent pieces))) :=
  compose_poly_machines_computes _ _ _ _ _ (transpose_shore_rows_machine_computes sizing hs pieces)
    (overlap_adjacency_columns_compute pieces)

private noncomputable def overlapRoundsMachine : PolyMachine :=
  composePolyMachines keepFrameContextMachine (mapWordMachine (fun _ => [true]) [false])

private theorem overlap_rounds_machine_computes (sizing table : Word) :
    overlapRoundsMachine.computes (slackContextWord sizing table) (shoreSelectorIndex sizing.length) := by
  have hTicks (w : Word) : w.flatMap (fun _ => [true]) = List.replicate w.length true := by
    induction w with
    | nil => rfl
    | cons b w ih => simp only [List.flatMap_cons, List.singleton_append, ih, List.length_cons, List.replicate_succ]
  have hHeader := map_word_machine_computes (fun _ => [true]) [false] sizing
  rw [hTicks] at hHeader
  exact compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes sizing table) hHeader

private noncomputable def overlapGroupTaskMachine : PolyMachine :=
  let entries := composePolyMachines takeFramePayloadMachine (compareJobMachine none)
  let withAdjacency := composePolyMachines (pairOutputMachine overlapGroupAdjacencyMachine entries) sharedBatchMachine
  composePolyMachines (pairOutputMachine overlapRoundsMachine withAdjacency) prefixBatchMachine

private theorem overlap_group_task_machine_computes {n : ℕ} (sizing : Word) (hs : sizing.length = n)
    (pieces : List (Finset (Fin n))) :
    overlapGroupTaskMachine.computes (slackContextWord sizing (maskMatrixWord (pieces.map vertexMask)))
      (wordBatch (pieces.map fun A => reachabilityWord n (adjacencyRows (overlapPieceAdjacent pieces)) (vertexMask A))) := by
  let table := maskMatrixWord (pieces.map vertexMask)
  let adjacency := adjacencyRows (overlapPieceAdjacent pieces)
  let matrix := maskMatrixWord adjacency
  let init := (pieces.map vertexMask).map maskRowWord
  have hAdj := overlap_group_adjacency_machine_computes sizing hs pieces
  have hEntries := compare_job_machine_computes none (pieces.map vertexMask)
  rw [comparison_job_words_unmarked] at hEntries
  have hInit := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes sizing table) hEntries
  have hShared := shared_batch_machine_computes matrix init
  have hWithAdjacency := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hAdj hInit) hShared
  have hRounds := overlap_rounds_machine_computes sizing table
  have hPrefix := prefix_batch_machine_computes (shoreSelectorIndex sizing.length) (init.map (· ++ matrix))
  have hResult : wordBatch ((init.map (· ++ matrix)).map (shoreSelectorIndex sizing.length ++ ·)) =
      wordBatch (pieces.map fun A => reachabilityWord n adjacency (vertexMask A)) := by
    simp only [init, matrix, shoreSelectorIndex, reachabilityWord, hs, List.map_map, Function.comp_def,
      List.append_assoc, List.cons_append, List.nil_append]
  rw [hResult] at hPrefix
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hRounds hWithAdjacency) hPrefix

private noncomputable def tagMaskMachine : PolyMachine := mapWordMachine (fun bit => [true, bit]) [false]

private theorem tag_mask_machine_computes (w : Word) : tagMaskMachine.computes w (maskRowWord w) :=
  map_word_machine_computes _ _ w

private noncomputable def overlapGroupExpansionMachine : PolyMachine :=
  composePolyMachines overlapGroupTaskMachine (batchMachine (composePolyMachines reachabilityMachine tagMaskMachine))

/-- Expand every seed in a sink group using its computed adjacency matrix. -/
private theorem overlap_group_expansion_machine_computes {n : ℕ} (Z : Finset (Fin n))
    (M : Fin n → Fin n → Finset (Fin n)) (s : Fin n) (sizing : Word) (hs : sizing.length = n) :
    overlapGroupExpansionMachine.computes (slackContextWord sizing (maskMatrixWord ((overlapSinkPieces Z M s).map vertexMask)))
      (maskMatrixWord ((shoreInsidePositions Z).map fun z => vertexMask (overlapShore Z M z s))) := by
  let pieces := overlapSinkPieces Z M s
  let adj := adjacencyRows (overlapPieceAdjacent pieces)
  let input (z : Fin n) := reachabilityWord n adj (vertexMask (M z s))
  let output (z : Fin n) := maskRowWord (vertexMask (overlapShore Z M z s))
  have hTasks := overlap_group_task_machine_computes sizing hs pieces
  have hRun := batch_machine_on_entries (composePolyMachines reachabilityMachine tagMaskMachine)
    (shoreInsidePositions Z) input output (fun z hz => by
      have hzZ : z ∈ Z := of_decide_eq_true (List.mem_filter.mp hz).2
      exact compose_poly_machines_computes _ _ _ _ _ (overlap_shore_from_piece_adjacency Z M z s hzZ)
        (tag_mask_machine_computes (vertexMask (overlapShore Z M z s))))
  have hIn : wordBatch (pieces.map fun A => reachabilityWord n adj (vertexMask A)) =
      wordBatch ((shoreInsidePositions Z).map input) := by
    simp only [pieces, overlapSinkPieces, input, List.map_map, Function.comp_def]
  have hOut : (shoreInsidePositions Z).flatMap output =
      maskMatrixWord ((shoreInsidePositions Z).map fun z => vertexMask (overlapShore Z M z s)) := by
    simp only [output, maskMatrixWord, List.flatMap_map]
  rw [hIn] at hTasks
  rw [hOut] at hRun
  exact compose_poly_machines_computes _ _ _ _ _ hTasks hRun

private def sinkMajorOverlapRows {n : ℕ} (Z : Finset (Fin n)) (M : Fin n → Fin n → Finset (Fin n)) :
    List (Finset (Fin n)) :=
  (shoreOutsidePositions Z).flatMap fun s => (shoreInsidePositions Z).map fun z => overlapShore Z M z s

private noncomputable def overlapExpandSinkGroupsMachine : PolyMachine :=
  let sizingEntry := composePolyMachines keepFrameContextMachine batchEntryMachine
  composePolyMachines (composePolyMachines (pairOutputMachine sizingEntry overlapSinkGroupsMachine) prefixBatchMachine)
    (batchMachine overlapGroupExpansionMachine)

private theorem overlap_expand_sink_groups_machine_computes (wire : Word) {n : ℕ} (Z : Finset (Fin n))
    (potential : Word) (rows : List (Finset (Fin n)))
    (hRead : readNormalizedShoreReport wire = some ⟨n, Z, potential, rows⟩) :
    let M := slackShoreTableAt (slackFlowShorePairs Z) rows
    overlapExpandSinkGroupsMachine.computes wire (maskMatrixWord ((sinkMajorOverlapRows Z M).map vertexMask)) := by
  intro M
  let sizing := vertexMask Z
  let table := maskMatrixWord (rows.map vertexMask)
  let field := slackContextWord potential table
  let group (s : Fin n) := maskMatrixWord ((overlapSinkPieces Z M s).map vertexMask)
  let input (s : Fin n) := slackContextWord sizing (group s)
  let output (s : Fin n) := maskMatrixWord ((shoreInsidePositions Z).map fun z => vertexMask (overlapShore Z M z s))
  have hSize : sizing.length = n := List.length_ofFn
  have hPrefix := keep_frame_context_machine_computes sizing field
  rw [← (read_normalized_shore_report_sound wire Z potential rows hRead).2] at hPrefix
  have hEntry := compose_poly_machines_computes _ _ _ _ _ hPrefix (batch_entry_machine_computes sizing)
  have hGroups : overlapSinkGroupsMachine.computes wire (wordBatch ((shoreOutsidePositions Z).map group)) := by
    dsimp only [group, overlapSinkPieces, M]
    simpa only [List.map_map, Function.comp_def] using overlap_sink_groups_machine_computes wire Z potential rows hRead
  have hBroadcast := prefix_batch_machine_computes (batchEntryWord sizing) ((shoreOutsidePositions Z).map group)
  have hPrep : wordBatch (((shoreOutsidePositions Z).map group).map (batchEntryWord sizing ++ ·)) =
      wordBatch ((shoreOutsidePositions Z).map input) := by
    simp only [List.map_map, Function.comp_def, input, batchEntryWord, slackContextWord, List.append_assoc, List.cons_append]
  rw [hPrep] at hBroadcast
  have hRun := batch_machine_on_entries overlapGroupExpansionMachine (shoreOutsidePositions Z) input output
    (fun s _ => overlap_group_expansion_machine_computes Z M s sizing hSize)
  have hEncoded : (shoreOutsidePositions Z).flatMap output =
      maskMatrixWord ((sinkMajorOverlapRows Z M).map vertexMask) := by
    simp only [output, sinkMajorOverlapRows, maskMatrixWord, List.map_flatMap, List.flatMap_assoc,
      List.flatMap_map, List.map_map, Function.comp_def]
  rw [hEncoded] at hRun
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hEntry hGroups) hBroadcast)
    hRun

private theorem untag_reachability_machine_computes (row : Word) :
    reachabilityMachine.computes (reachabilityWord 0 [] row) row := by
  let prepare := row.length + 1 + (row.length + 1) + (0 + 1)
  let finish := row.length + 1 + (row.length + 1) + (([] : Word).length + 1) + 1
  refine ⟨⟨⟨finish + prepare, ?_⟩, ?_⟩⟩
  · change runReach^[finish + prepare]
      (some (initList reachabilityTM ((reachabilityWord 0 [] row).map (Equiv.refl Bool).symm))) =
      some (haltList reachabilityTM (row.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, prepare, Function.iterate_add_apply (m := finish)]
    rw [reach_prepare [] 0 row]
    exact reach_finish [] row
  · have hIn : (reachabilityWord 0 [] row).length = 2 * row.length + 2 := by
      simp [reachabilityWord, maskMatrixWord, mask_row_word_length]
    simp only [reachabilityMachine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, hIn]
    dsimp only [finish, prepare, List.length_nil]
    omega

private noncomputable def untaggedMaskRowMachine : PolyMachine :=
  composePolyMachines (addWordPrefixMachine [false]) reachabilityMachine

private theorem untagged_mask_row_machine_computes (row : Word) :
    untaggedMaskRowMachine.computes (maskRowWord row) row := by
  have hRun := untag_reachability_machine_computes row
  simp only [reachabilityWord, maskMatrixWord, List.flatMap_nil, List.append_nil, List.replicate_zero, List.nil_append] at hRun
  exact compose_poly_machines_computes _ _ _ _ _ (add_word_prefix_machine_computes [false] (maskRowWord row)) hRun

private noncomputable def flattenTaggedMatrixMachine : PolyMachine :=
  composePolyMachines (compareJobMachine none) (batchMachine untaggedMaskRowMachine)

private theorem flatten_tagged_matrix_machine_computes (rows : List Word) :
    flattenTaggedMatrixMachine.computes (maskMatrixWord rows) rows.flatten := by
  have hSplit := compare_job_machine_computes none rows
  rw [comparison_job_words_unmarked] at hSplit
  have hFlat := batch_machine_on_entries untaggedMaskRowMachine rows maskRowWord id (fun r _ =>
    untagged_mask_row_machine_computes r)
  rw [List.flatten_eq_flatMap]
  exact compose_poly_machines_computes _ _ _ _ _ hSplit hFlat

private noncomputable def overlapComplementMachine : PolyMachine :=
  composePolyMachines keepFrameContextMachine (mapWordMachine (fun bit => [!bit]) [])

private theorem overlap_complement_machine_computes {n : ℕ} (Z : Finset (Fin n)) (field : Word) :
    overlapComplementMachine.computes (slackContextWord (vertexMask Z) field) (vertexMask Zᶜ) := by
  have hBits (w : Word) : w.flatMap (fun bit => [!bit]) = w.map (!·) := by
    induction w with
    | nil => rfl
    | cons bit w ih => simp only [List.flatMap_cons, List.singleton_append, List.map_cons, ih]
  have hMask : (vertexMask Z).map (!·) = vertexMask Zᶜ := by
    simp only [vertexMask, List.map_ofFn, Function.comp_def, Finset.mem_compl, decide_not]
  have hComp := map_word_machine_computes (fun bit => [!bit]) [] (vertexMask Z)
  rw [List.append_nil, hBits, hMask] at hComp
  exact compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes (vertexMask Z) field) hComp

private noncomputable def overlapRestoreInputMachine : PolyMachine :=
  pairOutputMachine overlapComplementMachine (composePolyMachines overlapExpandSinkGroupsMachine (frameTailMachine false))

private theorem overlap_restore_input_machine_computes (wire : Word) {n : ℕ} (Z : Finset (Fin n))
    (potential : Word) (rows : List (Finset (Fin n)))
    (hRead : readNormalizedShoreReport wire = some ⟨n, Z, potential, rows⟩) :
    let M := slackShoreTableAt (slackFlowShorePairs Z) rows
    overlapRestoreInputMachine.computes wire (slackContextWord (vertexMask Zᶜ)
      (slackContextWord [] (maskMatrixWord ((sinkMajorOverlapRows Z M).map vertexMask)))) := by
  intro M
  let matrix := maskMatrixWord ((sinkMajorOverlapRows Z M).map vertexMask)
  have hSide := overlap_complement_machine_computes Z (slackContextWord potential (maskMatrixWord (rows.map vertexMask)))
  rw [← (read_normalized_shore_report_sound wire Z potential rows hRead).2] at hSide
  have hExpand := overlap_expand_sink_groups_machine_computes wire Z potential rows hRead
  exact pair_output_machine_computes _ _ _ _ _ hSide
    (compose_poly_machines_computes _ _ _ _ _ hExpand (prepend_empty_frame_computes matrix))

private noncomputable def overlapSourceTableMachine : PolyMachine :=
  composePolyMachines (composePolyMachines overlapSinkQueriesMachine (batchMachine stridedRowMachine))
    flattenTaggedMatrixMachine

private theorem overlap_source_table_machine_computes {n : ℕ} (Z : Finset (Fin n))
    (M : Fin n → Fin n → Finset (Fin n)) :
    overlapSourceTableMachine.computes (slackContextWord (vertexMask Zᶜ)
      (slackContextWord [] (maskMatrixWord ((sinkMajorOverlapRows Z M).map vertexMask))))
      (overlapShoreTableWord Z M) := by
  let sinks := shoreOutsidePositions Z
  let sources := shoreInsidePositions Z
  let bits := (sinkMajorOverlapRows Z M).map vertexMask
  let count := sources.length
  let slice (i : ℕ) := stridedRows (count - 1) i bits
  let row (z : Fin n) := sinks.map fun s => vertexMask (overlapShore Z M z s)
  have hSources : shoreOutsidePositions Zᶜ = sources := by
    simp only [shoreOutsidePositions, shoreInsidePositions, Finset.mem_compl, not_not, sources]
  have hQueries := overlap_sink_queries_machine_computes Zᶜ [] (sinkMajorOverlapRows Z M)
  rw [hSources] at hQueries
  have hRead := batch_machine_on_entries stridedRowMachine (List.range count)
    (fun i => stridedRowWord i (count - 1) bits) (fun i => maskMatrixWord (slice i))
    (fun i _ => strided_row_machine_computes i (count - 1) bits)
  have hOrder : (List.range count).map slice = sources.map row := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, count]
    · intro i hi hj
      have hi' : i < sources.length := by simpa only [List.length_map, List.length_range, count] using hi
      simp only [List.getElem_map, List.getElem_range, slice, row, count]
      have hBits : bits = sinks.flatMap (fun s => sources.map fun z => vertexMask (overlapShore Z M z s)) := by
        simp only [bits, sinkMajorOverlapRows, List.map_flatMap, List.map_map, Function.comp_def, sources, sinks]
      rw [hBits]
      exact strided_rows_cartesian_at sinks sources i hi' (fun s z => vertexMask (overlapShore Z M z s))
  have hTagged : (List.range count).flatMap (fun i => maskMatrixWord (slice i)) =
      maskMatrixWord (sources.flatMap row) := by
    calc
      _ = ((List.range count).map slice).flatMap maskMatrixWord := (List.flatMap_map _ _ _).symm
      _ = _ := by
        rw [hOrder]
        simp only [maskMatrixWord, List.flatMap_map, List.flatMap_assoc]
  rw [hTagged] at hRead
  have hRaw : (sources.flatMap row).flatten = overlapShoreTableWord Z M := by
    simp only [sources, row, sinks, overlapShoreTableWord, overlapShoreOrder, shoreInsidePositions,
      shoreOutsidePositions, List.flatten_eq_flatMap, List.flatMap_assoc, List.flatMap_map, id_eq]
  have hFlatten := flatten_tagged_matrix_machine_computes (sources.flatMap row)
  rw [hRaw] at hFlatten
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hQueries hRead) hFlatten

private noncomputable def normalizedOverlapExpansionMachine : PolyMachine :=
  let header := pairOutputMachine keepFrameContextMachine (composePolyMachines takeFramePayloadMachine keepFrameContextMachine)
  let table := composePolyMachines overlapRestoreInputMachine overlapSourceTableMachine
  pairOutputMachine header table

/-- Expand the normalized shore table and restore the original pair order
for pruning. The potential is copied verbatim. -/
private theorem normalized_overlap_expansion_machine_computes (wire : Word) {n : ℕ} (Z : Finset (Fin n))
    (potential : Word) (rows : List (Finset (Fin n)))
    (hRead : readNormalizedShoreReport wire = some ⟨n, Z, potential, rows⟩) :
    let M := slackShoreTableAt (slackFlowShorePairs Z) rows
    normalizedOverlapExpansionMachine.computes wire
      (slackContextWord (slackContextWord (vertexMask Z) potential) (overlapShoreTableWord Z M)) := by
  intro M
  let mask := vertexMask Z
  let body := slackContextWord potential (maskMatrixWord (rows.map vertexMask))
  have hWire : wire = slackContextWord mask body := (read_normalized_shore_report_sound wire Z potential rows hRead).2
  have hMask := keep_frame_context_machine_computes mask body
  have hBody := take_frame_payload_computes mask body
  rw [← hWire] at hMask hBody
  have hPotential := compose_poly_machines_computes _ _ _ _ _ hBody
    (keep_frame_context_machine_computes potential (maskMatrixWord (rows.map vertexMask)))
  have hTable := compose_poly_machines_computes _ _ _ _ _
    (overlap_restore_input_machine_computes wire Z potential rows hRead) (overlap_source_table_machine_computes Z M)
  exact pair_output_machine_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hMask hPotential) hTable

private theorem slack_flow_report_machine_exists :
    ∃ emit : PolyMachine, ∀ wire report : Word, renderSlackFlowReport wire = some report → emit.computes wire report := by
  let prepare := composePolyMachines normalizeShoreReportMachine normalizedPruningTaskMachine
  have hPrepare : ∀ w packed : Word, prepareExpandedPruningReport w = some packed → prepare.computes w packed :=
    shore_preparer_from_normalized expandedPruningData normalizedPruningTaskMachine normalized_pruning_task_machine_computes
  obtain ⟨prune, hPrune⟩ : ∃ prune : PolyMachine,
      ∀ wire report : Word, renderExpandedSlackReport wire = some report → prune.computes wire report :=
    ⟨_, expanded_slack_report_from_preparer prepare hPrepare⟩
  let expand := composePolyMachines normalizeShoreReportMachine normalizedOverlapExpansionMachine
  refine ⟨composePolyMachines expand prune, ?_⟩
  intro wire report hRender
  unfold renderSlackFlowReport at hRender
  cases hContext : readSlackContext wire with
  | none => simp [hContext] at hRender
  | some framed =>
    obtain ⟨context, table⟩ := framed
    cases hLength : readUnaryLength context with
    | none => simp [hContext, hLength] at hRender
    | some header =>
      obtain ⟨n, rest⟩ := header
      cases hMask : readShoreMask n rest with
      | none => simp [hContext, hLength, hMask] at hRender
      | some decoded =>
        obtain ⟨Z, potential⟩ := decoded
        have hHeader : readSlackReportHeader context = some ⟨n, Z, potential⟩ := by
          simp only [readSlackReportHeader, hLength, Option.bind_some, hMask, Option.map_some]
        cases hTable : readWordList (readShoreMask n) (slackFlowShorePairs Z).length table with
        | none => simp [hContext, hLength, hMask, readSlackFlowCutFamily, hTable] at hRender
        | some data =>
          obtain ⟨rows, tail⟩ := data
          by_cases ht : tail = []
          · subst tail
            let M := slackShoreTableAt (slackFlowShorePairs Z) rows
            have hParsed : readExpandedSlackReport wire = some ⟨n, Z, potential, rows⟩ := by
              simp only [readExpandedSlackReport, hContext, Option.bind_some, hHeader, hTable, ite_true]
            obtain ⟨normalized, hNormalize, hNormalized⟩ :=
              normalize_read_expanded_report wire ⟨n, Z, potential, rows⟩ hParsed
            have hExpand := normalized_overlap_expansion_machine_computes normalized Z potential rows hNormalized
            rw [← read_slack_report_header_sound context Z potential hHeader] at hExpand
            have hExpanded := expanded_report_renders context potential Z M hHeader
            simp only [hContext, hLength, hMask, Option.bind_some, readSlackFlowCutFamily, hTable, Option.map_some,
              ite_true, Option.some.injEq] at hRender
            rw [← hRender]
            exact compose_poly_machines_computes _ _ _ _ _
              (compose_poly_machines_computes _ _ _ _ _ hNormalize hExpand) (hPrune _ _ hExpanded)
          · simp [hContext, hLength, hMask, readSlackFlowCutFamily, hTable, ht] at hRender

/-- Once the residual graph batch has been packed, the remaining
certificate recovery uses only verified machines. -/
private theorem slack_certificate_from_verified_report (pack : PolyMachine)
    (hPack : ∀ (G : Instance) (x : Point G) (Z : Shore G) (body : Word) (X : SlackFlowColumn G → ℚ),
      readSlackLPAssignment G body = some (X, []) →
      pack.computes (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) body)
        (slackContextWord (slackFlowReportContext G Z (slackPotentialFromAssignment G X))
          (slackFlowShoreBatchWord G x Z X))) :
    ∃ finish : PolyMachine, ∀ (G : Instance) (x : Point G) (Z : Shore G) (body report : Word),
      slackCertificateFromLPWord G x Z body = some report →
      finish.computes (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) body) report := by
  obtain ⟨emit, hEmit⟩ := slack_flow_report_machine_exists
  exact ⟨_, slack_certificate_from_batch_machines pack emit hPack hEmit⟩

end BoundedWeights.ExactLP
