module

public import Solution.Optimization.ExactLP.Slack.ObjectiveCoordinateEncoding
import all Solution.Optimization.ExactLP.Slack.ObjectiveCoordinateEncoding
import Solution.Optimization.ExactLP.Imports

/-! # Unary-indexed batches and fixed-width slices -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private noncomputable def unarySelectorTicksMachine : PolyMachine :=
  composePolyMachines unaryLookupEntriesMachine unaryLengthMachine

private theorem unary_selector_ticks_machine_computes (index : ℕ) (rest : Word) :
    unarySelectorTicksMachine.computes (shoreSelectorIndex index ++ rest) (unaryNatWord index) := by
  have hCount := unary_length_machine_computes (List.replicate index false)
  rw [List.length_replicate] at hCount
  exact compose_poly_machines_computes _ _ _ _ _ (unary_lookup_entries_machine_computes index rest) hCount

private noncomputable def frameUnarySelectorMachine : PolyMachine :=
  pairOutputMachine unarySelectorTicksMachine dropUnaryHeaderMachine

private theorem frame_unary_selector_machine_computes (index : ℕ) (rest : Word) :
    frameUnarySelectorMachine.computes (shoreSelectorIndex index ++ rest) (slackContextWord (unaryNatWord index) rest) :=
  pair_output_machine_computes _ _ _ _ _ (unary_selector_ticks_machine_computes index rest)
    (drop_unary_header_machine_computes index rest)

private noncomputable def unaryIndexedBatchMachine (entry : PolyMachine) : PolyMachine :=
  let indices := composePolyMachines keepFrameContextMachine insideIndexMachine
  let jobs := composePolyMachines (pairOutputMachine takeFramePayloadMachine indices) sharedBatchMachine
  composePolyMachines jobs (batchMachine (composePolyMachines frameUnarySelectorMachine entry))

/-- Supply each index in order together with a shared framed payload. -/
private theorem unary_indexed_batch_machine_computes (entry : PolyMachine) (count : ℕ)
    (shared : Word) (output : Fin count → Word)
    (hEntry : ∀ i, entry.computes (slackContextWord (unaryNatWord i.val) shared) (output i)) :
    (unaryIndexedBatchMachine entry).computes (slackContextWord (unaryNatWord count) shared)
      ((List.finRange count).flatMap output) := by
  let indices := List.finRange count
  let labels := indices.map fun i => shoreSelectorIndex i.val
  let job := fun i : Fin count => shoreSelectorIndex i.val ++ shared
  have hCount := keep_frame_context_machine_computes (unaryNatWord count) shared
  have hShared := take_frame_payload_computes (unaryNatWord count) shared
  have hIndices := compose_poly_machines_computes _ _ _ _ _ hCount (unary_index_batch_machine_computes count)
  have hBroadcast : sharedBatchMachine.computes (slackContextWord shared (wordBatch labels))
      (wordBatch (indices.map job)) := by
    simpa only [sharedBatchWord, labels, List.map_map, Function.comp_def, job] using
      shared_batch_machine_computes shared labels
  have hJobs := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hShared hIndices)
    hBroadcast
  have hBatch := batch_machine_on_entries (composePolyMachines frameUnarySelectorMachine entry)
    indices job output (fun i _ => compose_poly_machines_computes _ _ _ _ _
      (frame_unary_selector_machine_computes i.val shared) (hEntry i))
  exact compose_poly_machines_computes _ _ _ _ _ hJobs hBatch

private noncomputable def unframeUnarySelectorMachine : PolyMachine :=
  let label := composePolyMachines keepFrameContextMachine (mapWordMachine (fun b => [b]) [false])
  concatenateOutputsMachine label takeFramePayloadMachine

private theorem unframe_unary_selector_machine_computes (index : ℕ) (rest : Word) :
    unframeUnarySelectorMachine.computes (slackContextWord (unaryNatWord index) rest) (shoreSelectorIndex index ++ rest) := by
  have hMap := map_word_machine_computes (fun b => [b]) [false] (unaryNatWord index)
  rw [List.flatMap_singleton'] at hMap
  have hLabel : (unaryNatWord index) ++ [false] = shoreSelectorIndex index := rfl
  rw [hLabel] at hMap
  exact concatenate_outputs_machine_computes
    (compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes (unaryNatWord index) rest) hMap)
    (take_frame_payload_computes (unaryNatWord index) rest)

private theorem frame_counted_prefix_machine_computes (front rest : Word) :
    unframeUnarySelectorMachine.computes
      (slackContextWord (unaryNatWord front.length) (front ++ rest)) (slackContextWord front rest) := by
  simpa only [shoreSelectorIndex, slackContextWord, List.append_assoc, List.singleton_append] using
    unframe_unary_selector_machine_computes front.length (front ++ rest)

private noncomputable def unaryWordBatchAtMachine : PolyMachine :=
  let skips := composePolyMachines keepFrameContextMachine (mapWordMachine (fun _ => [false]) [])
  let prepare := pairOutputMachine takeFramePayloadMachine skips
  let skip := wordFoldMachine (recordDropStepMachine takeFramePayloadMachine)
  composePolyMachines (composePolyMachines prepare skip) keepFrameContextMachine

/-- Retrieve one framed record by unary index, preserving the stored bytes. -/
private theorem unary_word_batch_at_machine_computes (entries : List Word) (i : ℕ) (hi : i < entries.length) :
    unaryWordBatchAtMachine.computes (slackContextWord (unaryNatWord i) (wordBatch entries)) entries[i] := by
  have hDrop (entry rest : Word) : takeFramePayloadMachine.computes (batchEntryWord entry ++ rest) rest := by
    simpa only [batchEntryWord, slackContextWord, List.append_assoc, List.cons_append, List.nil_append] using
      take_frame_payload_computes entry rest
  have hSkips := map_word_machine_computes (fun _ => [false]) [] (unaryNatWord i)
  have hCount : (unaryNatWord i).flatMap (fun _ => [false]) ++ [] = wordBatch (List.replicate i ([] : Word)) := by
    simp only [List.append_nil, word_batch_empty_entries, unaryNatWord, List.flatMap_replicate,
      List.flatten_replicate_singleton]
  rw [hCount] at hSkips
  have hPrepare := pair_output_machine_computes _ _ _ _ _
    (take_frame_payload_computes (unaryNatWord i) (wordBatch entries))
    (compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes (unaryNatWord i) (wordBatch entries)) hSkips)
  have hTrace := record_skip_trace takeFramePayloadMachine batchEntryWord hDrop entries [] i hi.le
  simp only [List.append_nil, List.drop_eq_getElem_cons hi, List.flatMap_cons] at hTrace
  have hSkip := word_fold_machine_computes_nonincreasing _ _ _ _ hTrace
  have hTake : keepFrameContextMachine.computes (batchEntryWord entries[i] ++ wordBatch (entries.drop (i + 1))) entries[i] := by
    simpa only [batchEntryWord, slackContextWord, List.append_assoc, List.cons_append, List.nil_append] using
      keep_frame_context_machine_computes entries[i] (wordBatch (entries.drop (i + 1)))
  exact compose_poly_machines_computes _ _ _ _ _ (compose_poly_machines_computes _ _ _ _ _ hPrepare hSkip) hTake

private noncomputable def sliceCountedWordMachine : PolyMachine :=
  let offset := keepFrameContextMachine
  let payload := takeFramePayloadMachine
  let length := composePolyMachines payload keepFrameContextMachine
  let record := composePolyMachines payload takeFramePayloadMachine
  let suffix := composePolyMachines (pairOutputMachine offset record)
    (composePolyMachines unframeUnarySelectorMachine takeFramePayloadMachine)
  composePolyMachines (pairOutputMachine length suffix)
    (composePolyMachines unframeUnarySelectorMachine keepFrameContextMachine)

/-- The counters specify how many bits to skip and how many to retain. -/
private theorem slice_counted_word_machine_computes (before data after : Word) :
    sliceCountedWordMachine.computes
      (slackContextWord (unaryNatWord before.length)
        (slackContextWord (unaryNatWord data.length) (before ++ (data ++ after)))) data := by
  let rest := slackContextWord (unaryNatWord data.length) (before ++ (data ++ after))
  have hOffset := keep_frame_context_machine_computes (unaryNatWord before.length) rest
  have hRest := take_frame_payload_computes (unaryNatWord before.length) rest
  have hLength := compose_poly_machines_computes _ _ _ _ _ hRest
    (keep_frame_context_machine_computes (unaryNatWord data.length) (before ++ (data ++ after)))
  have hRecord := compose_poly_machines_computes _ _ _ _ _ hRest
    (take_frame_payload_computes (unaryNatWord data.length) (before ++ (data ++ after)))
  have hSuffix := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hOffset hRecord)
    (compose_poly_machines_computes _ _ _ _ _
      (frame_counted_prefix_machine_computes before (data ++ after))
      (take_frame_payload_computes before (data ++ after)))
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hLength hSuffix)
    (compose_poly_machines_computes _ _ _ _ _
      (frame_counted_prefix_machine_computes data after) (keep_frame_context_machine_computes data after))

end BoundedWeights.ExactLP
