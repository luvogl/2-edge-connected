module

public import Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Machines.Batch
import all Solution.Optimization.ExactLP.Machines.BinaryIndices
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Slack.LPCertificate
import all Solution.Optimization.ExactLP.Slack.ObjectiveCoordinateEncoding
import all Solution.Optimization.ExactLP.Slack.OperandLookup
import all Solution.Optimization.ExactLP.Slack.OptimizationReduction
import all Solution.Optimization.ExactLP.Slack.ResidualQueries

/-! # Reading columns of an encoded listed LP -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

/-- Column zero is the right-hand side. Subsequent columns are the matrix. -/
private def listedLPColumnWord (lp : ListedRationalLP) (column : ℕ) (encode : ℚ → Word) : Word :=
  lp.2.flatMap fun r => encode ((r.1 :: r.2)[column]?.getD 0)

private noncomputable def listedLPColumnEntryMachine (entry : PolyMachine) : PolyMachine :=
  let rank := keepFrameContextMachine
  let shared := takeFramePayloadMachine
  let column := composePolyMachines shared keepFrameContextMachine
  let layout := composePolyMachines shared takeFramePayloadMachine
  let row := composePolyMachines (composePolyMachines (pairOutputMachine rank layout)
    unframeUnarySelectorMachine) listedLPRowAtMachine
  composePolyMachines (composePolyMachines (concatenateOutputsMachine column row) rationalLookupMachine) entry

private theorem listed_lp_column_entry_machine_computes (entry : PolyMachine) (encode : ℚ → Word)
    (hEntry : ∀ q, entry.computes (ratWord q) (encode q))
    (lp : ListedRationalLP) (hr : ListedLPRectangular lp) (column : ℕ) (hc : column ≤ lp.1.length)
    (i : Fin lp.2.length) :
    let layout := slackContextWord (unaryNatWord lp.1.length) ((listedLPRecords lp).flatMap ratWord)
    (listedLPColumnEntryMachine entry).computes
      (slackContextWord (unaryNatWord i.val) (slackContextWord (natWord column) layout))
      (encode ((lp.2[i.val].1 :: lp.2[i.val].2)[column]?.getD 0)) := by
  let ticks := unaryNatWord lp.1.length
  let records := (listedLPRecords lp).flatMap ratWord
  let layout := slackContextWord ticks records
  let shared := slackContextWord (natWord column) layout
  let row := lp.2[i.val]
  let values := row.1 :: row.2
  have hcol : column < values.length := by
    have hwidth := hr row (List.getElem_mem i.isLt)
    simp only [values, List.length_cons, hwidth]
    omega
  have hIn := take_frame_payload_computes (unaryNatWord i.val) shared
  have hRank := keep_frame_context_machine_computes (unaryNatWord i.val) shared
  have hColumn := compose_poly_machines_computes _ _ _ _ _ hIn
    (keep_frame_context_machine_computes (natWord column) layout)
  have hLayout := compose_poly_machines_computes _ _ _ _ _ hIn
    (take_frame_payload_computes (natWord column) layout)
  have hAddr := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hRank hLayout)
    (unframe_unary_selector_machine_computes i.val layout)
  have hRow := compose_poly_machines_computes _ _ _ _ _ hAddr
    (listed_lp_row_at_machine_computes lp hr i)
  change PolyMachine.computes _ _ (values.flatMap ratWord) at hRow
  have hSelect := compose_poly_machines_computes _ _ _ _ _
    (concatenate_outputs_machine_computes hColumn hRow)
    (rational_lookup_machine_computes values column hcol)
  simpa only [listedLPColumnEntryMachine, shared, layout, ticks, records, values, row,
    List.getElem?_eq_getElem hcol, Option.getD_some] using
    compose_poly_machines_computes _ _ _ _ _ hSelect (hEntry values[column])

private noncomputable def listedLPColumnMachine (entry : PolyMachine) : PolyMachine :=
  let fields := takeFramePayloadMachine
  let width := composePolyMachines fields keepFrameContextMachine
  let remainder := composePolyMachines fields takeFramePayloadMachine
  let rows := composePolyMachines remainder keepFrameContextMachine
  let records := composePolyMachines remainder takeFramePayloadMachine
  let layout := pairOutputMachine width records
  let shared := pairOutputMachine keepFrameContextMachine layout
  composePolyMachines (pairOutputMachine rows shared) (unaryIndexedBatchMachine (listedLPColumnEntryMachine entry))

private theorem listed_lp_column_machine_computes (entry : PolyMachine) (encode : ℚ → Word)
    (hEntry : ∀ q, entry.computes (ratWord q) (encode q))
    (lp : ListedRationalLP) (hr : ListedLPRectangular lp) (column : ℕ) (hc : column ≤ lp.1.length) :
    (listedLPColumnMachine entry).computes
      (slackContextWord (natWord column) (listedLPFieldsWord lp)) (listedLPColumnWord lp column encode) := by
  let width := unaryNatWord lp.1.length
  let rows := unaryNatWord lp.2.length
  let records := (listedLPRecords lp).flatMap ratWord
  let remainder := slackContextWord rows records
  let layout := slackContextWord width records
  let fields := listedLPFieldsWord lp
  let shared := slackContextWord (natWord column) layout
  let output (i : Fin lp.2.length) := encode ((lp.2[i.val].1 :: lp.2[i.val].2)[column]?.getD 0)
  have hIndex := keep_frame_context_machine_computes (natWord column) fields
  have hFields := take_frame_payload_computes (natWord column) fields
  have hWidth := compose_poly_machines_computes _ _ _ _ _ hFields
    (keep_frame_context_machine_computes width remainder)
  have hRemainder := compose_poly_machines_computes _ _ _ _ _ hFields
    (take_frame_payload_computes width remainder)
  have hRows := compose_poly_machines_computes _ _ _ _ _ hRemainder
    (keep_frame_context_machine_computes rows records)
  have hRecords := compose_poly_machines_computes _ _ _ _ _ hRemainder
    (take_frame_payload_computes rows records)
  have hLayout := pair_output_machine_computes _ _ _ _ _ hWidth hRecords
  have hShared := pair_output_machine_computes _ _ _ _ _ hIndex hLayout
  have hBatch := unary_indexed_batch_machine_computes (listedLPColumnEntryMachine entry) lp.2.length
    shared output (fun i => listed_lp_column_entry_machine_computes entry encode hEntry lp hr column hc i)
  have hEq : (List.finRange lp.2.length).flatMap output = listedLPColumnWord lp column encode := by
    have h := List.ofFn_getElem_eq_map lp.2 (fun r => encode ((r.1 :: r.2)[column]?.getD 0))
    rw [List.ofFn_eq_map] at h
    exact congrArg List.flatten h
  rw [hEq] at hBatch
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hRows hShared) hBatch

private noncomputable def listedLPColumnBatchEntryMachine : PolyMachine :=
  let column := composePolyMachines keepFrameContextMachine countFlagsMachine
  let fields := takeFramePayloadMachine
  composePolyMachines (composePolyMachines (pairOutputMachine column fields)
    (listedLPColumnMachine (mapWordMachine (fun b => [b]) []))) batchEntryMachine

private theorem listed_lp_column_batch_entry_machine_computes (lp : ListedRationalLP)
    (hr : ListedLPRectangular lp) (i : Fin (lp.1.length + 1)) :
    listedLPColumnBatchEntryMachine.computes
      (slackContextWord (unaryNatWord i.val) (listedLPFieldsWord lp))
      (batchEntryWord (listedLPColumnWord lp i.val ratWord)) := by
  let fields := listedLPFieldsWord lp
  have hColumn := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (unaryNatWord i.val) fields)
    (count_unary_nat_word_machine_computes i.val)
  have hFields := take_frame_payload_computes (unaryNatWord i.val) fields
  have hId (q : ℚ) : (mapWordMachine (fun b => [b]) []).computes (ratWord q) (ratWord q) := by
    simpa using map_word_machine_computes (fun b => [b]) [] (ratWord q)
  have hRead := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hColumn hFields)
    (listed_lp_column_machine_computes _ ratWord hId lp hr i.val (Nat.le_of_lt_succ i.isLt))
  exact compose_poly_machines_computes _ _ _ _ _ hRead
    (batch_entry_machine_computes (listedLPColumnWord lp i.val ratWord))

private def listedLPTransposeWord (lp : ListedRationalLP) : Word :=
  wordBatch ((List.finRange (lp.1.length + 1)).map fun i => listedLPColumnWord lp i.val ratWord)

private noncomputable def listedLPTransposeMachine : PolyMachine :=
  let one := mapWordMachine (fun _ => []) (unaryNatWord 1)
  let count := unarySumMachine keepFrameContextMachine one
  composePolyMachines listedLPFieldsMachine
    (composePolyMachines (pairOutputMachine count (mapWordMachine (fun b => [b]) []))
      (unaryIndexedBatchMachine listedLPColumnBatchEntryMachine))

/-- Transpose all matrix columns, keeping the right-hand sides as column zero,
in time polynomial in the original listed matrix word. -/
private theorem listed_lp_transpose_machine_computes (lp : ListedRationalLP) (hr : ListedLPRectangular lp) :
    listedLPTransposeMachine.computes (listedLPWord lp) (listedLPTransposeWord lp) := by
  let fields := listedLPFieldsWord lp
  let n := lp.1.length
  let suffix := slackContextWord (unaryNatWord lp.2.length) ((listedLPRecords lp).flatMap ratWord)
  have hOne := constant_word_machine_computes fields (unaryNatWord 1)
  have hCount := unary_sum_machine_computes (keep_frame_context_machine_computes (unaryNatWord n) suffix)
    hOne
  have hKeep : (mapWordMachine (fun b => [b]) []).computes fields fields := by
    simpa using map_word_machine_computes (fun b => [b]) [] fields
  have hBatch := unary_indexed_batch_machine_computes listedLPColumnBatchEntryMachine (n + 1)
    fields (fun i => batchEntryWord (listedLPColumnWord lp i.val ratWord))
    (listed_lp_column_batch_entry_machine_computes lp hr)
  have hOut :
      (List.finRange (n + 1)).flatMap (fun i => batchEntryWord (listedLPColumnWord lp i.val ratWord)) =
        listedLPTransposeWord lp := by
    simp only [listedLPTransposeWord, wordBatch, List.flatMap_map, n]
  rw [hOut] at hBatch
  exact compose_poly_machines_computes _ _ _ _ _ (listed_lp_fields_machine_computes lp)
    (compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hCount hKeep) hBatch)

end BoundedWeights.ExactLP
