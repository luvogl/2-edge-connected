module

public import Solution.Optimization.ExactLP.Slack.BinaryLPBoxPreparation
public import Solution.Optimization.ExactLP.Slack.BinaryLPListedRowPreparation
import all Solution.Optimization.ExactLP.Slack.BinaryLPBoxPreparation
import all Solution.Optimization.ExactLP.Slack.BinaryLPListedRowPreparation
import Solution.Optimization.ExactLP.Imports

/-! # Building the row-selection batch from the encoded solver state -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def binaryLPQueryFieldsWord (lp : ListedRationalLP) (state : Word) : Word :=
  let L := (listedLPWord lp).length
  slackContextWord (listedLPFieldsWord lp)
    (slackContextWord state (slackContextWord (ratWord ((feasibilityBoxRadius L : ℚ) + 1)) (ratWord (feasibilityTolerance L))))

private noncomputable def binaryLPQueryFieldsMachine : PolyMachine :=
  let robust := takeFramePayloadMachine
  let lp := composePolyMachines robust keepFrameContextMachine
  let layout := composePolyMachines lp listedLPFieldsMachine
  let parameters := composePolyMachines robust takeFramePayloadMachine
  let radius := composePolyMachines parameters keepFrameContextMachine
  let tolerance := composePolyMachines (composePolyMachines parameters takeFramePayloadMachine) keepFrameContextMachine
  pairOutputMachine layout (pairOutputMachine keepFrameContextMachine (pairOutputMachine radius tolerance))

private theorem binary_lp_query_fields_machine_computes (lp : ListedRationalLP) (state : Word) :
    binaryLPQueryFieldsMachine.computes (slackContextWord state (robustFeasibilityInputWord lp))
      (binaryLPQueryFieldsWord lp state) := by
  let L := (listedLPWord lp).length
  let radius := ratWord ((feasibilityBoxRadius L : ℚ) + 1)
  let tolerance := ratWord (feasibilityTolerance L)
  let inner := ratWord (feasibilityInnerRadius L lp.1.length)
  let rest := slackContextWord tolerance inner
  let parameters := slackContextWord radius rest
  let robust := robustFeasibilityInputWord lp
  have hRobust := take_frame_payload_computes state robust
  have hLP := compose_poly_machines_computes _ _ _ _ _ hRobust (keep_frame_context_machine_computes (listedLPWord lp) parameters)
  have hLayout := compose_poly_machines_computes _ _ _ _ _ hLP (listed_lp_fields_machine_computes lp)
  have hParameters := compose_poly_machines_computes _ _ _ _ _ hRobust (take_frame_payload_computes (listedLPWord lp) parameters)
  have hRadius := compose_poly_machines_computes _ _ _ _ _ hParameters (keep_frame_context_machine_computes radius rest)
  have hTolerance := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hParameters (take_frame_payload_computes radius rest))
    (keep_frame_context_machine_computes tolerance inner)
  exact pair_output_machine_computes _ _ _ _ _ hLayout
    (pair_output_machine_computes _ _ _ _ _ (keep_frame_context_machine_computes state robust)
      (pair_output_machine_computes _ _ _ _ _ hRadius hTolerance))

private noncomputable def binaryLPBoxBatchMachine : PolyMachine :=
  let columns := composePolyMachines keepFrameContextMachine keepFrameContextMachine
  let state := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let constants := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let radius := composePolyMachines constants keepFrameContextMachine
  let entries := concatenateOutputsMachine (binaryLPBoxRowEntryMachine true) (binaryLPBoxRowEntryMachine false)
  composePolyMachines (pairOutputMachine columns (pairOutputMachine state radius)) (unaryIndexedBatchMachine entries)

private theorem binary_lp_box_batch_machine_computes {outer step grid steps : ℕ}
    (lp : ListedRationalLP) (hr : ListedLPRectangular lp) {s : RationalEllipsoidState lp.1.length}
    (h : EllipsoidWireBounds s outer step grid) (hj : step ≤ steps) :
    let width := ellipsoidSlotWidth grid outer steps
    let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
    let encode := binaryLPRowWire lp hr (ellipsoidCenterRationalWord grid width s)
    binaryLPBoxBatchMachine.computes (binaryLPQueryFieldsWord lp state)
      (wordBatch ((binaryLPBoxRefs (List.finRange lp.1.length)).map encode)) := by
  let width := ellipsoidSlotWidth grid outer steps
  let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
  let L := (listedLPWord lp).length
  let radius := ratWord ((feasibilityBoxRadius L : ℚ) + 1)
  let tolerance := ratWord (feasibilityTolerance L)
  let layout := listedLPFieldsWord lp
  let constants := slackContextWord radius tolerance
  let payload := slackContextWord state constants
  let encode := binaryLPRowWire lp hr (ellipsoidCenterRationalWord grid width s)
  have hLayout := keep_frame_context_machine_computes layout payload
  have hColumns := compose_poly_machines_computes _ _ _ _ _ hLayout
    (keep_frame_context_machine_computes (unaryNatWord lp.1.length)
      (slackContextWord (unaryNatWord lp.2.length) ((listedLPRecords lp).flatMap ratWord)))
  have hPayload := take_frame_payload_computes layout payload
  have hState := compose_poly_machines_computes _ _ _ _ _ hPayload (keep_frame_context_machine_computes state constants)
  have hConstants := compose_poly_machines_computes _ _ _ _ _ hPayload (take_frame_payload_computes state constants)
  have hRadius := compose_poly_machines_computes _ _ _ _ _ hConstants (keep_frame_context_machine_computes radius tolerance)
  let stepMachine := concatenateOutputsMachine (binaryLPBoxRowEntryMachine true) (binaryLPBoxRowEntryMachine false)
  let output := fun axis : Fin lp.1.length => batchEntryWord (encode (.box axis true)) ++ batchEntryWord (encode (.box axis false))
  have hEntries := unary_indexed_batch_machine_computes stepMachine lp.1.length (binaryLPBoxFieldsWord lp state) output
    (fun axis => concatenate_outputs_machine_computes
      (binary_lp_box_row_entry_machine_computes lp hr h hj axis true)
      (binary_lp_box_row_entry_machine_computes lp hr h hj axis false))
  have hOutput : (List.finRange lp.1.length).flatMap output =
      wordBatch ((binaryLPBoxRefs (List.finRange lp.1.length)).map encode) := by
    simp only [wordBatch, List.flatMap_map, binaryLPBoxRefs, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, output]
  rw [hOutput] at hEntries
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hColumns (pair_output_machine_computes _ _ _ _ _ hState hRadius)) hEntries

private noncomputable def binaryLPListedBatchMachine : PolyMachine :=
  let layout := keepFrameContextMachine
  let afterColumns := composePolyMachines layout takeFramePayloadMachine
  let rows := composePolyMachines afterColumns keepFrameContextMachine
  let records := composePolyMachines afterColumns takeFramePayloadMachine
  let rowFields := pairOutputMachine (composePolyMachines layout keepFrameContextMachine) records
  let payload := takeFramePayloadMachine
  let state := composePolyMachines payload keepFrameContextMachine
  let tolerance := composePolyMachines (composePolyMachines payload takeFramePayloadMachine) takeFramePayloadMachine
  let shared := pairOutputMachine rowFields (pairOutputMachine state tolerance)
  composePolyMachines (pairOutputMachine rows shared) (unaryIndexedBatchMachine binaryLPListedRowEntryMachine)

private def binaryListedQueryFieldsWord (lp : ListedRationalLP) (state : Word) (radius tolerance : ℚ) : Word :=
  slackContextWord (listedLPFieldsWord lp) (slackContextWord state (slackContextWord (ratWord radius) (ratWord tolerance)))

private theorem binary_listed_batch_machine_computes {outer step grid steps : ℕ}
    (lp : ListedRationalLP) (hr : ListedLPRectangular lp) (r t : ℚ) {s : RationalEllipsoidState lp.1.length}
    (h : EllipsoidWireBounds s outer step grid) (hj : step ≤ steps) :
    let width := ellipsoidSlotWidth grid outer steps
    let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
    let encode := fun row => binaryListedRowWire lp hr (ellipsoidCenterRationalWord grid width s) t row
    binaryLPListedBatchMachine.computes (binaryListedQueryFieldsWord lp state r t)
      (wordBatch ((List.finRange lp.2.length).map encode)) := by
  let width := ellipsoidSlotWidth grid outer steps
  let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
  let radius := ratWord r
  let tolerance := ratWord t
  let columns := unaryNatWord lp.1.length
  let rows := unaryNatWord lp.2.length
  let records := (listedLPRecords lp).flatMap ratWord
  let rest := slackContextWord rows records
  let layout := listedLPFieldsWord lp
  let constants := slackContextWord radius tolerance
  let payload := slackContextWord state constants
  let encode := fun row => binaryListedRowWire lp hr (ellipsoidCenterRationalWord grid width s) t row
  have hLayout := keep_frame_context_machine_computes layout payload
  have hColumns := compose_poly_machines_computes _ _ _ _ _ hLayout (keep_frame_context_machine_computes columns rest)
  have hRest := compose_poly_machines_computes _ _ _ _ _ hLayout (take_frame_payload_computes columns rest)
  have hRows := compose_poly_machines_computes _ _ _ _ _ hRest (keep_frame_context_machine_computes rows records)
  have hRecords := compose_poly_machines_computes _ _ _ _ _ hRest (take_frame_payload_computes rows records)
  have hRowFields := pair_output_machine_computes _ _ _ _ _ hColumns hRecords
  have hPayload := take_frame_payload_computes layout payload
  have hState := compose_poly_machines_computes _ _ _ _ _ hPayload (keep_frame_context_machine_computes state constants)
  have hConstants := compose_poly_machines_computes _ _ _ _ _ hPayload (take_frame_payload_computes state constants)
  have hTolerance := compose_poly_machines_computes _ _ _ _ _ hConstants (take_frame_payload_computes radius tolerance)
  have hShared := pair_output_machine_computes _ _ _ _ _ hRowFields (pair_output_machine_computes _ _ _ _ _ hState hTolerance)
  let output := fun row : Fin lp.2.length => batchEntryWord (encode row)
  have hEntries := unary_indexed_batch_machine_computes binaryLPListedRowEntryMachine lp.2.length
    (binaryListedRowFieldsWord lp state t) output
    (fun row => binary_listed_row_entry_machine_computes lp hr t h hj row)
  have hOutput : (List.finRange lp.2.length).flatMap output =
      wordBatch ((List.finRange lp.2.length).map encode) := by
    simp only [wordBatch, List.flatMap_map, output]
  rw [hOutput] at hEntries
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hRows hShared) hEntries

private theorem binary_lp_listed_batch_machine_computes {outer step grid steps : ℕ}
    (lp : ListedRationalLP) (hr : ListedLPRectangular lp) {s : RationalEllipsoidState lp.1.length}
    (h : EllipsoidWireBounds s outer step grid) (hj : step ≤ steps) :
    let width := ellipsoidSlotWidth grid outer steps
    let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
    let encode := binaryLPRowWire lp hr (ellipsoidCenterRationalWord grid width s)
    binaryLPListedBatchMachine.computes (binaryLPQueryFieldsWord lp state)
      (wordBatch (((List.finRange lp.2.length).map BinaryLPRowRef.listed).map encode)) := by
  dsimp only
  rw [List.map_map]
  exact binary_listed_batch_machine_computes lp hr ((feasibilityBoxRadius (listedLPWord lp).length : ℚ) + 1)
    (feasibilityTolerance (listedLPWord lp).length) h hj

private noncomputable def binaryLPQueryPreparationMachine : PolyMachine :=
  composePolyMachines binaryLPQueryFieldsMachine (concatenateOutputsMachine binaryLPBoxBatchMachine binaryLPListedBatchMachine)

/-- Prepare every query in the exact box-first order expected by the
violation selector. The center is read from the actual ellipsoid state. -/
private theorem binary_lp_query_preparation_machine_computes {outer step grid steps : ℕ}
    (lp : ListedRationalLP) (hr : ListedLPRectangular lp) {s : RationalEllipsoidState lp.1.length}
    (h : EllipsoidWireBounds s outer step grid) (hj : step ≤ steps) :
    let width := ellipsoidSlotWidth grid outer steps
    let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
    let x := ellipsoidCenterRationalWord grid width s
    binaryLPQueryPreparationMachine.computes (slackContextWord state (robustFeasibilityInputWord lp))
      (wordBatch ((binaryLPRowOrder lp.1.length lp.2.length).map (binaryLPRowWire lp hr x))) := by
  let width := ellipsoidSlotWidth grid outer steps
  let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
  have hFields := binary_lp_query_fields_machine_computes lp state
  have hBatch := concatenate_outputs_machine_computes
    (binary_lp_box_batch_machine_computes lp hr h hj) (binary_lp_listed_batch_machine_computes lp hr h hj)
  simpa only [binaryLPQueryPreparationMachine, binaryLPRowOrder, List.map_append, wordBatch, List.flatMap_append] using
    compose_poly_machines_computes _ _ _ _ _ hFields hBatch

end BoundedWeights.ExactLP
