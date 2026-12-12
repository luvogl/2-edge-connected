module

public import Solution.Optimization.ExactLP.Slack.BinaryLPRowSelection
public import Solution.Optimization.ExactLP.Slack.EllipsoidStateLookup
import all Solution.Optimization.ExactLP.Slack.BinaryLPRowSelection
import all Solution.Optimization.ExactLP.Slack.EllipsoidStateLookup
import Solution.Optimization.ExactLP.Imports

/-! # Preparing listed-row queries from the LP and the current ellipsoid -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private noncomputable def binaryLPRowCoordinateEntryMachine : PolyMachine :=
  let index := keepFrameContextMachine
  let payload := takeFramePayloadMachine
  let coefficients := composePolyMachines payload keepFrameContextMachine
  let state := composePolyMachines payload takeFramePayloadMachine
  let address := composePolyMachines index countFlagsMachine
  let lookup := composePolyMachines (concatenateOutputsMachine address coefficients) rationalLookupMachine
  let coefficient := composePolyMachines lookup binaryRationalWordOfRatMachine
  let center := composePolyMachines (pairOutputMachine index state) ellipsoidRationalSlotAtMachine
  composePolyMachines (pairOutputMachine coefficient center) batchEntryMachine

private theorem binary_lp_row_coordinate_entry_machine_computes {n outer step grid steps : ℕ}
    {s : RationalEllipsoidState n} (h : EllipsoidWireBounds s outer step grid) (hj : step ≤ steps)
    (coefficients : Fin n → ℚ) (axis : Fin n) :
    let width := ellipsoidSlotWidth grid outer steps
    let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
    let payload := slackContextWord ((List.ofFn coefficients).flatMap ratWord) state
    let coordinate := (binaryRationalWordOfRat (coefficients axis), ellipsoidCenterRationalWord grid width s axis)
    binaryLPRowCoordinateEntryMachine.computes (slackContextWord (unaryNatWord axis.val) payload)
      (batchEntryWord (binaryRationalPairWire coordinate)) := by
  let width := ellipsoidSlotWidth grid outer steps
  let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
  let values := List.ofFn coefficients
  let coefficientBits := values.flatMap ratWord
  let payload := slackContextWord coefficientBits state
  have hIndex := keep_frame_context_machine_computes (unaryNatWord axis.val) payload
  have hPayload := take_frame_payload_computes (unaryNatWord axis.val) payload
  have hAddress := compose_poly_machines_computes _ _ _ _ _ hIndex (count_unary_nat_word_machine_computes axis.val)
  have hTable := compose_poly_machines_computes _ _ _ _ _ hPayload (keep_frame_context_machine_computes coefficientBits state)
  have hi : axis.val < values.length := by simpa only [values, List.length_ofFn] using axis.isLt
  have hLookup := rational_lookup_machine_computes values axis.val hi
  have hCoefficient : values[axis.val] = coefficients axis := by simp only [values, List.getElem_ofFn]
  rw [hCoefficient] at hLookup
  have hGet := compose_poly_machines_computes _ _ _ _ _ (concatenate_outputs_machine_computes hAddress hTable) hLookup
  have hParse := binary_rational_word_of_rat_machine_computes (coefficients axis) []
  rw [List.append_nil] at hParse
  have hCoef := compose_poly_machines_computes _ _ _ _ _ hGet hParse
  have hState := compose_poly_machines_computes _ _ _ _ _ hPayload (take_frame_payload_computes coefficientBits state)
  have hCenter := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hIndex hState)
    (ellipsoid_center_at_machine_computes h hj axis)
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hCoef hCenter)
    (batch_entry_machine_computes
      (binaryRationalPairWire (binaryRationalWordOfRat (coefficients axis), ellipsoidCenterRationalWord grid width s axis)))

private def binaryListedRowQuery (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (x : Fin lp.1.length → BinaryRationalWord) (tolerance : ℚ) (row : Fin lp.2.length) : BinaryRationalRowQuery :=
  ⟨binaryRationalWordOfRat tolerance, binaryRationalWordOfRat (listedLPRhs lp row),
    List.ofFn (fun j => (binaryRationalWordOfRat (listedLPCoefficients lp hr row j), x j))⟩

private def binaryListedRowWire (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (x : Fin lp.1.length → BinaryRationalWord) (tolerance : ℚ) (row : Fin lp.2.length) : Word :=
  slackContextWord (BinaryLPRowRef.listed (columns := lp.1.length) row).label (binaryListedRowQuery lp hr x tolerance row).wire

private def binaryListedRowFieldsWord (lp : ListedRationalLP) (state : Word) (tolerance : ℚ) : Word :=
  slackContextWord (slackContextWord (unaryNatWord lp.1.length) ((listedLPRecords lp).flatMap ratWord))
    (slackContextWord state (ratWord tolerance))

private def binaryLPListedRowFieldsWord (lp : ListedRationalLP) (state : Word) : Word :=
  binaryListedRowFieldsWord lp state (feasibilityTolerance (listedLPWord lp).length)

private noncomputable def binaryLPListedRowEntryMachine : PolyMachine :=
  let index := keepFrameContextMachine
  let payload := takeFramePayloadMachine
  let layout := composePolyMachines payload keepFrameContextMachine
  let parameters := composePolyMachines payload takeFramePayloadMachine
  let state := composePolyMachines parameters keepFrameContextMachine
  let tolerance := composePolyMachines (composePolyMachines parameters takeFramePayloadMachine) binaryRationalWordOfRatMachine
  let addressed := composePolyMachines (pairOutputMachine index layout) unframeUnarySelectorMachine
  let row := composePolyMachines addressed listedLPRowAtMachine
  let rhs := composePolyMachines row binaryRationalWordOfRatMachine
  let coefficients := composePolyMachines row dropRationalMachine
  let count := composePolyMachines layout keepFrameContextMachine
  let pairs := composePolyMachines (pairOutputMachine count (pairOutputMachine coefficients state))
    (unaryIndexedBatchMachine binaryLPRowCoordinateEntryMachine)
  let query := pairOutputMachine tolerance (pairOutputMachine rhs pairs)
  let label := composePolyMachines (composePolyMachines index countFlagsMachine) (addWordPrefixMachine [false])
  composePolyMachines (pairOutputMachine label query) batchEntryMachine

private theorem binary_listed_row_entry_machine_computes {outer step grid steps : ℕ}
    (lp : ListedRationalLP) (hr : ListedLPRectangular lp) (tolerance : ℚ) {s : RationalEllipsoidState lp.1.length}
    (h : EllipsoidWireBounds s outer step grid) (hj : step ≤ steps) (row : Fin lp.2.length) :
    let width := ellipsoidSlotWidth grid outer steps
    let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
    let x := ellipsoidCenterRationalWord grid width s
    binaryLPListedRowEntryMachine.computes
      (slackContextWord (unaryNatWord row.val) (binaryListedRowFieldsWord lp state tolerance))
      (batchEntryWord (binaryListedRowWire lp hr x tolerance row)) := by
  let width := ellipsoidSlotWidth grid outer steps
  let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
  let x := ellipsoidCenterRationalWord grid width s
  let n := lp.1.length
  let ticks := unaryNatWord n
  let records := (listedLPRecords lp).flatMap ratWord
  let layout := slackContextWord ticks records
  let parameters := slackContextWord state (ratWord tolerance)
  let fields := binaryListedRowFieldsWord lp state tolerance
  let coefficient := listedLPCoefficients lp hr row
  let values := List.ofFn coefficient
  let coefficientBits := values.flatMap ratWord
  let rhs := listedLPRhs lp row
  have hRowWire : encodeListedLPRow lp.2[row.val] = ratWord rhs ++ coefficientBits := by
    change ratWord lp.2[row.val].1 ++ lp.2[row.val].2.flatMap ratWord =
      ratWord rhs ++ (List.ofFn (listedLPCoefficients lp hr row)).flatMap ratWord
    rw [listed_lp_row_coefficients lp hr row]
    rfl
  have hIndex := keep_frame_context_machine_computes (unaryNatWord row.val) fields
  have hFields := take_frame_payload_computes (unaryNatWord row.val) fields
  have hLayout := compose_poly_machines_computes _ _ _ _ _ hFields (keep_frame_context_machine_computes layout parameters)
  have hParameters := compose_poly_machines_computes _ _ _ _ _ hFields (take_frame_payload_computes layout parameters)
  have hState := compose_poly_machines_computes _ _ _ _ _ hParameters
    (keep_frame_context_machine_computes state (ratWord tolerance))
  have hToleranceBytes := compose_poly_machines_computes _ _ _ _ _ hParameters
    (take_frame_payload_computes state (ratWord tolerance))
  have hParseTolerance := binary_rational_word_of_rat_machine_computes tolerance []
  rw [List.append_nil] at hParseTolerance
  have hTolerance := compose_poly_machines_computes _ _ _ _ _ hToleranceBytes hParseTolerance
  have hAddress := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hIndex hLayout)
    (unframe_unary_selector_machine_computes row.val layout)
  have hRow := compose_poly_machines_computes _ _ _ _ _ hAddress (listed_lp_row_at_machine_computes lp hr row)
  rw [hRowWire] at hRow
  have hRhs := compose_poly_machines_computes _ _ _ _ _ hRow
    (binary_rational_word_of_rat_machine_computes rhs coefficientBits)
  have hCoefficients := compose_poly_machines_computes _ _ _ _ _ hRow (drop_rational_machine_computes rhs coefficientBits)
  have hCount := compose_poly_machines_computes _ _ _ _ _ hLayout (keep_frame_context_machine_computes ticks records)
  let pairOutput := fun j : Fin n => batchEntryWord (binaryRationalPairWire (binaryRationalWordOfRat (coefficient j), x j))
  have hPairBatch := unary_indexed_batch_machine_computes binaryLPRowCoordinateEntryMachine n
    (slackContextWord coefficientBits state) pairOutput
      (fun j => binary_lp_row_coordinate_entry_machine_computes h hj coefficient j)
  have hTerms : (List.finRange n).flatMap pairOutput =
      wordBatch ((List.ofFn (fun j => (binaryRationalWordOfRat (coefficient j), x j))).map binaryRationalPairWire) := by
    rw [List.ofFn_eq_map]
    simp only [wordBatch, List.map_map, List.flatMap_map, Function.comp_def, pairOutput, n]
  rw [hTerms] at hPairBatch
  have hPairs := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hCount (pair_output_machine_computes _ _ _ _ _ hCoefficients hState)) hPairBatch
  have hQuery := pair_output_machine_computes _ _ _ _ _ hTolerance (pair_output_machine_computes _ _ _ _ _ hRhs hPairs)
  have hBinaryIndex := compose_poly_machines_computes _ _ _ _ _ hIndex (count_unary_nat_word_machine_computes row.val)
  have hLabel := compose_poly_machines_computes _ _ _ _ _ hBinaryIndex (add_word_prefix_machine_computes [false] (natWord row.val))
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hLabel hQuery)
    (batch_entry_machine_computes (binaryListedRowWire lp hr x tolerance row))

private theorem binary_lp_listed_row_entry_machine_computes {outer step grid steps : ℕ}
    (lp : ListedRationalLP) (hr : ListedLPRectangular lp) {s : RationalEllipsoidState lp.1.length}
    (h : EllipsoidWireBounds s outer step grid) (hj : step ≤ steps) (row : Fin lp.2.length) :
    let width := ellipsoidSlotWidth grid outer steps
    let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
    let x := ellipsoidCenterRationalWord grid width s
    binaryLPListedRowEntryMachine.computes
      (slackContextWord (unaryNatWord row.val) (binaryLPListedRowFieldsWord lp state))
      (batchEntryWord (binaryLPRowWire lp hr x (.listed row))) :=
  binary_listed_row_entry_machine_computes lp hr (feasibilityTolerance (listedLPWord lp).length) h hj row

end BoundedWeights.ExactLP
