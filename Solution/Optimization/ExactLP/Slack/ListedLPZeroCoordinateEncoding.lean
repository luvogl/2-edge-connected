module

public import Solution.Optimization.ExactLP.Slack.ListedLPZeroCoordinate
public import Solution.Optimization.ExactLP.Slack.ObjectiveCoordinateEncoding
import all Solution.Optimization.ExactLP.Slack.ListedLPZeroCoordinate
import all Solution.Optimization.ExactLP.Slack.ObjectiveCoordinateEncoding
import Solution.Optimization.ExactLP.Imports

/-! # Encoding a zero coordinate for dimension padding -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private noncomputable def listedLPZeroCoordinateObjectiveMachine : PolyMachine :=
  let table := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let objective := composePolyMachines (pairOutputMachine keepFrameContextMachine table) takeRationalRecordsMachine
  composePolyMachines objective (addWordPrefixMachine (ratWord 0))

private theorem listed_lp_zero_coordinate_objective_machine_computes (lp : ListedRationalLP) :
    listedLPZeroCoordinateObjectiveMachine.computes (listedLPFieldsWord lp) ((listedLPZeroCoordinate lp).1.flatMap ratWord) := by
  let count := unaryNatWord lp.1.length
  let rows := lp.2.flatMap (fun r : ℚ × List ℚ => r.1 :: r.2)
  let table := (listedLPRecords lp).flatMap ratWord
  let rest := slackContextWord (unaryNatWord lp.2.length) table
  have hCount := keep_frame_context_machine_computes count rest
  have hTable := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes count rest)
    (take_frame_payload_computes (unaryNatWord lp.2.length) table)
  have hObjective := take_rational_records_machine_computes lp.1 (rows.flatMap ratWord)
  rw [← List.flatMap_append] at hObjective
  have hRead := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hCount hTable) hObjective
  exact compose_poly_machines_computes _ _ _ _ _ hRead
    (add_word_prefix_machine_computes (ratWord 0) (lp.1.flatMap ratWord))

private noncomputable def listedLPZeroCoordinateRowsMachine : PolyMachine :=
  let zeros := composePolyMachines keepFrameContextMachine (mapWordMachine (fun _ => ratWord 0) [])
  let positive := composePolyMachines zeros (addWordPrefixMachine (ratWord 0 ++ ratWord 1))
  let negative := composePolyMachines zeros (addWordPrefixMachine (ratWord 0 ++ ratWord (-1)))
  concatenateOutputsMachine positive negative

private theorem listed_lp_zero_coordinate_rows_machine_computes (lp : ListedRationalLP) :
    let zeros := List.replicate lp.1.length (0 : ℚ)
    listedLPZeroCoordinateRowsMachine.computes (listedLPFieldsWord lp)
      (encodeListedLPRow (0, 1 :: zeros) ++ encodeListedLPRow (0, (-1) :: zeros)) := by
  let count := unaryNatWord lp.1.length
  let zeros := List.replicate lp.1.length (0 : ℚ)
  let bits := zeros.flatMap ratWord
  let table := (listedLPRecords lp).flatMap ratWord
  have hCount := keep_frame_context_machine_computes count (slackContextWord (unaryNatWord lp.2.length) table)
  have hZeros := compose_poly_machines_computes _ _ _ _ _ hCount (constant_rational_encoding_from_ticks lp.1.length 0)
  have hRun := concatenate_outputs_machine_computes
    (compose_poly_machines_computes _ _ _ _ _ hZeros (add_word_prefix_machine_computes (ratWord 0 ++ ratWord 1) bits))
    (compose_poly_machines_computes _ _ _ _ _ hZeros (add_word_prefix_machine_computes (ratWord 0 ++ ratWord (-1)) bits))
  simpa only [listedLPZeroCoordinateRowsMachine, listedLPFieldsWord, count, table, encodeListedLPRow,
    List.flatMap_cons, List.append_assoc, bits, zeros] using hRun

private noncomputable def listedLPZeroCoordinateEncoder : PolyMachine :=
  let output := concatenateOutputsMachine liftedLPCountsMachine
    (concatenateOutputsMachine listedLPZeroCoordinateObjectiveMachine
      (concatenateOutputsMachine listedLPZeroCoordinateRowsMachine extendListedLPRowsMachine))
  composePolyMachines listedLPFieldsMachine output

private theorem listed_lp_zero_coordinate_encoder_computes (lp : ListedRationalLP) (hr : ListedLPRectangular lp) :
    listedLPZeroCoordinateEncoder.computes (listedLPWord lp) (listedLPWord (listedLPZeroCoordinate lp)) := by
  let zeros := List.replicate lp.1.length (0 : ℚ)
  have hOutput := concatenate_outputs_machine_computes (lifted_lp_counts_machine_computes lp)
    (concatenate_outputs_machine_computes (listed_lp_zero_coordinate_objective_machine_computes lp)
      (concatenate_outputs_machine_computes (listed_lp_zero_coordinate_rows_machine_computes lp)
        (extend_listed_lp_rows_machine_computes lp hr)))
  have hWire : (natWord (lp.1.length + 1) ++ natWord (lp.2.length + 2)) ++
      ((listedLPZeroCoordinate lp).1.flatMap ratWord ++
        ((encodeListedLPRow (0, 1 :: zeros) ++ encodeListedLPRow (0, (-1) :: zeros)) ++
          (lp.2.map (fun r => (r.1, 0 :: r.2))).flatMap encodeListedLPRow)) =
      listedLPWord (listedLPZeroCoordinate lp) := by
    simp only [listedLPWord, listedLPZeroCoordinate, List.length_cons, List.length_map,
      List.flatMap_cons, List.append_assoc, Nat.add_assoc, zeros]
  rw [hWire] at hOutput
  exact compose_poly_machines_computes _ _ _ _ _ (listed_lp_fields_machine_computes lp) hOutput

end BoundedWeights.ExactLP
