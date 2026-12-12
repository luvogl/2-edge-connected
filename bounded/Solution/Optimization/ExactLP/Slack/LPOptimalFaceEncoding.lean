module

public import Solution.Optimization.ExactLP.Slack.BinaryLPObjectiveValue
import all Solution.Optimization.ExactLP.Slack.BinaryLPObjectiveValue
import Solution.Optimization.ExactLP.Imports

/-! # Restricting an encoded LP to its optimal face -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open scoped Matrix

private noncomputable def lpOptimalFaceAndValueMachine : PolyMachine :=
  let input := mapWordMachine (fun b => [b]) []
  composePolyMachines (pairOutputMachine lpObjectiveValueMachine input)
    (pairOutputMachine listedLPObjectiveFloorEncoder keepFrameContextMachine)

private noncomputable def lpOptimalFaceMachine : PolyMachine :=
  composePolyMachines lpOptimalFaceAndValueMachine keepFrameContextMachine

private theorem listed_lp_optimal_face_feasible (lp : ListedRationalLP) (optimum values : List ℚ)
    (hOpt : ListedLPOptimal lp optimum) :
    ListedLPFeasible (listedLPObjectiveFloor lp (listedDot lp.1 optimum)) values ↔ ListedLPOptimal lp values := by
  rw [listed_lp_objective_floor_feasible]
  constructor
  · rintro ⟨hFeasible, hFloor⟩
    exact ⟨hFeasible, fun other hOther => (hOpt.2 other hOther).trans hFloor⟩
  · intro h
    exact ⟨h.1, h.2 optimum hOpt.1⟩

private theorem lp_optimal_face_and_value_machine_computes (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (hb : ListedLPBounded lp) (hf : ∃ values, ListedLPFeasible lp values) :
    ∃ optimum, ListedLPOptimal lp optimum ∧
      lpOptimalFaceAndValueMachine.computes (listedLPWord lp)
        (slackContextWord (listedLPWord (listedLPObjectiveFloor lp (listedDot lp.1 optimum)))
          (ratWord (listedDot lp.1 optimum))) := by
  obtain ⟨optimum, hOpt, hValue⟩ := lp_objective_value_machine_computes lp hr hb hf
  let target := listedDot lp.1 optimum
  have hCopy := map_word_machine_computes (fun b => [b]) [] (listedLPWord lp)
  rw [List.flatMap_singleton', List.append_nil] at hCopy
  exact ⟨optimum, hOpt, compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hValue hCopy)
    (pair_output_machine_computes _ _ _ _ _ (listed_lp_objective_floor_encoder_computes lp target)
      (keep_frame_context_machine_computes (ratWord target) (listedLPWord lp)))⟩

/-- Add the exact optimum as a lower bound, retaining precisely the
optimizing assignments as the feasible set. -/
private theorem lp_optimal_face_machine_computes (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (hb : ListedLPBounded lp) (hf : ∃ values, ListedLPFeasible lp values) :
    ∃ optimum, ListedLPOptimal lp optimum ∧
      lpOptimalFaceMachine.computes (listedLPWord lp)
        (listedLPWord (listedLPObjectiveFloor lp (listedDot lp.1 optimum))) := by
  obtain ⟨optimum, hOpt, hRun⟩ := lp_optimal_face_and_value_machine_computes lp hr hb hf
  exact ⟨optimum, hOpt, compose_poly_machines_computes _ _ _ _ _ hRun
    (keep_frame_context_machine_computes (listedLPWord (listedLPObjectiveFloor lp (listedDot lp.1 optimum)))
      (ratWord (listedDot lp.1 optimum)))⟩

private def coordinateLPObjective {n : ℕ} (axis : Fin n) : List ℚ :=
  List.ofFn (fun i => if i = axis then 1 else 0)

private def listedLPCoordinateObjective (lp : ListedRationalLP) (axis : Fin lp.1.length) : ListedRationalLP :=
  (coordinateLPObjective axis, lp.2)

private theorem listed_lp_coordinate_objective_feasible (lp : ListedRationalLP)
    (axis : Fin lp.1.length) (values : List ℚ) :
    ListedLPFeasible (listedLPCoordinateObjective lp axis) values ↔ ListedLPFeasible lp values := by
  simp only [ListedLPFeasible, listedLPCoordinateObjective, coordinateLPObjective, List.length_ofFn]

private theorem listed_lp_coordinate_objective_rectangular (lp : ListedRationalLP)
    (axis : Fin lp.1.length) (hr : ListedLPRectangular lp) : ListedLPRectangular (listedLPCoordinateObjective lp axis) := by
  simpa only [ListedLPRectangular, listedLPCoordinateObjective, coordinateLPObjective, List.length_ofFn] using hr

private theorem listed_lp_coordinate_objective_bounded (lp : ListedRationalLP)
    (axis : Fin lp.1.length) (hb : ListedLPBounded lp) : ListedLPBounded (listedLPCoordinateObjective lp axis) := by
  simpa only [ListedLPBounded, listed_lp_coordinate_objective_feasible] using hb

private theorem coordinate_lp_objective_dot {n : ℕ} (axis : Fin n) (values : Fin n → ℚ) :
    listedDot (coordinateLPObjective axis) (List.ofFn values) = values axis := by
  rw [coordinateLPObjective, listed_dot_of_fn]
  simp [dotProduct, ite_mul]

private noncomputable def coordinateLPObjectiveEntryMachine : PolyMachine :=
  let index := composePolyMachines keepFrameContextMachine countFlagsMachine
  let equal := composePolyMachines (pairOutputMachine index takeFramePayloadMachine) natEqualityMachine
  let one := mapWordMachine (fun _ => []) (ratWord 1)
  let zero := mapWordMachine (fun _ => []) (ratWord 0)
  composePolyMachines (pairOutputMachine equal (pairOutputMachine one zero)) selectFramedWordMachine

private theorem coordinate_lp_objective_entry_machine_computes {n : ℕ} (axis i : Fin n) :
    coordinateLPObjectiveEntryMachine.computes (slackContextWord (unaryNatWord i.val) (natWord axis.val))
      (ratWord (if i = axis then 1 else 0)) := by
  let input := slackContextWord (unaryNatWord i.val) (natWord axis.val)
  have hIndex := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (unaryNatWord i.val) (natWord axis.val))
    (count_unary_nat_word_machine_computes i.val)
  have hAxis := take_frame_payload_computes (unaryNatWord i.val) (natWord axis.val)
  have hEqual := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hIndex hAxis)
    (nat_equality_machine_computes i.val axis.val)
  have hFlag : decide (i.val = axis.val) = decide (i = axis) :=
    Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, Fin.val_inj])
  rw [hFlag] at hEqual
  have hPick := select_framed_word_machine_computes (decide (i = axis)) (ratWord 1) (ratWord 0)
  have hValue : (if decide (i = axis) then ratWord 1 else ratWord 0) = ratWord (if i = axis then 1 else 0) := by
    by_cases he : i = axis <;> simp [he]
  rw [hValue] at hPick
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hEqual
    (pair_output_machine_computes _ _ _ _ _ (constant_word_machine_computes input (ratWord 1))
      (constant_word_machine_computes input (ratWord 0)))) hPick

private noncomputable def coordinateObjectiveFromLPFieldsMachine : PolyMachine :=
  let axis := composePolyMachines keepFrameContextMachine countFlagsMachine
  let fields := takeFramePayloadMachine
  let columns := composePolyMachines fields keepFrameContextMachine
  let rowFields := composePolyMachines fields takeFramePayloadMachine
  let rows := composePolyMachines rowFields keepFrameContextMachine
  let records := composePolyMachines rowFields takeFramePayloadMachine
  let header := concatenateOutputsMachine (composePolyMachines columns countFlagsMachine)
    (composePolyMachines rows countFlagsMachine)
  let objective := composePolyMachines (pairOutputMachine columns axis) (unaryIndexedBatchMachine coordinateLPObjectiveEntryMachine)
  let matrix := composePolyMachines (pairOutputMachine columns records) skipRationalRecordsMachine
  concatenateOutputsMachine header (concatenateOutputsMachine objective matrix)

private theorem coordinate_objective_from_lp_fields_machine_computes (lp : ListedRationalLP)
    (axis : Fin lp.1.length) :
    coordinateObjectiveFromLPFieldsMachine.computes (slackContextWord (unaryNatWord axis.val) (listedLPFieldsWord lp))
      (listedLPWord (listedLPCoordinateObjective lp axis)) := by
  let n := lp.1.length
  let m := lp.2.length
  let table := (listedLPRecords lp).flatMap ratWord
  let rowFields := slackContextWord (unaryNatWord m) table
  let fields := listedLPFieldsWord lp
  let matrix := (lp.2.flatMap fun row => row.1 :: row.2).flatMap ratWord
  have hAxis := compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes (unaryNatWord axis.val) fields)
    (count_unary_nat_word_machine_computes axis.val)
  have hFields := take_frame_payload_computes (unaryNatWord axis.val) fields
  have hColumns := compose_poly_machines_computes _ _ _ _ _ hFields (keep_frame_context_machine_computes (unaryNatWord n) rowFields)
  have hRowFields := compose_poly_machines_computes _ _ _ _ _ hFields (take_frame_payload_computes (unaryNatWord n) rowFields)
  have hRows := compose_poly_machines_computes _ _ _ _ _ hRowFields (keep_frame_context_machine_computes (unaryNatWord m) table)
  have hRecords := compose_poly_machines_computes _ _ _ _ _ hRowFields (take_frame_payload_computes (unaryNatWord m) table)
  have hHeader := concatenate_outputs_machine_computes
    (compose_poly_machines_computes _ _ _ _ _ hColumns (count_unary_nat_word_machine_computes n))
    (compose_poly_machines_computes _ _ _ _ _ hRows (count_unary_nat_word_machine_computes m))
  let coef := fun i : Fin n => if i = axis then (1 : ℚ) else 0
  have hBatch := unary_indexed_batch_machine_computes coordinateLPObjectiveEntryMachine n (natWord axis.val)
    (fun i => ratWord (coef i)) (coordinate_lp_objective_entry_machine_computes axis)
  have hWord : (List.finRange n).flatMap (fun i => ratWord (coef i)) = (coordinateLPObjective axis).flatMap ratWord := by
    simp only [coordinateLPObjective, List.ofFn_eq_map, List.flatMap_map, coef, n]
  rw [hWord] at hBatch
  have hObjective := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hColumns hAxis) hBatch
  have hTable : table = lp.1.flatMap ratWord ++ matrix := by
    simp only [table, listedLPRecords, List.flatMap_append, matrix]
  have hSkip := skip_rational_records_machine_computes lp.1 matrix
  rw [← hTable] at hSkip
  have hMatrix := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hColumns hRecords) hSkip
  have hRun := concatenate_outputs_machine_computes hHeader (concatenate_outputs_machine_computes hObjective hMatrix)
  have hWire : (natWord n ++ natWord m) ++ ((coordinateLPObjective axis).flatMap ratWord ++ matrix) =
      listedLPWord (listedLPCoordinateObjective lp axis) := by
    simp only [listedLPWord, listedLPCoordinateObjective, coordinateLPObjective, List.length_ofFn, n, m, matrix,
      flat_map_listed_lp_rows, List.append_assoc]
  rwa [hWire] at hRun

private noncomputable def listedLPCoordinateObjectiveEncoder : PolyMachine :=
  composePolyMachines (framePolyMachine listedLPFieldsMachine true) coordinateObjectiveFromLPFieldsMachine

private theorem listed_lp_coordinate_objective_encoder_computes (lp : ListedRationalLP) (axis : Fin lp.1.length) :
    listedLPCoordinateObjectiveEncoder.computes (slackContextWord (unaryNatWord axis.val) (listedLPWord lp))
      (listedLPWord (listedLPCoordinateObjective lp axis)) :=
  compose_poly_machines_computes _ _ _ _ _
    (frame_machine_maps_payload _ _ _ _ (listed_lp_fields_machine_computes lp))
    (coordinate_objective_from_lp_fields_machine_computes lp axis)

private noncomputable def lpCoordinateOptimalFaceMachine : PolyMachine :=
  composePolyMachines listedLPCoordinateObjectiveEncoder lpOptimalFaceMachine

/-- Maximize one coordinate of the current feasible face and restrict the
system to the assignments attaining that coordinate. -/
private theorem lp_coordinate_optimal_face_machine_computes (lp : ListedRationalLP) (axis : Fin lp.1.length)
    (hr : ListedLPRectangular lp) (hb : ListedLPBounded lp) (hf : ∃ values, ListedLPFeasible lp values) :
    let coordinate := listedLPCoordinateObjective lp axis
    ∃ optimum : List ℚ, ListedLPOptimal coordinate optimum ∧
      lpCoordinateOptimalFaceMachine.computes (slackContextWord (unaryNatWord axis.val) (listedLPWord lp))
        (listedLPWord (listedLPObjectiveFloor coordinate (listedDot coordinate.1 optimum))) := by
  let coordinate := listedLPCoordinateObjective lp axis
  obtain ⟨start, hStart⟩ := hf
  have hFeasible : ListedLPFeasible coordinate start := (listed_lp_coordinate_objective_feasible lp axis start).mpr hStart
  obtain ⟨optimum, hOpt, hFace⟩ := lp_optimal_face_machine_computes coordinate
    (listed_lp_coordinate_objective_rectangular lp axis hr) (listed_lp_coordinate_objective_bounded lp axis hb)
    ⟨start, hFeasible⟩
  exact ⟨optimum, hOpt, compose_poly_machines_computes _ _ _ _ _
    (listed_lp_coordinate_objective_encoder_computes lp axis) hFace⟩

end BoundedWeights.ExactLP
