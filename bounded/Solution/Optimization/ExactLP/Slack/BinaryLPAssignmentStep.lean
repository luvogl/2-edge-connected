module

public import Solution.Optimization.ExactLP.Slack.LPFaceBounds
import all Solution.Optimization.ExactLP.Slack.LPFaceBounds
import Solution.Optimization.ExactLP.Imports

/-! # Recovering one coordinate of a bounded LP assignment -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def lpAssignmentStateWord (lp : ListedRationalLP) (known : List ℚ) : Word :=
  slackContextWord (listedLPWord lp) (known.flatMap ratWord)

private def lpAssignmentStepGrowth (bits : ℕ) : ℕ :=
  56 * bits + 6 * listedLPEntryLengthBound bits + 8

private def lpAssignmentFoldWidth (bits : ℕ) : ℕ :=
  4 * bits + 3 + bits * lpAssignmentStepGrowth bits

private theorem nat_word_length_succ_le (n : ℕ) : (natWord (n + 1)).length ≤ (natWord n).length + 2 := by
  have hSize := Nat.size_le_size (Nat.succ_le_of_lt (Nat.lt_size_self n))
  rw [Nat.size_pow] at hSize
  simp only [nat_word_length, Nat.add_one]
  omega

private theorem coordinate_lp_objective_length {n : ℕ} (axis : Fin n) :
    ((coordinateLPObjective axis).flatMap ratWord).length ≤ 7 * n := by
  have h := list_flat_map_length_bound (coordinateLPObjective axis) ratWord 7 (by
    intro q hq
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
    by_cases hAxis : j = axis
    · rw [ite_eq_left hAxis]
      decide
    · rw [ite_eq_right hAxis]
      decide)
  simpa only [coordinateLPObjective, List.length_ofFn, Nat.mul_comm] using h

private theorem coordinate_face_wire_growth (lp : ListedRationalLP) (axis : Fin lp.1.length) (t : ℚ) :
    (listedLPWord (listedLPObjectiveFloor (listedLPCoordinateObjective lp axis) t)).length ≤
      (listedLPWord lp).length + 14 * lp.1.length + (ratWord t).length + 2 := by
  let obj := coordinateLPObjective axis
  let m := lp.2.length
  let n := lp.1.length
  let next := listedLPObjectiveFloor (listedLPCoordinateObjective lp axis) t
  have hNew : (listedLPWord next).length =
      (natWord n).length + (natWord (m + 1)).length + 2 * (obj.flatMap ratWord).length +
        (ratWord t).length + (lp.2.flatMap encodeListedLPRow).length := by
    simp only [listedLPWord, next, listedLPObjectiveFloor, listedLPCoordinateObjective, List.length_cons, List.length_append,
      List.flatMap_cons, coordinateLPObjective, List.length_ofFn, encodeListedLPRow, obj, m, n]
    omega
  have hCount := nat_word_length_succ_le m
  have hObj := coordinate_lp_objective_length axis
  rw [hNew]
  simp only [listedLPWord, List.length_append, m, n, obj] at hCount ⊢
  omega

private theorem lp_assignment_state_growth (base lp : ListedRationalLP) (hFace : ListedLPFaceOf lp base)
    (axis : Fin lp.1.length) (known : List ℚ) (t : ℚ)
    (hT : (ratWord t).length ≤ listedLPEntryLengthBound (listedLPWord base).length) :
    let next := listedLPObjectiveFloor (listedLPCoordinateObjective lp axis) t
    (slackContextWord (lpAssignmentStateWord next (known ++ [t])) []).length ≤
      (slackContextWord (lpAssignmentStateWord lp known) []).length + lpAssignmentStepGrowth (listedLPWord base).length := by
  have hWidth := hFace.sameWidth.le.trans (listed_lp_dimensions_le_wire base).1
  have hLP := coordinate_face_wire_growth lp axis t
  simp only [lpAssignmentStateWord, slack_context_word_length, List.length_nil, Nat.add_zero, List.flatMap_append,
    List.flatMap_singleton, List.length_append, lpAssignmentStepGrowth]
  omega

private noncomputable def lpCoordinateFaceAndValueMachine : PolyMachine :=
  composePolyMachines listedLPCoordinateObjectiveEncoder lpOptimalFaceAndValueMachine

private theorem lp_coordinate_face_and_value_machine_computes (lp : ListedRationalLP) (axis : Fin lp.1.length)
    (hr : ListedLPRectangular lp) (hb : ListedLPBounded lp) (hf : ∃ values, ListedLPFeasible lp values) :
    let coordinate := listedLPCoordinateObjective lp axis
    ∃ optimum, ListedLPOptimal coordinate optimum ∧
      lpCoordinateFaceAndValueMachine.computes (slackContextWord (unaryNatWord axis.val) (listedLPWord lp))
        (slackContextWord (listedLPWord (listedLPObjectiveFloor coordinate (listedDot coordinate.1 optimum)))
          (ratWord (listedDot coordinate.1 optimum))) := by
  let coordinate := listedLPCoordinateObjective lp axis
  obtain ⟨start, hStart⟩ := hf
  have hx := (listed_lp_coordinate_objective_feasible lp axis start).mpr hStart
  obtain ⟨optimum, hOptimal, hFace⟩ := lp_optimal_face_and_value_machine_computes coordinate
    (listed_lp_coordinate_objective_rectangular lp axis hr) (listed_lp_coordinate_objective_bounded lp axis hb) ⟨start, hx⟩
  exact ⟨optimum, hOptimal, compose_poly_machines_computes _ _ _ _ _
    (listed_lp_coordinate_objective_encoder_computes lp axis) hFace⟩

private noncomputable def lpAssignmentStepBodyMachine : PolyMachine :=
  let state := keepFrameContextMachine
  let lp := composePolyMachines state keepFrameContextMachine
  let known := composePolyMachines state takeFramePayloadMachine
  let axis := composePolyMachines takeFramePayloadMachine unarySelectorTicksMachine
  let update := composePolyMachines (pairOutputMachine axis lp) lpCoordinateFaceAndValueMachine
  let next := composePolyMachines update keepFrameContextMachine
  let t := composePolyMachines update takeFramePayloadMachine
  pairOutputMachine next (concatenateOutputsMachine known t)

private theorem lp_assignment_step_body_machine_computes (lp : ListedRationalLP) (axis : Fin lp.1.length) (known : List ℚ)
    (hr : ListedLPRectangular lp) (hb : ListedLPBounded lp) (hf : ∃ values, ListedLPFeasible lp values) :
    let coordinate := listedLPCoordinateObjective lp axis
    ∃ optimum, ListedLPOptimal coordinate optimum ∧
      let t := listedDot coordinate.1 optimum
      let next := listedLPObjectiveFloor coordinate t
      lpAssignmentStepBodyMachine.computes (slackContextWord (lpAssignmentStateWord lp known) (shoreSelectorIndex axis.val))
        (lpAssignmentStateWord next (known ++ [t])) := by
  let state := lpAssignmentStateWord lp known
  let entry := shoreSelectorIndex axis.val
  let values := known.flatMap ratWord
  let coordinate := listedLPCoordinateObjective lp axis
  have hState := keep_frame_context_machine_computes state entry
  have hLP := compose_poly_machines_computes _ _ _ _ _ hState (keep_frame_context_machine_computes (listedLPWord lp) values)
  have hValues := compose_poly_machines_computes _ _ _ _ _ hState (take_frame_payload_computes (listedLPWord lp) values)
  have hAxis := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes state entry)
    (by simpa only [List.append_nil] using unary_selector_ticks_machine_computes axis.val [])
  obtain ⟨optimum, hOptimal, hCompute⟩ := lp_coordinate_face_and_value_machine_computes lp axis hr hb hf
  let t := listedDot coordinate.1 optimum
  let next := listedLPObjectiveFloor coordinate t
  have hUpdate := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hAxis hLP) hCompute
  have hNext := compose_poly_machines_computes _ _ _ _ _ hUpdate
    (keep_frame_context_machine_computes (listedLPWord next) (ratWord t))
  have hValue := compose_poly_machines_computes _ _ _ _ _ hUpdate
    (take_frame_payload_computes (listedLPWord next) (ratWord t))
  have hJoined := concatenate_outputs_machine_computes hValues hValue
  have hWord : values ++ ratWord t = (known ++ [t]).flatMap ratWord := by
    simp only [values, List.flatMap_append, List.flatMap_singleton]
  rw [hWord] at hJoined
  exact ⟨optimum, hOptimal, pair_output_machine_computes _ _ _ _ _ hNext hJoined⟩

private noncomputable def paddedWordUpdateMachine (update : PolyMachine) : PolyMachine :=
  let state := keepFrameContextMachine
  let body := composePolyMachines state keepFrameContextMachine
  let width := composePolyMachines state unaryLengthMachine
  let next := composePolyMachines (pairOutputMachine body takeFramePayloadMachine) update
  let framed := pairOutputMachine next (mapWordMachine (fun _ => []) [])
  composePolyMachines (pairOutputMachine width framed) resizeBinaryWordMachine

private theorem padded_word_update_machine_computes (update : PolyMachine) (width : ℕ)
    (state entry next : Word) (hFit : (slackContextWord state []).length ≤ width)
    (hStep : update.computes (slackContextWord state entry) next) :
    (paddedWordUpdateMachine update).computes (slackContextWord (paddedFramedWord width state) entry)
      (paddedFramedWord width next) := by
  let padded := paddedFramedWord width state
  let input := slackContextWord padded entry
  have hState := keep_frame_context_machine_computes padded entry
  have hBody := compose_poly_machines_computes _ _ _ _ _ hState (keep_padded_framed_word_computes width state hFit)
  have hWidth := compose_poly_machines_computes _ _ _ _ _ hState (unary_length_machine_computes padded)
  have hLength : padded.length = width := resized_binary_word_length _ _
  rw [hLength] at hWidth
  have hNext := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hBody (take_frame_payload_computes padded entry)) hStep
  have hFrame := pair_output_machine_computes _ _ _ _ _ hNext (constant_word_machine_computes input [])
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hWidth hFrame)
    (resize_binary_word_machine_computes width (slackContextWord next []))

private noncomputable def lpAssignmentStepMachine : PolyMachine :=
  paddedWordUpdateMachine lpAssignmentStepBodyMachine

/-- Append the recovered coordinate while replacing the current LP with
the face attaining it. Padding keeps the word-fold state width fixed. -/
private theorem lp_assignment_step_machine_computes (lp : ListedRationalLP) (axis : Fin lp.1.length)
    (known : List ℚ) (width : ℕ) (hr : ListedLPRectangular lp) (hb : ListedLPBounded lp)
    (hf : ∃ values, ListedLPFeasible lp values) (hFit : (slackContextWord (lpAssignmentStateWord lp known) []).length ≤ width) :
    let coordinate := listedLPCoordinateObjective lp axis
    ∃ optimum, ListedLPOptimal coordinate optimum ∧
      let t := listedDot coordinate.1 optimum
      let next := listedLPObjectiveFloor coordinate t
      lpAssignmentStepMachine.computes
        (slackContextWord (paddedFramedWord width (lpAssignmentStateWord lp known)) (shoreSelectorIndex axis.val))
        (paddedFramedWord width (lpAssignmentStateWord next (known ++ [t]))) := by
  obtain ⟨optimum, hOptimal, hStep⟩ := lp_assignment_step_body_machine_computes lp axis known hr hb hf
  exact ⟨optimum, hOptimal, padded_word_update_machine_computes _ width _ _ _ hFit hStep⟩

end BoundedWeights.ExactLP
