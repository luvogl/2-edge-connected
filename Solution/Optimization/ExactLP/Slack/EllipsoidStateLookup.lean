module

public import Solution.Optimization.ExactLP.Slack.BinaryEllipsoidSlot
public import Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Slack.BinaryEllipsoidSlot
import all Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import Solution.Optimization.ExactLP.Imports

/-! # Indexed access to the ellipsoid's stored coordinates -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private noncomputable def ellipsoidSlotAtMachine : PolyMachine :=
  let payload := takeFramePayloadMachine
  let width := composePolyMachines payload keepFrameContextMachine
  let slotLength := unarySumMachine width (mapWordMachine (fun _ => []) (unaryNatWord 1))
  let slotOffset := unarySumMachine (mapWordMachine (fun _ => []) (unaryNatWord 2))
    (unaryProductMachine keepFrameContextMachine slotLength)
  let state := composePolyMachines payload takeFramePayloadMachine
  composePolyMachines (pairOutputMachine slotOffset (pairOutputMachine slotLength state)) sliceCountedWordMachine

private theorem ellipsoid_slot_at_machine_computes (index width : ℕ) (before slot after : Word)
    (hOffset : before.length = 2 + index * (width + 1)) (hLength : slot.length = width + 1) :
    ellipsoidSlotAtMachine.computes
      (slackContextWord (unaryNatWord index)
        (slackContextWord (unaryNatWord width) (before ++ (slot ++ after)))) slot := by
  let data := before ++ (slot ++ after)
  let payload := slackContextWord (unaryNatWord width) data
  let input := slackContextWord (unaryNatWord index) payload
  have hIndex := keep_frame_context_machine_computes (unaryNatWord index) payload
  have hPayload := take_frame_payload_computes (unaryNatWord index) payload
  have hWidth := compose_poly_machines_computes _ _ _ _ _ hPayload (keep_frame_context_machine_computes (unaryNatWord width) data)
  have hSlot := unary_sum_machine_computes hWidth (constant_word_machine_computes input (unaryNatWord 1))
  have hOff := unary_sum_machine_computes (constant_word_machine_computes input (unaryNatWord 2))
    (unary_product_machine_computes hIndex hSlot)
  have hState := compose_poly_machines_computes _ _ _ _ _ hPayload (take_frame_payload_computes (unaryNatWord width) data)
  have hSlice := slice_counted_word_machine_computes before slot after
  rw [hOffset, hLength] at hSlice
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hOff (pair_output_machine_computes _ _ _ _ _ hSlot hState)) hSlice

private def ellipsoidSlotAccessWord (grid width : ℕ) (state : Word) : Word :=
  slackContextWord (unaryNatWord grid) (slackContextWord (unaryNatWord width) state)

private def ellipsoidCenterRationalWord {n : ℕ} (grid width : ℕ) (s : RationalEllipsoidState n)
    (axis : Fin n) : BinaryRationalWord :=
  binaryEllipsoidSlotRationalWord grid (ellipsoidFixedIntWord width (scaledEllipsoidInteger grid (s.center axis)))

private theorem ellipsoid_center_rational_word_valid {n : ℕ} (grid width : ℕ)
    (s : RationalEllipsoidState n) (axis : Fin n) : (ellipsoidCenterRationalWord grid width s axis).valid :=
  binary_ellipsoid_slot_rational_word_valid _ _ (List.cons_ne_nil _ _)

private theorem ellipsoid_center_rational_word_value {n : ℕ} (grid width : ℕ) (s : RationalEllipsoidState n)
    (axis : Fin n) (hq : OnEllipsoidGrid grid (s.center axis)) :
    (ellipsoidCenterRationalWord grid width s axis).value = s.center axis :=
  binary_ellipsoid_slot_rational_word_value _ _ _ hq

private theorem ellipsoid_center_slot_layout {n outer step grid steps : ℕ} {s : RationalEllipsoidState n}
    (h : EllipsoidWireBounds s outer step grid) (hj : step ≤ steps) (axis : Fin n) :
    let width := ellipsoidSlotWidth grid outer steps
    let slot := ellipsoidFixedIntWord width (scaledEllipsoidInteger grid (s.center axis))
    ∃ before after : Word, rationalEllipsoidStateWord grid width s = before ++ (slot ++ after) ∧
      before.length = 2 + axis.val * (width + 1) ∧ slot.length = width + 1 := by
  let width := ellipsoidSlotWidth grid outer steps
  let cell := fun q => ellipsoidFixedIntWord width (scaledEllipsoidInteger grid q)
  let axes := List.finRange n
  let header := [s.answer.isSome, s.answer.getD false]
  let matrix := axes.flatMap (fun i => axes.flatMap fun j => cell (s.shape i j))
  have ha : axis.val < axes.length := by simpa only [axes, List.length_finRange] using axis.isLt
  have hAxis : axes[axis.val] = axis := by simp only [axes, List.getElem_finRange]; rfl
  have hSplit := List.take_append_drop axis.val axes
  rw [List.drop_eq_getElem_cons ha, hAxis] at hSplit
  refine ⟨header ++ (axes.take axis.val).flatMap (fun i => cell (s.center i)),
    (axes.drop (axis.val + 1)).flatMap (fun i => cell (s.center i)) ++ matrix, ?_, ?_, ?_⟩
  · change header ++ axes.flatMap (fun i => cell (s.center i)) ++ matrix = _
    have hCenter := congrArg (fun js : List (Fin n) => js.flatMap (fun i => cell (s.center i))) hSplit.symm
    rw [hCenter]
    simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
    rfl
  · have hBefore : ((axes.take axis.val).flatMap (fun i => cell (s.center i))).length = axis.val * (width + 1) := by
      rw [flat_map_constant_length _ _ (width + 1), List.length_take_of_le ha.le]
      intro i _
      exact ellipsoid_fixed_int_word_length _ _ (ellipsoid_wire_center_slot_fits h hj i)
    rw [List.length_append, hBefore]
    rfl
  · exact ellipsoid_fixed_int_word_length _ _ (ellipsoid_wire_center_slot_fits h hj axis)

private noncomputable def ellipsoidRationalSlotAtMachine : PolyMachine :=
  let payload := takeFramePayloadMachine
  let state := composePolyMachines payload takeFramePayloadMachine
  let slot := composePolyMachines (pairOutputMachine keepFrameContextMachine state) ellipsoidSlotAtMachine
  let grid := composePolyMachines payload keepFrameContextMachine
  composePolyMachines (pairOutputMachine grid slot) binaryEllipsoidSlotRationalWordMachine

private theorem ellipsoid_rational_slot_at_machine_computes (grid index width : ℕ) (before slot after : Word)
    (hOffset : before.length = 2 + index * (width + 1)) (hLength : slot.length = width + 1) :
    ellipsoidRationalSlotAtMachine.computes
      (slackContextWord (unaryNatWord index) (ellipsoidSlotAccessWord grid width (before ++ (slot ++ after))))
      (binaryEllipsoidSlotRationalWord grid slot).wire := by
  let state := before ++ (slot ++ after)
  let fields := slackContextWord (unaryNatWord width) state
  let access := ellipsoidSlotAccessWord grid width state
  have hIndex := keep_frame_context_machine_computes (unaryNatWord index) access
  have hAccess := take_frame_payload_computes (unaryNatWord index) access
  have hFields := compose_poly_machines_computes _ _ _ _ _ hAccess (take_frame_payload_computes (unaryNatWord grid) fields)
  have hGrid := compose_poly_machines_computes _ _ _ _ _ hAccess (keep_frame_context_machine_computes (unaryNatWord grid) fields)
  have hEntry := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hIndex hFields)
    (ellipsoid_slot_at_machine_computes index width before slot after hOffset hLength)
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hGrid hEntry)
    (binary_ellipsoid_slot_rational_word_machine_computes grid slot)

/-- Read the signed center coordinate directly from the fixed-width state
and attach its dyadic denominator. -/
private theorem ellipsoid_center_at_machine_computes {n outer step grid steps : ℕ} {s : RationalEllipsoidState n}
    (h : EllipsoidWireBounds s outer step grid) (hj : step ≤ steps) (axis : Fin n) :
    let width := ellipsoidSlotWidth grid outer steps
    ellipsoidRationalSlotAtMachine.computes
      (slackContextWord (unaryNatWord axis.val)
        (ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)))
      (ellipsoidCenterRationalWord grid width s axis).wire := by
  let width := ellipsoidSlotWidth grid outer steps
  let slot := ellipsoidFixedIntWord width (scaledEllipsoidInteger grid (s.center axis))
  obtain ⟨before, after, hState, hOffset, hSlotLength⟩ := ellipsoid_center_slot_layout h hj axis
  have hGet := ellipsoid_rational_slot_at_machine_computes grid axis.val width before slot after hOffset hSlotLength
  change rationalEllipsoidStateWord grid width s = before ++ (slot ++ after) at hState
  rwa [← hState] at hGet

end BoundedWeights.ExactLP
