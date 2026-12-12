module

public import Solution.Optimization.ExactLP.Slack.EllipsoidStateLookup
import all Solution.Optimization.ExactLP.Slack.EllipsoidStateLookup
import Solution.Optimization.ExactLP.Imports

/-! # Indexed access to the ellipsoid's shape matrix -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def ellipsoidShapeRationalWord {n : ℕ} (grid width : ℕ) (s : RationalEllipsoidState n)
    (i j : Fin n) : BinaryRationalWord :=
  binaryEllipsoidSlotRationalWord grid (ellipsoidFixedIntWord width (scaledEllipsoidInteger grid (s.shape i j)))

private theorem ellipsoid_shape_rational_word_valid {n : ℕ} (grid width : ℕ)
    (s : RationalEllipsoidState n) (i j : Fin n) : (ellipsoidShapeRationalWord grid width s i j).valid :=
  binary_ellipsoid_slot_rational_word_valid _ _ (List.cons_ne_nil _ _)

private theorem ellipsoid_shape_rational_word_value {n : ℕ} (grid width : ℕ) (s : RationalEllipsoidState n)
    (i j : Fin n) (hq : OnEllipsoidGrid grid (s.shape i j)) :
    (ellipsoidShapeRationalWord grid width s i j).value = s.shape i j :=
  binary_ellipsoid_slot_rational_word_value _ _ _ hq

private theorem ellipsoid_shape_slot_layout {n outer step grid steps : ℕ} {s : RationalEllipsoidState n}
    (h : EllipsoidWireBounds s outer step grid) (hj : step ≤ steps) (i j : Fin n) :
    let width := ellipsoidSlotWidth grid outer steps
    let slot := ellipsoidFixedIntWord width (scaledEllipsoidInteger grid (s.shape i j))
    ∃ before after : Word, rationalEllipsoidStateWord grid width s = before ++ (slot ++ after) ∧
      before.length = 2 + (n + i.val * n + j.val) * (width + 1) ∧ slot.length = width + 1 := by
  let width := ellipsoidSlotWidth grid outer steps
  let cell := fun q => ellipsoidFixedIntWord width (scaledEllipsoidInteger grid q)
  let axes := List.finRange n
  let header := [s.answer.isSome, s.answer.getD false]
  let centers := axes.flatMap (fun q => cell (s.center q))
  let row := fun a => axes.flatMap (fun b => cell (s.shape a b))
  have hIndex (a : Fin n) : a.val < axes.length := by simpa only [axes, List.length_finRange] using a.isLt
  have hSplit (a : Fin n) (f : Fin n → Word) :
      axes.flatMap f = (axes.take a.val).flatMap f ++ (f a ++ (axes.drop (a.val + 1)).flatMap f) := by
    have hGet : axes[a.val]'(hIndex a) = a := by simp only [axes, List.getElem_finRange]; rfl
    have h := congrArg (fun l : List (Fin n) => l.flatMap f) (List.take_append_drop a.val axes).symm
    simpa only [List.flatMap_append, List.drop_eq_getElem_cons (hIndex a), hGet, List.flatMap_cons] using h
  have hCenter : centers.length = n * (width + 1) := by
    change ((List.finRange n).flatMap (fun a => cell (s.center a))).length = _
    rw [flat_map_constant_length _ _ (width + 1), List.length_finRange]
    exact fun a _ => ellipsoid_fixed_int_word_length _ _ (ellipsoid_wire_center_slot_fits h hj a)
  have hRow (a : Fin n) : (row a).length = n * (width + 1) := by
    change ((List.finRange n).flatMap (fun b => cell (s.shape a b))).length = _
    rw [flat_map_constant_length _ _ (width + 1), List.length_finRange]
    exact fun b _ => ellipsoid_fixed_int_word_length _ _ (ellipsoid_wire_shape_slot_fits h hj a b)
  have hRows : ((axes.take i.val).flatMap row).length = i.val * (n * (width + 1)) := by
    rw [flat_map_constant_length _ _ (n * (width + 1)), List.length_take_of_le (hIndex i).le]
    exact fun a _ => hRow a
  have hCols : ((axes.take j.val).flatMap (fun b => cell (s.shape i b))).length = j.val * (width + 1) := by
    rw [flat_map_constant_length _ _ (width + 1), List.length_take_of_le (hIndex j).le]
    exact fun b _ => ellipsoid_fixed_int_word_length _ _ (ellipsoid_wire_shape_slot_fits h hj i b)
  refine ⟨header ++ centers ++ (axes.take i.val).flatMap row ++ (axes.take j.val).flatMap (fun b => cell (s.shape i b)),
    (axes.drop (j.val + 1)).flatMap (fun b => cell (s.shape i b)) ++ (axes.drop (i.val + 1)).flatMap row, ?_, ?_, ?_⟩
  · change header ++ centers ++ axes.flatMap row = _
    rw [hSplit i row]
    change header ++ centers ++ ((axes.take i.val).flatMap row ++
      (axes.flatMap (fun b => cell (s.shape i b)) ++ (axes.drop (i.val + 1)).flatMap row)) = _
    rw [hSplit j (fun b => cell (s.shape i b))]
    simp only [List.append_assoc]
    rfl
  · simp only [List.length_append, hCenter, hRows, hCols, header, List.length_cons, List.length_nil]
    ring
  · exact ellipsoid_fixed_int_word_length _ _ (ellipsoid_wire_shape_slot_fits h hj i j)

private noncomputable def ellipsoidShapeAtMachine : PolyMachine :=
  let row := keepFrameContextMachine
  let afterRow := takeFramePayloadMachine
  let column := composePolyMachines afterRow keepFrameContextMachine
  let afterColumn := composePolyMachines afterRow takeFramePayloadMachine
  let count := composePolyMachines afterColumn keepFrameContextMachine
  let slot := unarySumMachine (unarySumMachine count (unaryProductMachine row count)) column
  let state := composePolyMachines afterColumn takeFramePayloadMachine
  composePolyMachines (pairOutputMachine slot state) ellipsoidRationalSlotAtMachine

/-- Read a matrix entry using its row and column and the encoded state. -/
private theorem ellipsoid_shape_at_machine_computes {n outer step grid steps : ℕ} {s : RationalEllipsoidState n}
    (h : EllipsoidWireBounds s outer step grid) (hj : step ≤ steps) (i j : Fin n) :
    let width := ellipsoidSlotWidth grid outer steps
    let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
    ellipsoidShapeAtMachine.computes
      (slackContextWord (unaryNatWord i.val) (slackContextWord (unaryNatWord j.val) (slackContextWord (unaryNatWord n) state)))
      (ellipsoidShapeRationalWord grid width s i j).wire := by
  let width := ellipsoidSlotWidth grid outer steps
  let raw := rationalEllipsoidStateWord grid width s
  let state := ellipsoidSlotAccessWord grid width raw
  let afterColumn := slackContextWord (unaryNatWord n) state
  let afterRow := slackContextWord (unaryNatWord j.val) afterColumn
  let slot := ellipsoidFixedIntWord width (scaledEllipsoidInteger grid (s.shape i j))
  have hRow := keep_frame_context_machine_computes (unaryNatWord i.val) afterRow
  have hAfterRow := take_frame_payload_computes (unaryNatWord i.val) afterRow
  have hColumn := compose_poly_machines_computes _ _ _ _ _ hAfterRow (keep_frame_context_machine_computes (unaryNatWord j.val) afterColumn)
  have hAfterColumn := compose_poly_machines_computes _ _ _ _ _ hAfterRow (take_frame_payload_computes (unaryNatWord j.val) afterColumn)
  have hCount := compose_poly_machines_computes _ _ _ _ _ hAfterColumn (keep_frame_context_machine_computes (unaryNatWord n) state)
  have hSlot := unary_sum_machine_computes (unary_sum_machine_computes hCount (unary_product_machine_computes hRow hCount)) hColumn
  have hState := compose_poly_machines_computes _ _ _ _ _ hAfterColumn (take_frame_payload_computes (unaryNatWord n) state)
  obtain ⟨before, after, hRaw, hOffset, hLength⟩ := ellipsoid_shape_slot_layout h hj i j
  have hRead := ellipsoid_rational_slot_at_machine_computes grid (n + i.val * n + j.val) width before slot after hOffset hLength
  change raw = before ++ (slot ++ after) at hRaw
  rw [← hRaw] at hRead
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hSlot hState) hRead

end BoundedWeights.ExactLP
