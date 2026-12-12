module

public import Solution.Optimization.ExactLP.Slack.BinaryLPEllipsoidRowOracle
import all Solution.Optimization.ExactLP.Slack.BinaryLPEllipsoidRowOracle
import Solution.Optimization.ExactLP.Imports

/-! # Serializing the initial fixed-width ellipsoid from the LP input -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private noncomputable def ellipsoidZeroSlotMachine : PolyMachine :=
  mapWordMachine (fun _ => [false]) [false]

private theorem ellipsoid_zero_slot_machine_computes (grid width : ℕ) :
    ellipsoidZeroSlotMachine.computes (unaryNatWord width) (ellipsoidFixedIntWord width (scaledEllipsoidInteger grid 0)) := by
  have hZero := map_word_machine_computes (fun _ => [false]) [false] (unaryNatWord width)
  have hBits : (unaryNatWord width).flatMap (fun _ => [false]) ++ [false] =
      ellipsoidFixedIntWord width (scaledEllipsoidInteger grid 0) := by
    have he : scaledEllipsoidInteger grid 0 = 0 := by simp only [scaledEllipsoidInteger, mul_zero, Int.floor_zero]
    have hEncode : Computability.encodeNat 0 = [] := rfl
    rw [he]
    simp only [unaryNatWord, List.flatMap_replicate, List.flatten_replicate_singleton, ellipsoidFixedIntWord,
      Int.natAbs_zero, Nat.size_zero, Nat.sub_zero, hEncode, List.nil_append, lt_irrefl, decide_false]
    exact List.replicate_succ'.symm.trans List.replicate_succ
  rw [hBits] at hZero
  exact hZero

private noncomputable def ellipsoidInitialZeroSlotMachine : PolyMachine :=
  composePolyMachines ellipsoidSlotWidthTicksMachine ellipsoidZeroSlotMachine

private theorem ellipsoid_initial_zero_slot_machine_computes (lp : ListedRationalLP) :
    let L := (listedLPWord lp).length
    let n := lp.1.length
    let steps := lpEllipsoidCutCount L n
    let grid := ellipsoidGridExponent n steps
    let width := ellipsoidSlotWidth grid (lpEllipsoidOuterExponent L n) steps
    ellipsoidInitialZeroSlotMachine.computes (listedLPWord lp) (ellipsoidFixedIntWord width (scaledEllipsoidInteger grid 0)) :=
  compose_poly_machines_computes _ _ _ _ _ (ellipsoid_slot_width_ticks_machine_computes lp) (ellipsoid_zero_slot_machine_computes _ _)

private noncomputable def ellipsoidDiagonalSlotMachine (gridTicks outerTicks widthTicks : PolyMachine) : PolyMachine :=
  let two := mapWordMachine (fun _ => []) (unaryNatWord 2)
  let exponent := unarySumMachine gridTicks (unaryProductMachine two outerTicks)
  let power := composePolyMachines exponent naturalPowerOfTwoWordMachine
  let magnitude := composePolyMachines power keepFrameContextMachine
  let integer := composePolyMachines magnitude (addWordPrefixMachine [false])
  composePolyMachines (pairOutputMachine widthTicks integer) resizeSignedBinaryWordMachine

private theorem ellipsoid_diagonal_slot_machine_computes (gridTicks outerTicks widthTicks : PolyMachine)
    (input : Word) (grid outer steps : ℕ)
    (hGrid : gridTicks.computes input (unaryNatWord grid)) (hOuter : outerTicks.computes input (unaryNatWord outer))
    (hWidth : widthTicks.computes input (unaryNatWord (ellipsoidSlotWidth grid outer steps))) :
    let width := ellipsoidSlotWidth grid outer steps
    (ellipsoidDiagonalSlotMachine gridTicks outerTicks widthTicks).computes input
      (ellipsoidFixedIntWord width (scaledEllipsoidInteger grid (((2 : ℚ) ^ outer) ^ 2))) := by
  let width := ellipsoidSlotWidth grid outer steps
  let exponent := grid + 2 * outer
  let bits := Computability.encodeNat ((2 : ℕ) ^ exponent)
  have hExponent := unary_sum_machine_computes hGrid
    (unary_product_machine_computes (constant_word_machine_computes input (unaryNatWord 2)) hOuter)
  have hPower := compose_poly_machines_computes _ _ _ _ _ hExponent (natural_power_of_two_word_machine_computes exponent)
  have hTake := keep_frame_context_machine_computes bits []
  have hFrame : slackContextWord bits [] = natWord (2 ^ exponent) := by
    simpa only [List.append_nil] using (nat_word_append_context (2 ^ exponent) []).symm
  rw [hFrame] at hTake
  have hBits := compose_poly_machines_computes _ _ _ _ _ hPower hTake
  have hSigned := compose_poly_machines_computes _ _ _ _ _ hBits (add_word_prefix_machine_computes [false] bits)
  have hValue : signedBinaryWordValue (false :: bits) = (2 : ℤ) ^ exponent := by
    simp only [signedBinaryWordValue, Bool.false_eq_true, ite_false, bits, binary_word_value_encode, Int.natCast_pow]
    rfl
  have hSign : false = decide (signedBinaryWordValue (false :: bits) < 0) := by
    rw [hValue]
    simp only [not_lt_of_ge (by positivity : (0 : ℤ) ≤ 2 ^ exponent), decide_false]
  have hFit : (signedBinaryWordValue (false :: bits)).natAbs.size ≤ width := by
    rw [hValue, Int.natAbs_pow, Nat.size_le]
    change (2 : ℕ) ^ exponent < 2 ^ width
    exact Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) (by dsimp only [exponent, width, ellipsoidSlotWidth]; omega)
  have hRun := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hWidth hSigned)
    (resize_signed_binary_word_machine_computes width false bits hSign hFit)
  have hDiag : scaledEllipsoidInteger grid (((2 : ℚ) ^ outer) ^ 2) = (2 : ℤ) ^ exponent := by
    apply scaled_ellipsoid_integer_eq
    push_cast
    dsimp only [exponent, dyadicGrid]
    rw [pow_add, Nat.mul_comm 2 outer, pow_mul, mul_comm, mul_div_cancel_right₀ _ (by positivity : (2 : ℚ) ^ grid ≠ 0)]
  rw [hValue, ← hDiag] at hRun
  exact hRun

private noncomputable def ellipsoidInitialDiagonalSlotMachine : PolyMachine :=
  ellipsoidDiagonalSlotMachine ellipsoidGridExponentTicksMachine ellipsoidOuterExponentTicksMachine ellipsoidSlotWidthTicksMachine

private theorem ellipsoid_initial_diagonal_slot_machine_computes (lp : ListedRationalLP) :
    let L := (listedLPWord lp).length
    let n := lp.1.length
    let steps := lpEllipsoidCutCount L n
    let grid := ellipsoidGridExponent n steps
    let outer := lpEllipsoidOuterExponent L n
    let width := ellipsoidSlotWidth grid outer steps
    ellipsoidInitialDiagonalSlotMachine.computes (listedLPWord lp)
      (ellipsoidFixedIntWord width (scaledEllipsoidInteger grid (((2 : ℚ) ^ outer) ^ 2))) :=
  ellipsoid_diagonal_slot_machine_computes _ _ _ _ _ _ _
    (ellipsoid_grid_exponent_ticks_machine_computes lp) (ellipsoid_outer_exponent_ticks_machine_computes lp)
    (ellipsoid_slot_width_ticks_machine_computes lp)

private noncomputable def ellipsoidInitialMatrixEntryMachine : PolyMachine :=
  let column := composePolyMachines keepFrameContextMachine countFlagsMachine
  let payload := takeFramePayloadMachine
  let row := composePolyMachines (composePolyMachines payload keepFrameContextMachine) countFlagsMachine
  let equal := composePolyMachines (pairOutputMachine row column) natEqualityMachine
  let afterRow := composePolyMachines payload takeFramePayloadMachine
  let entries := composePolyMachines afterRow takeFramePayloadMachine
  composePolyMachines (pairOutputMachine equal entries) selectFramedWordMachine

private theorem ellipsoid_initial_matrix_entry_machine_computes {n : ℕ}
    (diagonal zero : Word) (i j : Fin n) :
    ellipsoidInitialMatrixEntryMachine.computes
      (slackContextWord (unaryNatWord j.val)
        (slackContextWord (unaryNatWord i.val) (slackContextWord (unaryNatWord n) (slackContextWord diagonal zero))))
      (if i = j then diagonal else zero) := by
  let entries := slackContextWord diagonal zero
  let fields := slackContextWord (unaryNatWord n) entries
  let payload := slackContextWord (unaryNatWord i.val) fields
  have hColumn := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (unaryNatWord j.val) payload) (count_unary_nat_word_machine_computes j.val)
  have hPayload := take_frame_payload_computes (unaryNatWord j.val) payload
  have hRow := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hPayload (keep_frame_context_machine_computes (unaryNatWord i.val) fields))
    (count_unary_nat_word_machine_computes i.val)
  have hEqual := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hRow hColumn)
    (nat_equality_machine_computes i.val j.val)
  have hEq : decide (i.val = j.val) = decide (i = j) :=
    Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, Fin.val_inj])
  rw [hEq] at hEqual
  have hEntries := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hPayload (take_frame_payload_computes (unaryNatWord i.val) fields))
    (take_frame_payload_computes (unaryNatWord n) entries)
  have hRun := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hEqual hEntries)
    (select_framed_word_machine_computes (decide (i = j)) diagonal zero)
  have hPick : (if decide (i = j) then diagonal else zero) = (if i = j then diagonal else zero) := by simp only [decide_eq_true_eq]
  rwa [hPick] at hRun

private noncomputable def ellipsoidInitialMatrixRowMachine : PolyMachine :=
  let count := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let row := mapWordMachine (fun b => [b]) []
  composePolyMachines (pairOutputMachine count row) (unaryIndexedBatchMachine ellipsoidInitialMatrixEntryMachine)

private noncomputable def ellipsoidInitialLayoutMachine : PolyMachine :=
  let fields := mapWordMachine (fun b => [b]) []
  let zero := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let center := composePolyMachines (pairOutputMachine keepFrameContextMachine zero) (unaryIndexedBatchMachine takeFramePayloadMachine)
  let shape := composePolyMachines (pairOutputMachine keepFrameContextMachine fields)
    (unaryIndexedBatchMachine ellipsoidInitialMatrixRowMachine)
  composePolyMachines (concatenateOutputsMachine center shape) (addWordPrefixMachine [false, false])

private theorem ellipsoid_initial_layout_machine_computes (n : ℕ) (diagonal zero : Word) :
    ellipsoidInitialLayoutMachine.computes (slackContextWord (unaryNatWord n) (slackContextWord diagonal zero))
      ([false, false] ++ ((List.finRange n).flatMap (fun _ => zero) ++
        (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j => if i = j then diagonal else zero)))) := by
  let entries := slackContextWord diagonal zero
  let fields := slackContextWord (unaryNatWord n) entries
  have hCount := keep_frame_context_machine_computes (unaryNatWord n) entries
  have hZero := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes (unaryNatWord n) entries)
    (take_frame_payload_computes diagonal zero)
  have hCenter := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hCount hZero)
    (unary_indexed_batch_machine_computes takeFramePayloadMachine n zero (fun _ => zero)
      (fun i => take_frame_payload_computes (unaryNatWord i.val) zero))
  let row := fun i : Fin n => (List.finRange n).flatMap (fun j => if i = j then diagonal else zero)
  have hRow (i : Fin n) : ellipsoidInitialMatrixRowMachine.computes (slackContextWord (unaryNatWord i.val) fields) (row i) := by
    let input := slackContextWord (unaryNatWord i.val) fields
    have hRowCount := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes (unaryNatWord i.val) fields) hCount
    have hCopy := map_word_machine_computes (fun b => [b]) [] input
    rw [List.flatMap_singleton', List.append_nil] at hCopy
    have hRowRun := unary_indexed_batch_machine_computes ellipsoidInitialMatrixEntryMachine n input
      (fun j => if i = j then diagonal else zero) (fun j => ellipsoid_initial_matrix_entry_machine_computes diagonal zero i j)
    exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hRowCount hCopy) hRowRun
  have hFields := map_word_machine_computes (fun b => [b]) [] fields
  rw [List.flatMap_singleton', List.append_nil] at hFields
  have hShape := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hCount hFields)
    (unary_indexed_batch_machine_computes ellipsoidInitialMatrixRowMachine n fields row hRow)
  exact compose_poly_machines_computes _ _ _ _ _ (concatenate_outputs_machine_computes hCenter hShape)
    (add_word_prefix_machine_computes [false, false] _)

private theorem ellipsoid_initial_state_layout_machine_computes (n L grid width : ℕ) :
    let cell := fun q => ellipsoidFixedIntWord width (scaledEllipsoidInteger grid q)
    let diagonal := cell (((2 : ℚ) ^ lpEllipsoidOuterExponent L n) ^ 2)
    let zero := cell 0
    ellipsoidInitialLayoutMachine.computes (slackContextWord (unaryNatWord n) (slackContextWord diagonal zero))
      (rationalEllipsoidStateWord grid width (⟨0, initialLPEllipsoidShape L n, none⟩ : RationalEllipsoidState n)) := by
  let cell := fun q => ellipsoidFixedIntWord width (scaledEllipsoidInteger grid q)
  let zero := cell 0
  let outer := lpEllipsoidOuterExponent L n
  let diagonal := cell (((2 : ℚ) ^ outer) ^ 2)
  have hRun := ellipsoid_initial_layout_machine_computes n diagonal zero
  have hWire : rationalEllipsoidStateWord grid width (⟨0, initialLPEllipsoidShape L n, none⟩ : RationalEllipsoidState n) =
      [false, false] ++ ((List.finRange n).flatMap (fun _ => zero) ++
        (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j => if i = j then diagonal else zero))) := by
    have hEntry (i j : Fin n) : cell (initialLPEllipsoidShape (K := ℚ) L n i j) =
        (if i = j then diagonal else zero) := by
      by_cases h : i = j <;> simp only [h, initialLPEllipsoidShape, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        ite_true, ite_false, mul_zero, mul_one, diagonal, zero, outer]
    simp only [rationalEllipsoidStateWord, Option.isSome_none, Option.getD_none, Pi.zero_apply,
      ← List.append_assoc, zero, cell]
    change [false, false] ++ ((List.finRange n).flatMap (fun _ => zero) ++
      (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j => cell (initialLPEllipsoidShape (K := ℚ) L n i j)))) = _
    simp only [hEntry, List.append_assoc, zero, cell]
  rwa [← hWire] at hRun

private noncomputable def binaryLPEllipsoidInitialMachine : PolyMachine :=
  composePolyMachines (pairOutputMachine listedLPDimensionTicksMachine
    (pairOutputMachine ellipsoidInitialDiagonalSlotMachine ellipsoidInitialZeroSlotMachine)) ellipsoidInitialLayoutMachine

private theorem binary_lp_ellipsoid_initial_machine_computes (lp : ListedRationalLP) (hr : ListedLPRectangular lp) :
    let L := (listedLPWord lp).length
    let n := lp.1.length
    let steps := lpEllipsoidCutCount L n
    let grid := ellipsoidGridExponent n steps
    let outer := lpEllipsoidOuterExponent L n
    let width := ellipsoidSlotWidth grid outer steps
    binaryLPEllipsoidInitialMachine.computes (listedLPWord lp)
      (rationalEllipsoidStateWord grid width (rationalEllipsoidRun (listedLPCoefficients lp hr) (listedLPRhs lp) L steps 0)) := by
  let L := (listedLPWord lp).length
  let n := lp.1.length
  let steps := lpEllipsoidCutCount L n
  let grid := ellipsoidGridExponent n steps
  let outer := lpEllipsoidOuterExponent L n
  let width := ellipsoidSlotWidth grid outer steps
  have hFields := pair_output_machine_computes _ _ _ _ _ (listed_lp_dimension_ticks_machine_computes lp)
    (pair_output_machine_computes _ _ _ _ _ (ellipsoid_initial_diagonal_slot_machine_computes lp)
      (ellipsoid_initial_zero_slot_machine_computes lp))
  exact compose_poly_machines_computes _ _ _ _ _ hFields (ellipsoid_initial_state_layout_machine_computes n L grid width)

end BoundedWeights.ExactLP
