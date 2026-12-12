module

public import Solution.Optimization.ExactLP.Slack.EllipsoidShapeLookup
import all Solution.Optimization.ExactLP.Slack.EllipsoidShapeLookup
import Solution.Optimization.ExactLP.Imports

/-! # Rounding one entry of the updated ellipsoid shape -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open scoped Matrix

private def ellipsoidShapeEntryWord (old left right projection scale : BinaryRationalWord) : Word :=
  slackContextWord old.wire (slackContextWord left.wire
    (slackContextWord right.wire (slackContextWord projection.wire scale.wire)))

private noncomputable def ellipsoidShapeEntryRationalMachine : PolyMachine :=
  let old := keepFrameContextMachine
  let direction := takeFramePayloadMachine
  let left := composePolyMachines direction keepFrameContextMachine
  let afterLeft := composePolyMachines direction takeFramePayloadMachine
  let right := composePolyMachines afterLeft keepFrameContextMachine
  let factors := composePolyMachines afterLeft takeFramePayloadMachine
  let projection := composePolyMachines factors keepFrameContextMachine
  let scale := composePolyMachines factors takeFramePayloadMachine
  let product := composePolyMachines (pairOutputMachine left right) binaryRationalMultiplicationMachine
  let correction := composePolyMachines (pairOutputMachine projection product) binaryRationalMultiplicationMachine
  let projected := composePolyMachines (pairOutputMachine old correction) (binaryRationalAddSubMachine true)
  composePolyMachines (pairOutputMachine scale projected) binaryRationalMultiplicationMachine

private theorem ellipsoid_shape_entry_rational_machine_computes (old left right projection scale : BinaryRationalWord)
    (hOld : old.valid) (hLeft : left.valid) (hRight : right.valid) (hProjection : projection.valid)
    (hScale : scale.valid) :
    ∃ entry : BinaryRationalWord, entry.valid ∧
      entry.value = scale.value * (old.value - projection.value * (left.value * right.value)) ∧
      ellipsoidShapeEntryRationalMachine.computes (ellipsoidShapeEntryWord old left right projection scale) entry.wire := by
  let factors := slackContextWord projection.wire scale.wire
  let afterLeft := slackContextWord right.wire factors
  let direction := slackContextWord left.wire afterLeft
  have hOldRun := keep_frame_context_machine_computes old.wire direction
  have hDirection := take_frame_payload_computes old.wire direction
  have hLeftRun := compose_poly_machines_computes _ _ _ _ _ hDirection (keep_frame_context_machine_computes left.wire afterLeft)
  have hAfterLeft := compose_poly_machines_computes _ _ _ _ _ hDirection (take_frame_payload_computes left.wire afterLeft)
  have hRightRun := compose_poly_machines_computes _ _ _ _ _ hAfterLeft (keep_frame_context_machine_computes right.wire factors)
  have hFactors := compose_poly_machines_computes _ _ _ _ _ hAfterLeft (take_frame_payload_computes right.wire factors)
  have hProjectionRun := compose_poly_machines_computes _ _ _ _ _ hFactors
    (keep_frame_context_machine_computes projection.wire scale.wire)
  have hScaleRun := compose_poly_machines_computes _ _ _ _ _ hFactors
    (take_frame_payload_computes projection.wire scale.wire)
  obtain ⟨product, hProduct, _, hProductVal, _, _, hMul⟩ :=
    binary_rational_multiplication_machine_computes left right hLeft hRight
  obtain ⟨correction, hCorrection, _, hCorrectionVal, _, _, hCorrect⟩ :=
    binary_rational_multiplication_machine_computes projection product hProjection hProduct
  obtain ⟨projected, hProjected, _, hProjectedVal, _, _, hSub⟩ :=
    binary_rational_add_sub_machine_computes true old correction hOld hCorrection
  obtain ⟨entry, hEntry, _, hEntryVal, _, _, hCompute⟩ :=
    binary_rational_multiplication_machine_computes scale projected hScale hProjected
  have hProductRun := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hLeftRun hRightRun) hMul
  have hCorrectRun := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hProjectionRun hProductRun) hCorrect
  have hProjectedRun := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hOldRun hCorrectRun) hSub
  refine ⟨entry, hEntry, ?_, compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hScaleRun hProjectedRun) hCompute⟩
  simp only [hEntryVal, hProjectedVal, ite_true, hCorrectionVal, hProductVal]

private noncomputable def ellipsoidShapeRoundEntryMachine : PolyMachine :=
  let grid := keepFrameContextMachine
  let data := takeFramePayloadMachine
  let diagonal := composePolyMachines data keepFrameContextMachine
  let exactEntry := composePolyMachines (composePolyMachines data takeFramePayloadMachine) ellipsoidShapeEntryRationalMachine
  let rounded := composePolyMachines (pairOutputMachine grid exactEntry) binaryDyadicFloorMachine
  composePolyMachines (pairOutputMachine rounded diagonal) (signedBinaryAddSubMachine false)

/-- Round the new entry downward and add the outward correction in grid units. -/
private theorem ellipsoid_shape_round_entry_machine_computes (grid : ℕ) (diagonal : Word) (hDiagonal : diagonal ≠ [])
    (old left right projection scale : BinaryRationalWord)
    (hOld : old.valid) (hLeft : left.valid) (hRight : right.valid) (hProjection : projection.valid)
    (hScale : scale.valid) :
    ∃ mantissa : Word, (signedBinaryWordValue mantissa : ℚ) / dyadicGrid grid =
        dyadicFloor grid (scale.value * (old.value - projection.value * (left.value * right.value))) +
          (signedBinaryWordValue diagonal : ℚ) / dyadicGrid grid ∧
      mantissa.head? = some (decide (signedBinaryWordValue mantissa < 0)) ∧
      ellipsoidShapeRoundEntryMachine.computes
        (slackContextWord (unaryNatWord grid) (slackContextWord diagonal (ellipsoidShapeEntryWord old left right projection scale)))
        mantissa := by
  let entry := ellipsoidShapeEntryWord old left right projection scale
  let data := slackContextWord diagonal entry
  have hGrid := keep_frame_context_machine_computes (unaryNatWord grid) data
  have hData := take_frame_payload_computes (unaryNatWord grid) data
  have hDiag := compose_poly_machines_computes _ _ _ _ _ hData (keep_frame_context_machine_computes diagonal entry)
  have hOperands := compose_poly_machines_computes _ _ _ _ _ hData (take_frame_payload_computes diagonal entry)
  obtain ⟨q, hq, hValue, hEntry⟩ :=
    ellipsoid_shape_entry_rational_machine_computes old left right projection scale hOld hLeft hRight hProjection hScale
  have hExact := compose_poly_machines_computes _ _ _ _ _ hOperands hEntry
  obtain ⟨rounded, hRounded, hSign, hFloor⟩ := binary_dyadic_floor_machine_computes grid q hq
  have hRound := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hGrid hExact) hFloor
  obtain ⟨mantissa, _, hMantissaSign, hMantissa, hAdd⟩ :=
    signed_binary_add_sub_machine_computes false rounded diagonal (signed_word_ne_nil_of_sign hSign) hDiagonal
  refine ⟨mantissa, ?_, hMantissaSign, compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hRound hDiag) hAdd⟩
  simp only [hMantissa, Bool.false_eq_true, ite_false, Int.cast_add, add_div, hRounded, hValue]

private def ellipsoidDiagonalCorrectionWord (n : ℕ) (diagonal : Bool) : Word :=
  false :: Computability.encodeNat (if diagonal then n else 0)

private theorem ellipsoid_diagonal_correction_word_value {n : ℕ} (i j : Fin n) :
    (signedBinaryWordValue (ellipsoidDiagonalCorrectionWord n (decide (i = j))) : ℚ) =
      if i = j then (n : ℚ) else 0 := by
  simp only [ellipsoidDiagonalCorrectionWord, signedBinaryWordValue, Bool.false_eq_true, ite_false,
    binary_word_value_encode, decide_eq_true_eq, Nat.cast_ite, Nat.cast_zero, Int.cast_ite, Int.cast_natCast, Int.cast_zero]

private theorem dyadic_rounded_cut_shape_entry {n : ℕ} (grid : ℕ) (inflation : ℚ)
    (Q : Matrix (Fin n) (Fin n) ℚ) (g : Fin n → ℚ) (i j : Fin n) :
    let v := Q *ᵥ g
    let projection := (2 / ((n : ℚ) + 1)) / (g ⬝ᵥ v)
    let scale := (1 + inflation) ^ 2 * ((n : ℚ) ^ 2 / ((n : ℚ) ^ 2 - 1))
    dyadicRoundedCutShape grid inflation Q g i j =
      dyadicFloor grid (scale * (Q i j - projection * (v i * v j))) +
        (if i = j then (n : ℚ) else 0) / dyadicGrid grid := by
  dsimp only [dyadicRoundedCutShape, outwardRoundedShape, ellipsoidCutShape, Matrix.add_apply, Matrix.map_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.vecMulVec_apply]
  rw [← mul_assoc]
  rw [Matrix.one_apply]
  split <;> simp [div_eq_mul_inv]

private noncomputable def ellipsoidShapeUpdateSlotMachine : PolyMachine :=
  ellipsoidGridSlotMachine ellipsoidShapeRoundEntryMachine

private theorem ellipsoid_shape_update_slot_machine_computes {n outer step grid steps : ℕ}
    {s : RationalEllipsoidState n} (h : EllipsoidWireBounds s outer step grid)
    (g : Fin n → ℚ) (inflation : ℚ) (i j : Fin n) (left right projection scale : BinaryRationalWord)
    (hLeft : left.valid) (hRight : right.valid) (hProjection : projection.valid) (hScale : scale.valid)
    (hL : left.value = (s.shape *ᵥ g) i) (hR : right.value = (s.shape *ᵥ g) j)
    (hP : projection.value = (2 / ((n : ℚ) + 1)) / (g ⬝ᵥ (s.shape *ᵥ g)))
    (hS : scale.value = (1 + inflation) ^ 2 * ((n : ℚ) ^ 2 / ((n : ℚ) ^ 2 - 1)))
    (hFit : (scaledEllipsoidInteger grid (dyadicRoundedCutShape grid inflation s.shape g i j)).natAbs.size ≤
      ellipsoidSlotWidth grid outer steps) :
    let width := ellipsoidSlotWidth grid outer steps
    let old := ellipsoidShapeRationalWord grid width s i j
    let data := slackContextWord (ellipsoidDiagonalCorrectionWord n (decide (i = j)))
      (ellipsoidShapeEntryWord old left right projection scale)
    ellipsoidShapeUpdateSlotMachine.computes (slackContextWord (unaryNatWord width) (slackContextWord (unaryNatWord grid) data))
      (ellipsoidFixedIntWord width (scaledEllipsoidInteger grid (dyadicRoundedCutShape grid inflation s.shape g i j))) := by
  let width := ellipsoidSlotWidth grid outer steps
  let old := ellipsoidShapeRationalWord grid width s i j
  let correction := ellipsoidDiagonalCorrectionWord n (decide (i = j))
  obtain ⟨mantissa, hValue, hSign, hRun⟩ := ellipsoid_shape_round_entry_machine_computes grid correction (List.cons_ne_nil _ _)
    old left right projection scale (ellipsoid_shape_rational_word_valid grid width s i j) hLeft hRight hProjection hScale
  have hOld : old.value = s.shape i j := ellipsoid_shape_rational_word_value grid width s i j (h.shape_on_grid i j)
  have hRounded : (signedBinaryWordValue mantissa : ℚ) / dyadicGrid grid =
      dyadicRoundedCutShape grid inflation s.shape g i j := by
    rw [hValue, hS, hP, hOld, hL, hR, ellipsoid_diagonal_correction_word_value, dyadic_rounded_cut_shape_entry]
  exact ellipsoid_grid_slot_machine_computes _ width grid _ _ ⟨mantissa, hRounded, hSign, hRun⟩ hFit

end BoundedWeights.ExactLP
