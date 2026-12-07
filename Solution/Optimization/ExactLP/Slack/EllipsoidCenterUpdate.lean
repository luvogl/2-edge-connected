module

public import Solution.Optimization.ExactLP.Slack.EllipsoidCutDirection
import all Solution.Optimization.ExactLP.Slack.EllipsoidCutDirection
import Solution.Optimization.ExactLP.Imports

/-! # Updating a fixed-width center coordinate after a cut -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open scoped Matrix

private def ellipsoidCenterUpdateInputWord (grid : ℕ) (center : Word) (v divisor quadratic : BinaryRationalWord) : Word :=
  slackContextWord (unaryNatWord grid)
    (slackContextWord center (slackContextWord v.wire (slackContextWord divisor.wire quadratic.wire)))

private noncomputable def ellipsoidCenterSubtractMachine : PolyMachine :=
  let grid := keepFrameContextMachine
  let operands := takeFramePayloadMachine
  let center := composePolyMachines operands keepFrameContextMachine
  let cut := composePolyMachines operands takeFramePayloadMachine
  let v := composePolyMachines cut keepFrameContextMachine
  let parameters := composePolyMachines cut takeFramePayloadMachine
  let divisor := composePolyMachines parameters keepFrameContextMachine
  let quadratic := composePolyMachines parameters takeFramePayloadMachine
  let scale := composePolyMachines (pairOutputMachine v divisor) binaryRationalDivisionMachine
  let displacement := composePolyMachines (pairOutputMachine grid (pairOutputMachine scale quadratic))
    binaryDyadicSqrtQuotientMachine
  composePolyMachines (pairOutputMachine center displacement) (signedBinaryAddSubMachine true)

/-- Both the stored center and its rounded displacement are on the same grid,
so the update subtracts the integer mantissas directly. -/
private theorem ellipsoid_center_subtract_machine_computes (grid : ℕ) (center : Word)
    (v divisor quadratic : BinaryRationalWord) (hCenter : center ≠ [])
    (hv : v.valid) (hDivisor : divisor.valid) (hDivisorValue : divisor.value ≠ 0)
    (hQuadratic : quadratic.valid) (hPositive : 0 < quadratic.value) :
    ∃ digits : Word, (signedBinaryWordValue digits : ℚ) / dyadicGrid grid =
        (signedBinaryWordValue center : ℚ) / dyadicGrid grid -
          dyadicSqrtQuotient grid (v.value / divisor.value) quadratic.value ∧
      digits.head? = some (decide (signedBinaryWordValue digits < 0)) ∧
      ellipsoidCenterSubtractMachine.computes (ellipsoidCenterUpdateInputWord grid center v divisor quadratic) digits := by
  let parameters := slackContextWord divisor.wire quadratic.wire
  let cut := slackContextWord v.wire parameters
  let operands := slackContextWord center cut
  have hGrid := keep_frame_context_machine_computes (unaryNatWord grid) operands
  have hOperands := take_frame_payload_computes (unaryNatWord grid) operands
  have hCenterRun := compose_poly_machines_computes _ _ _ _ _ hOperands (keep_frame_context_machine_computes center cut)
  have hCut := compose_poly_machines_computes _ _ _ _ _ hOperands (take_frame_payload_computes center cut)
  have hV := compose_poly_machines_computes _ _ _ _ _ hCut (keep_frame_context_machine_computes v.wire parameters)
  have hParameters := compose_poly_machines_computes _ _ _ _ _ hCut (take_frame_payload_computes v.wire parameters)
  have hDiv := compose_poly_machines_computes _ _ _ _ _ hParameters
    (keep_frame_context_machine_computes divisor.wire quadratic.wire)
  have hQuad := compose_poly_machines_computes _ _ _ _ _ hParameters
    (take_frame_payload_computes divisor.wire quadratic.wire)
  obtain ⟨scaled, hValid, hSign, hScaled, _, _, hDivide⟩ :=
    binary_rational_division_machine_computes v divisor hv hDivisor hDivisorValue
  have hScale := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hV hDiv) hDivide
  obtain ⟨offset, hOffset, hOffsetSign, hSqrt⟩ :=
    binary_dyadic_sqrt_quotient_machine_computes grid scaled quadratic hValid hSign hQuadratic hPositive
  have hDisplacement := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hGrid (pair_output_machine_computes _ _ _ _ _ hScale hQuad)) hSqrt
  obtain ⟨digits, _, hDigitSign, hValue, hSubtract⟩ :=
    signed_binary_add_sub_machine_computes true center offset hCenter (signed_word_ne_nil_of_sign hOffsetSign)
  refine ⟨digits, ?_, hDigitSign, compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hCenterRun hDisplacement) hSubtract⟩
  simp only [hValue, ite_true, Int.cast_sub, sub_div, hOffset, hScaled]

private noncomputable def ellipsoidCenterUpdateSlotMachine : PolyMachine :=
  ellipsoidGridSlotMachine ellipsoidCenterSubtractMachine

/-- Emit the same fixed-width slot as the mathematical rounded cut. The wire
bound for the successor state supplies the required width. -/
private theorem ellipsoid_center_update_slot_machine_computes {n outer step grid steps : ℕ}
    {s : RationalEllipsoidState n} (h : EllipsoidWireBounds s outer step grid)
    (g : Fin n → ℚ) (hg : g ≠ 0) (i : Fin n) (v divisor quadratic : BinaryRationalWord)
    (hv : v.valid) (hDivisor : divisor.valid) (hQuadratic : quadratic.valid)
    (hV : v.value = (s.shape *ᵥ g) i) (hD : divisor.value = (n : ℚ) + 1)
    (hQ : quadratic.value = g ⬝ᵥ (s.shape *ᵥ g))
    (hFit : (scaledEllipsoidInteger grid (dyadicCutCenter grid s.center s.shape g i)).natAbs.size ≤
      ellipsoidSlotWidth grid outer steps) :
    let width := ellipsoidSlotWidth grid outer steps
    let center := ellipsoidFixedIntWord width (scaledEllipsoidInteger grid (s.center i))
    ellipsoidCenterUpdateSlotMachine.computes
      (slackContextWord (unaryNatWord width) (ellipsoidCenterUpdateInputWord grid center v divisor quadratic))
      (ellipsoidFixedIntWord width (scaledEllipsoidInteger grid (dyadicCutCenter grid s.center s.shape g i))) := by
  let width := ellipsoidSlotWidth grid outer steps
  let center := ellipsoidFixedIntWord width (scaledEllipsoidInteger grid (s.center i))
  have hPositive : 0 < quadratic.value := by rw [hQ]; exact ellipsoid_cut_quadratic_pos h g hg
  have hNonzero : divisor.value ≠ 0 := by rw [hD]; positivity
  obtain ⟨digits, hOutput, hSign, hRun⟩ :=
    ellipsoid_center_subtract_machine_computes grid center v divisor quadratic (List.cons_ne_nil _ _)
      hv hDivisor hNonzero hQuadratic hPositive
  have hCenter : (signedBinaryWordValue center : ℚ) / dyadicGrid grid = s.center i :=
    ellipsoid_cell_roundtrip grid width (s.center i) (h.center_on_grid i)
  have hValue : (signedBinaryWordValue digits : ℚ) / dyadicGrid grid = dyadicCutCenter grid s.center s.shape g i := by
    rw [hOutput, hCenter, hV, hD, hQ]
    rfl
  exact ellipsoid_grid_slot_machine_computes _ width grid _ _ ⟨digits, hValue, hSign, hRun⟩ hFit

private def ellipsoidCenterUpdateFieldsWord {n : ℕ} (grid width : ℕ) (s : RationalEllipsoidState n)
    (v : Fin n → BinaryRationalWord) (divisor quadratic : BinaryRationalWord) : Word :=
  slackContextWord (ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s))
    (slackContextWord (binaryRationalVectorWire v) (slackContextWord divisor.wire quadratic.wire))

private noncomputable def ellipsoidCenterUpdateEntryMachine : PolyMachine :=
  let index := keepFrameContextMachine
  let fields := takeFramePayloadMachine
  let state := composePolyMachines fields keepFrameContextMachine
  let grid := composePolyMachines state keepFrameContextMachine
  let slots := composePolyMachines state takeFramePayloadMachine
  let width := composePolyMachines slots keepFrameContextMachine
  let center := composePolyMachines (pairOutputMachine index slots) ellipsoidSlotAtMachine
  let cut := composePolyMachines fields takeFramePayloadMachine
  let vector := composePolyMachines cut keepFrameContextMachine
  let v := composePolyMachines (pairOutputMachine index vector) unaryWordBatchAtMachine
  let parameters := composePolyMachines cut takeFramePayloadMachine
  let input := pairOutputMachine grid (pairOutputMachine center (pairOutputMachine v parameters))
  composePolyMachines (pairOutputMachine width input) ellipsoidCenterUpdateSlotMachine

private theorem ellipsoid_center_update_entry_machine_computes {n outer step grid steps : ℕ}
    {s : RationalEllipsoidState n} (h : EllipsoidWireBounds s outer step grid) (hj : step ≤ steps)
    (g : Fin n → ℚ) (hg : g ≠ 0) (i : Fin n) (v : Fin n → BinaryRationalWord) (divisor quadratic : BinaryRationalWord)
    (hv : (v i).valid) (hDivisor : divisor.valid) (hQuadratic : quadratic.valid)
    (hV : (v i).value = (s.shape *ᵥ g) i) (hD : divisor.value = (n : ℚ) + 1)
    (hQ : quadratic.value = g ⬝ᵥ (s.shape *ᵥ g))
    (hFit : (scaledEllipsoidInteger grid (dyadicCutCenter grid s.center s.shape g i)).natAbs.size ≤
      ellipsoidSlotWidth grid outer steps) :
    let width := ellipsoidSlotWidth grid outer steps
    ellipsoidCenterUpdateEntryMachine.computes
      (slackContextWord (unaryNatWord i.val) (ellipsoidCenterUpdateFieldsWord grid width s v divisor quadratic))
      (ellipsoidFixedIntWord width (scaledEllipsoidInteger grid (dyadicCutCenter grid s.center s.shape g i))) := by
  let width := ellipsoidSlotWidth grid outer steps
  let raw := rationalEllipsoidStateWord grid width s
  let slots := slackContextWord (unaryNatWord width) raw
  let state := ellipsoidSlotAccessWord grid width raw
  let parameters := slackContextWord divisor.wire quadratic.wire
  let cut := slackContextWord (binaryRationalVectorWire v) parameters
  let fields := ellipsoidCenterUpdateFieldsWord grid width s v divisor quadratic
  let center := ellipsoidFixedIntWord width (scaledEllipsoidInteger grid (s.center i))
  have hIndex := keep_frame_context_machine_computes (unaryNatWord i.val) fields
  have hFields := take_frame_payload_computes (unaryNatWord i.val) fields
  have hState := compose_poly_machines_computes _ _ _ _ _ hFields (keep_frame_context_machine_computes state cut)
  have hGrid := compose_poly_machines_computes _ _ _ _ _ hState (keep_frame_context_machine_computes (unaryNatWord grid) slots)
  have hSlots := compose_poly_machines_computes _ _ _ _ _ hState (take_frame_payload_computes (unaryNatWord grid) slots)
  have hWidth := compose_poly_machines_computes _ _ _ _ _ hSlots (keep_frame_context_machine_computes (unaryNatWord width) raw)
  obtain ⟨before, after, hRaw, hOffset, hLength⟩ := ellipsoid_center_slot_layout h hj i
  have hRead := ellipsoid_slot_at_machine_computes i.val width before center after hOffset hLength
  change raw = before ++ (center ++ after) at hRaw
  rw [← hRaw] at hRead
  have hCenter := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hIndex hSlots) hRead
  have hCut := compose_poly_machines_computes _ _ _ _ _ hFields (take_frame_payload_computes state cut)
  have hVector := compose_poly_machines_computes _ _ _ _ _ hCut
    (keep_frame_context_machine_computes (binaryRationalVectorWire v) parameters)
  have hVEntry := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hIndex hVector)
    (binary_rational_vector_at_machine_computes v i)
  have hParameters := compose_poly_machines_computes _ _ _ _ _ hCut
    (take_frame_payload_computes (binaryRationalVectorWire v) parameters)
  have hInput := pair_output_machine_computes _ _ _ _ _ hGrid
    (pair_output_machine_computes _ _ _ _ _ hCenter (pair_output_machine_computes _ _ _ _ _ hVEntry hParameters))
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hWidth hInput)
    (ellipsoid_center_update_slot_machine_computes h g hg i (v i) divisor quadratic hv hDivisor hQuadratic hV hD hQ hFit)

private noncomputable def ellipsoidCenterUpdateMachine : PolyMachine :=
  unaryIndexedBatchMachine ellipsoidCenterUpdateEntryMachine

/-- Rebuild the stored center region in coordinate order after a nonzero cut. -/
private theorem ellipsoid_center_update_machine_computes {n outer step grid steps : ℕ}
    {s : RationalEllipsoidState n} (h : EllipsoidWireBounds s outer step grid) (hj : step ≤ steps)
    (g : Fin n → ℚ) (hg : g ≠ 0) (v : Fin n → BinaryRationalWord) (divisor quadratic : BinaryRationalWord)
    (hv : ∀ i, (v i).valid) (hDivisor : divisor.valid) (hQuadratic : quadratic.valid)
    (hV : (fun i => (v i).value) = s.shape *ᵥ g) (hD : divisor.value = (n : ℚ) + 1)
    (hQ : quadratic.value = g ⬝ᵥ (s.shape *ᵥ g))
    (hFit : ∀ i, (scaledEllipsoidInteger grid (dyadicCutCenter grid s.center s.shape g i)).natAbs.size ≤
      ellipsoidSlotWidth grid outer steps) :
    let width := ellipsoidSlotWidth grid outer steps
    ellipsoidCenterUpdateMachine.computes
      (slackContextWord (unaryNatWord n) (ellipsoidCenterUpdateFieldsWord grid width s v divisor quadratic))
      ((List.finRange n).flatMap (fun i =>
        ellipsoidFixedIntWord width (scaledEllipsoidInteger grid (dyadicCutCenter grid s.center s.shape g i)))) := by
  let width := ellipsoidSlotWidth grid outer steps
  exact unary_indexed_batch_machine_computes ellipsoidCenterUpdateEntryMachine n
    (ellipsoidCenterUpdateFieldsWord grid width s v divisor quadratic) _ (fun i =>
      ellipsoid_center_update_entry_machine_computes h hj g hg i v divisor quadratic (hv i) hDivisor hQuadratic
        (congrFun hV i) hD hQ (hFit i))

end BoundedWeights.ExactLP
