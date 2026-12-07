module

public import Solution.Optimization.ExactLP.Slack.EllipsoidMatrixVector
public import Solution.Optimization.ExactLP.Slack.EllipsoidShapeEntry
public import Solution.Optimization.ExactLP.Slack.EllipsoidShapeFactors
import all Solution.Optimization.ExactLP.Slack.EllipsoidMatrixVector
import all Solution.Optimization.ExactLP.Slack.EllipsoidShapeEntry
import all Solution.Optimization.ExactLP.Slack.EllipsoidShapeFactors
import Solution.Optimization.ExactLP.Imports

/-! # Rebuilding the fixed-width ellipsoid shape region -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open scoped Matrix

private noncomputable def ellipsoidDiagonalCorrectionMachine : PolyMachine :=
  let n := composePolyMachines takeFramePayloadMachine unaryNatToBinaryRationalMachine
  let yes := composePolyMachines n keepFrameContextMachine
  let no := mapWordMachine (fun _ => []) (ellipsoidDiagonalCorrectionWord 0 false)
  composePolyMachines (pairOutputMachine keepFrameContextMachine (pairOutputMachine yes no)) selectFramedWordMachine

private theorem ellipsoid_diagonal_correction_machine_computes (n : ℕ) (flag : Bool) :
    ellipsoidDiagonalCorrectionMachine.computes (slackContextWord [flag] (unaryNatWord n))
      (ellipsoidDiagonalCorrectionWord n flag) := by
  let value := binaryRationalWordOfRat (n : ℚ)
  let ticks := unaryNatWord n
  let no := ellipsoidDiagonalCorrectionWord 0 false
  have hN := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes [flag] ticks)
    (unary_nat_to_binary_rational_machine_computes n)
  have hYes := compose_poly_machines_computes _ _ _ _ _ hN (keep_frame_context_machine_computes value.numerator value.denominator)
  have hNo := constant_word_machine_computes (slackContextWord [flag] ticks) no
  have hWire : value.numerator = ellipsoidDiagonalCorrectionWord n true := by
    simp only [value, binaryRationalWordOfRat, rationalNumeratorBits, ellipsoidDiagonalCorrectionWord, ite_true,
      Rat.num_natCast, Int.natAbs_natCast, Int.natCast_nonneg, not_lt_of_ge, decide_false]
  rw [hWire] at hYes
  have hRun := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (keep_frame_context_machine_computes [flag] ticks)
      (pair_output_machine_computes _ _ _ _ _ hYes hNo))
    (select_framed_word_machine_computes flag (ellipsoidDiagonalCorrectionWord n true) no)
  cases flag <;> exact hRun

private def ellipsoidShapeUpdateFieldsWord {n : ℕ} (grid width : ℕ) (s : RationalEllipsoidState n)
    (v : Fin n → BinaryRationalWord) (projection scale : BinaryRationalWord) : Word :=
  slackContextWord (unaryNatWord n) (slackContextWord (ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s))
    (slackContextWord (binaryRationalVectorWire v) (slackContextWord projection.wire scale.wire)))

private noncomputable def ellipsoidShapeUpdateEntryMachine : PolyMachine :=
  let col := keepFrameContextMachine
  let afterCol := takeFramePayloadMachine
  let row := composePolyMachines afterCol keepFrameContextMachine
  let fields := composePolyMachines afterCol takeFramePayloadMachine
  let n := composePolyMachines fields keepFrameContextMachine
  let afterCount := composePolyMachines fields takeFramePayloadMachine
  let state := composePolyMachines afterCount keepFrameContextMachine
  let values := composePolyMachines afterCount takeFramePayloadMachine
  let vector := composePolyMachines values keepFrameContextMachine
  let factors := composePolyMachines values takeFramePayloadMachine
  let grid := composePolyMachines state keepFrameContextMachine
  let width := composePolyMachines (composePolyMachines state takeFramePayloadMachine) keepFrameContextMachine
  let old := composePolyMachines (pairOutputMachine row (pairOutputMachine col (pairOutputMachine n state))) ellipsoidShapeAtMachine
  let rowNat := composePolyMachines row countFlagsMachine
  let colNat := composePolyMachines col countFlagsMachine
  let equal := composePolyMachines (pairOutputMachine rowNat colNat) natEqualityMachine
  let correction := composePolyMachines (pairOutputMachine equal n) ellipsoidDiagonalCorrectionMachine
  let left := composePolyMachines (pairOutputMachine row vector) unaryWordBatchAtMachine
  let right := composePolyMachines (pairOutputMachine col vector) unaryWordBatchAtMachine
  let entry := pairOutputMachine old (pairOutputMachine left (pairOutputMachine right factors))
  let rounded := pairOutputMachine grid (pairOutputMachine correction entry)
  composePolyMachines (pairOutputMachine width rounded) ellipsoidShapeUpdateSlotMachine

private theorem ellipsoid_shape_update_entry_machine_computes {n outer step grid steps : ℕ}
    {s : RationalEllipsoidState n} (h : EllipsoidWireBounds s outer step grid) (hj : step ≤ steps)
    (g : Fin n → ℚ) (inflation : ℚ) (i j : Fin n) (v : Fin n → BinaryRationalWord) (projection scale : BinaryRationalWord)
    (hv : ∀ i, (v i).valid) (hProjection : projection.valid) (hScale : scale.valid)
    (hV : (fun i => (v i).value) = s.shape *ᵥ g)
    (hP : projection.value = (2 / ((n : ℚ) + 1)) / (g ⬝ᵥ (s.shape *ᵥ g)))
    (hS : scale.value = (1 + inflation) ^ 2 * ((n : ℚ) ^ 2 / ((n : ℚ) ^ 2 - 1)))
    (hFit : (scaledEllipsoidInteger grid (dyadicRoundedCutShape grid inflation s.shape g i j)).natAbs.size ≤
      ellipsoidSlotWidth grid outer steps) :
    let width := ellipsoidSlotWidth grid outer steps
    let fields := ellipsoidShapeUpdateFieldsWord grid width s v projection scale
    ellipsoidShapeUpdateEntryMachine.computes (slackContextWord (unaryNatWord j.val) (slackContextWord (unaryNatWord i.val) fields))
      (ellipsoidFixedIntWord width (scaledEllipsoidInteger grid (dyadicRoundedCutShape grid inflation s.shape g i j))) := by
  let width := ellipsoidSlotWidth grid outer steps
  let raw := rationalEllipsoidStateWord grid width s
  let slots := slackContextWord (unaryNatWord width) raw
  let state := ellipsoidSlotAccessWord grid width raw
  let vector := binaryRationalVectorWire v
  let factors := slackContextWord projection.wire scale.wire
  let values := slackContextWord vector factors
  let afterCount := slackContextWord state values
  let fields := ellipsoidShapeUpdateFieldsWord grid width s v projection scale
  let afterCol := slackContextWord (unaryNatWord i.val) fields
  have hCol := keep_frame_context_machine_computes (unaryNatWord j.val) afterCol
  have hAfterCol := take_frame_payload_computes (unaryNatWord j.val) afterCol
  have hRow := compose_poly_machines_computes _ _ _ _ _ hAfterCol (keep_frame_context_machine_computes (unaryNatWord i.val) fields)
  have hFields := compose_poly_machines_computes _ _ _ _ _ hAfterCol (take_frame_payload_computes (unaryNatWord i.val) fields)
  have hCount := compose_poly_machines_computes _ _ _ _ _ hFields (keep_frame_context_machine_computes (unaryNatWord n) afterCount)
  have hAfterCount := compose_poly_machines_computes _ _ _ _ _ hFields (take_frame_payload_computes (unaryNatWord n) afterCount)
  have hState := compose_poly_machines_computes _ _ _ _ _ hAfterCount (keep_frame_context_machine_computes state values)
  have hValues := compose_poly_machines_computes _ _ _ _ _ hAfterCount (take_frame_payload_computes state values)
  have hGrid := compose_poly_machines_computes _ _ _ _ _ hState (keep_frame_context_machine_computes (unaryNatWord grid) slots)
  have hWidth := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hState (take_frame_payload_computes (unaryNatWord grid) slots))
    (keep_frame_context_machine_computes (unaryNatWord width) raw)
  have hVector := compose_poly_machines_computes _ _ _ _ _ hValues (keep_frame_context_machine_computes vector factors)
  have hFactors := compose_poly_machines_computes _ _ _ _ _ hValues (take_frame_payload_computes vector factors)
  have hOld := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hRow
    (pair_output_machine_computes _ _ _ _ _ hCol (pair_output_machine_computes _ _ _ _ _ hCount hState)))
    (ellipsoid_shape_at_machine_computes h hj i j)
  have hRowNat := compose_poly_machines_computes _ _ _ _ _ hRow (count_unary_nat_word_machine_computes i.val)
  have hColNat := compose_poly_machines_computes _ _ _ _ _ hCol (count_unary_nat_word_machine_computes j.val)
  have hEqual := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hRowNat hColNat)
    (nat_equality_machine_computes i.val j.val)
  have hEq : decide (i.val = j.val) = decide (i = j) :=
    Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, Fin.val_inj])
  rw [hEq] at hEqual
  have hCorrection := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hEqual hCount)
    (ellipsoid_diagonal_correction_machine_computes n (decide (i = j)))
  have hLeft := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hRow hVector)
    (binary_rational_vector_at_machine_computes v i)
  have hRight := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hCol hVector)
    (binary_rational_vector_at_machine_computes v j)
  have hEntry := pair_output_machine_computes _ _ _ _ _ hOld
    (pair_output_machine_computes _ _ _ _ _ hLeft (pair_output_machine_computes _ _ _ _ _ hRight hFactors))
  have hRounded := pair_output_machine_computes _ _ _ _ _ hGrid (pair_output_machine_computes _ _ _ _ _ hCorrection hEntry)
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hWidth hRounded)
    (ellipsoid_shape_update_slot_machine_computes h g inflation i j (v i) (v j) projection scale
      (hv i) (hv j) hProjection hScale (congrFun hV i) (congrFun hV j) hP hS hFit)

private noncomputable def ellipsoidShapeUpdateRowMachine : PolyMachine :=
  let dimension := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let row := mapWordMachine (fun b => [b]) []
  composePolyMachines (pairOutputMachine dimension row) (unaryIndexedBatchMachine ellipsoidShapeUpdateEntryMachine)

private noncomputable def ellipsoidShapeUpdateMachine : PolyMachine :=
  let fields := mapWordMachine (fun b => [b]) []
  composePolyMachines (pairOutputMachine keepFrameContextMachine fields)
    (unaryIndexedBatchMachine ellipsoidShapeUpdateRowMachine)

/-- Update and serialize every matrix entry in row-major order. -/
private theorem ellipsoid_shape_update_machine_computes {n outer step grid steps : ℕ}
    {s : RationalEllipsoidState n} (h : EllipsoidWireBounds s outer step grid) (hj : step ≤ steps)
    (g : Fin n → ℚ) (inflation : ℚ) (v : Fin n → BinaryRationalWord) (projection scale : BinaryRationalWord)
    (hv : ∀ i, (v i).valid) (hProjection : projection.valid) (hScale : scale.valid)
    (hV : (fun i => (v i).value) = s.shape *ᵥ g)
    (hP : projection.value = (2 / ((n : ℚ) + 1)) / (g ⬝ᵥ (s.shape *ᵥ g)))
    (hS : scale.value = (1 + inflation) ^ 2 * ((n : ℚ) ^ 2 / ((n : ℚ) ^ 2 - 1)))
    (hFit : ∀ i j, (scaledEllipsoidInteger grid (dyadicRoundedCutShape grid inflation s.shape g i j)).natAbs.size ≤
      ellipsoidSlotWidth grid outer steps) :
    let width := ellipsoidSlotWidth grid outer steps
    let result := dyadicRoundedCutShape grid inflation s.shape g
    ellipsoidShapeUpdateMachine.computes (ellipsoidShapeUpdateFieldsWord grid width s v projection scale)
      ((List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j =>
        ellipsoidFixedIntWord width (scaledEllipsoidInteger grid (result i j))))) := by
  let width := ellipsoidSlotWidth grid outer steps
  let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
  let values := slackContextWord (binaryRationalVectorWire v) (slackContextWord projection.wire scale.wire)
  let fields := ellipsoidShapeUpdateFieldsWord grid width s v projection scale
  let entry := fun (i j : Fin n) => ellipsoidFixedIntWord width
    (scaledEllipsoidInteger grid (dyadicRoundedCutShape grid inflation s.shape g i j))
  have hCount := keep_frame_context_machine_computes (unaryNatWord n) (slackContextWord state values)
  have hRow (i : Fin n) :
      ellipsoidShapeUpdateRowMachine.computes (slackContextWord (unaryNatWord i.val) fields)
        ((List.finRange n).flatMap (entry i)) := by
    let input := slackContextWord (unaryNatWord i.val) fields
    have hRowCount := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes (unaryNatWord i.val) fields) hCount
    have hCopy := map_word_machine_computes (fun b => [b]) [] input
    rw [List.flatMap_singleton', List.append_nil] at hCopy
    have hEntries := unary_indexed_batch_machine_computes ellipsoidShapeUpdateEntryMachine n input (entry i)
      (fun j => ellipsoid_shape_update_entry_machine_computes h hj g inflation i j v projection scale hv hProjection hScale
        hV hP hS (hFit i j))
    exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hRowCount hCopy) hEntries
  have hFields := map_word_machine_computes (fun b => [b]) [] fields
  rw [List.flatMap_singleton', List.append_nil] at hFields
  have hRows := unary_indexed_batch_machine_computes ellipsoidShapeUpdateRowMachine n fields
    (fun i => (List.finRange n).flatMap (entry i)) hRow
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hCount hFields) hRows

end BoundedWeights.ExactLP
