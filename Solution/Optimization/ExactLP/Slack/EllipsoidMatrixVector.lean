module

public import Solution.Optimization.ExactLP.Slack.BinaryRationalRowQuery
public import Solution.Optimization.ExactLP.Slack.EllipsoidShapeLookup
import all Solution.Optimization.ExactLP.Slack.BinaryRationalRowQuery
import all Solution.Optimization.ExactLP.Slack.EllipsoidShapeLookup
import Solution.Optimization.ExactLP.Imports

/-! # Multiplying the stored ellipsoid shape by a cut normal -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open scoped Matrix

private def binaryRationalVectorWire {n : ℕ} (x : Fin n → BinaryRationalWord) : Word :=
  wordBatch (List.ofFn (fun j => (x j).wire))

private theorem binary_rational_vector_at_machine_computes {n : ℕ} (x : Fin n → BinaryRationalWord) (j : Fin n) :
    unaryWordBatchAtMachine.computes (slackContextWord (unaryNatWord j.val) (binaryRationalVectorWire x))
      (x j).wire := by
  have hj : j.val < (List.ofFn (fun k => (x k).wire)).length := by
    simpa only [List.length_ofFn] using j.isLt
  simpa only [binaryRationalVectorWire, List.getElem_ofFn] using
    unary_word_batch_at_machine_computes (List.ofFn (fun k => (x k).wire)) j.val hj

private def ellipsoidMatrixVectorInputWord (n : ℕ) (state normal : Word) : Word :=
  slackContextWord (unaryNatWord n) (slackContextWord state normal)

private noncomputable def ellipsoidMatrixVectorPairMachine : PolyMachine :=
  let column := keepFrameContextMachine
  let afterColumn := takeFramePayloadMachine
  let row := composePolyMachines afterColumn keepFrameContextMachine
  let fields := composePolyMachines afterColumn takeFramePayloadMachine
  let count := composePolyMachines fields keepFrameContextMachine
  let operands := composePolyMachines fields takeFramePayloadMachine
  let state := composePolyMachines operands keepFrameContextMachine
  let vector := composePolyMachines operands takeFramePayloadMachine
  let shape := composePolyMachines (pairOutputMachine row (pairOutputMachine column (pairOutputMachine count state)))
    ellipsoidShapeAtMachine
  let normal := composePolyMachines (pairOutputMachine column vector) unaryWordBatchAtMachine
  composePolyMachines (pairOutputMachine shape normal) batchEntryMachine

private theorem ellipsoid_matrix_vector_pair_machine_computes {n outer step grid steps : ℕ}
    {s : RationalEllipsoidState n} (h : EllipsoidWireBounds s outer step grid) (hj : step ≤ steps)
    (g : Fin n → BinaryRationalWord) (i j : Fin n) :
    let width := ellipsoidSlotWidth grid outer steps
    let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
    let fields := ellipsoidMatrixVectorInputWord n state (binaryRationalVectorWire g)
    ellipsoidMatrixVectorPairMachine.computes
      (slackContextWord (unaryNatWord j.val) (slackContextWord (unaryNatWord i.val) fields))
      (batchEntryWord (binaryRationalPairWire (ellipsoidShapeRationalWord grid width s i j, g j))) := by
  let width := ellipsoidSlotWidth grid outer steps
  let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
  let vector := binaryRationalVectorWire g
  let operands := slackContextWord state vector
  let fields := ellipsoidMatrixVectorInputWord n state vector
  let afterColumn := slackContextWord (unaryNatWord i.val) fields
  have hColumn := keep_frame_context_machine_computes (unaryNatWord j.val) afterColumn
  have hAfterColumn := take_frame_payload_computes (unaryNatWord j.val) afterColumn
  have hRow := compose_poly_machines_computes _ _ _ _ _ hAfterColumn (keep_frame_context_machine_computes (unaryNatWord i.val) fields)
  have hFields := compose_poly_machines_computes _ _ _ _ _ hAfterColumn (take_frame_payload_computes (unaryNatWord i.val) fields)
  have hCount := compose_poly_machines_computes _ _ _ _ _ hFields (keep_frame_context_machine_computes (unaryNatWord n) operands)
  have hOperands := compose_poly_machines_computes _ _ _ _ _ hFields (take_frame_payload_computes (unaryNatWord n) operands)
  have hState := compose_poly_machines_computes _ _ _ _ _ hOperands (keep_frame_context_machine_computes state vector)
  have hVector := compose_poly_machines_computes _ _ _ _ _ hOperands (take_frame_payload_computes state vector)
  have hAddress := pair_output_machine_computes _ _ _ _ _ hRow
    (pair_output_machine_computes _ _ _ _ _ hColumn (pair_output_machine_computes _ _ _ _ _ hCount hState))
  have hShape := compose_poly_machines_computes _ _ _ _ _ hAddress (ellipsoid_shape_at_machine_computes h hj i j)
  have hNormal := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hColumn hVector)
    (binary_rational_vector_at_machine_computes g j)
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hShape hNormal)
    (batch_entry_machine_computes (binaryRationalPairWire (ellipsoidShapeRationalWord grid width s i j, g j)))

private noncomputable def ellipsoidMatrixVectorRowMachine : PolyMachine :=
  let count := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let input := mapWordMachine (fun b => [b]) []
  let pairs := composePolyMachines (pairOutputMachine count input) (unaryIndexedBatchMachine ellipsoidMatrixVectorPairMachine)
  composePolyMachines (composePolyMachines pairs binaryRationalDotMachine) batchEntryMachine

private theorem ellipsoid_matrix_vector_row_machine_computes {n outer step grid steps : ℕ}
    {s : RationalEllipsoidState n} (h : EllipsoidWireBounds s outer step grid) (hj : step ≤ steps)
    (g : Fin n → BinaryRationalWord) (hg : ∀ j, (g j).valid) (i : Fin n) :
    let width := ellipsoidSlotWidth grid outer steps
    let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
    let fields := ellipsoidMatrixVectorInputWord n state (binaryRationalVectorWire g)
    ∃ q : BinaryRationalWord, q.valid ∧ q.value = (s.shape *ᵥ (fun j => (g j).value)) i ∧
      ellipsoidMatrixVectorRowMachine.computes (slackContextWord (unaryNatWord i.val) fields) (batchEntryWord q.wire) := by
  let width := ellipsoidSlotWidth grid outer steps
  let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
  let vector := binaryRationalVectorWire g
  let fields := ellipsoidMatrixVectorInputWord n state vector
  let input := slackContextWord (unaryNatWord i.val) fields
  let pair := fun j => (ellipsoidShapeRationalWord grid width s i j, g j)
  let pairs := List.ofFn pair
  have hCount := compose_poly_machines_computes _ _ _ _ _
    (take_frame_payload_computes (unaryNatWord i.val) fields)
    (keep_frame_context_machine_computes (unaryNatWord n) (slackContextWord state vector))
  have hInput := map_word_machine_computes (fun b => [b]) [] input
  rw [List.flatMap_singleton', List.append_nil] at hInput
  have hEntries := unary_indexed_batch_machine_computes ellipsoidMatrixVectorPairMachine n input
    (fun j => batchEntryWord (binaryRationalPairWire (pair j)))
    (fun j => ellipsoid_matrix_vector_pair_machine_computes h hj g i j)
  have hWire : (List.finRange n).flatMap (fun j => batchEntryWord (binaryRationalPairWire (pair j))) =
      wordBatch (pairs.map binaryRationalPairWire) := by
    simp only [pairs, List.ofFn_eq_map, wordBatch, List.map_map, List.flatMap_map, Function.comp_def]
  rw [hWire] at hEntries
  have hPairRun := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hCount hInput) hEntries
  have hValid : ∀ p ∈ pairs, p.1.valid ∧ p.2.valid := by
    intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨ellipsoid_shape_rational_word_valid grid width s i j, hg j⟩
  obtain ⟨q, hQ, hValue, hDot⟩ := binary_rational_dot_machine_computes pairs hValid
  refine ⟨q, hQ, ?_, compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hPairRun hDot) (batch_entry_machine_computes q.wire)⟩
  simp only [hValue, pairs, pair, List.map_ofFn, List.sum_ofFn, Function.comp_def, binaryRationalPairValue,
    ellipsoid_shape_rational_word_value grid width s i _ (h.shape_on_grid i _), Matrix.mulVec, dotProduct]

private noncomputable def ellipsoidMatrixVectorMachine : PolyMachine :=
  let input := mapWordMachine (fun b => [b]) []
  composePolyMachines (pairOutputMachine keepFrameContextMachine input)
    (unaryIndexedBatchMachine ellipsoidMatrixVectorRowMachine)

/-- Compute the exact product of the stored shape matrix and an encoded normal. -/
private theorem ellipsoid_matrix_vector_machine_computes {n outer step grid steps : ℕ}
    {s : RationalEllipsoidState n} (h : EllipsoidWireBounds s outer step grid) (hj : step ≤ steps)
    (g : Fin n → BinaryRationalWord) (hg : ∀ j, (g j).valid) :
    let width := ellipsoidSlotWidth grid outer steps
    let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
    ∃ v : Fin n → BinaryRationalWord, (∀ j, (v j).valid) ∧
      (fun j => (v j).value) = s.shape *ᵥ (fun j => (g j).value) ∧
      ellipsoidMatrixVectorMachine.computes (ellipsoidMatrixVectorInputWord n state (binaryRationalVectorWire g))
        (binaryRationalVectorWire v) := by
  let width := ellipsoidSlotWidth grid outer steps
  let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
  let vector := binaryRationalVectorWire g
  let input := ellipsoidMatrixVectorInputWord n state vector
  choose v hValid hValue hRow using fun i => ellipsoid_matrix_vector_row_machine_computes h hj g hg i
  have hCount := keep_frame_context_machine_computes (unaryNatWord n) (slackContextWord state vector)
  have hInput := map_word_machine_computes (fun b => [b]) [] input
  rw [List.flatMap_singleton', List.append_nil] at hInput
  have hBatch := unary_indexed_batch_machine_computes ellipsoidMatrixVectorRowMachine n input
    (fun i => batchEntryWord (v i).wire) hRow
  have hWire : (List.finRange n).flatMap (fun i => batchEntryWord (v i).wire) = binaryRationalVectorWire v := by
    simp only [binaryRationalVectorWire, List.ofFn_eq_map, wordBatch, List.flatMap_map]
  rw [hWire] at hBatch
  exact ⟨v, hValid, funext hValue, compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hCount hInput) hBatch⟩

end BoundedWeights.ExactLP
