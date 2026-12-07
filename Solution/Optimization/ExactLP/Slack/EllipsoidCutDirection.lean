module

public import Solution.Optimization.ExactLP.Slack.EllipsoidMatrixVector
import all Solution.Optimization.ExactLP.Slack.EllipsoidMatrixVector
import Solution.Optimization.ExactLP.Imports

/-! # Exact vector and quadratic form for an ellipsoid cut -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open scoped Matrix

private theorem ellipsoid_cut_quadratic_pos {n outer step grid : ℕ} {s : RationalEllipsoidState n}
    (h : EllipsoidWireBounds s outer step grid) (g : Fin n → ℚ) (hg : g ≠ 0) :
    0 < g ⬝ᵥ (s.shape *ᵥ g) := by
  let gr := fun j => (g j : ℝ)
  have hgR : gr ≠ 0 := by
    intro hZero
    apply hg
    funext j
    have hj : (g j : ℝ) = 0 := congrFun hZero j
    exact_mod_cast hj
  have hNorm : 0 < gr ⬝ᵥ gr := by
    apply lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    exact fun he => hgR (dotProduct_self_eq_zero.mp he.symm)
  have hPos : 0 < ((g ⬝ᵥ (s.shape *ᵥ g) : ℚ) : ℝ) := by
    rw [rational_dot_mulVec_cast]
    exact (mul_pos (inverse_dyadic_pos _) hNorm).trans_le (h.shape.lower gr)
  exact_mod_cast hPos

private noncomputable def binaryRationalVectorDotPairMachine : PolyMachine :=
  let index := keepFrameContextMachine
  let operands := takeFramePayloadMachine
  let left := composePolyMachines (pairOutputMachine index (composePolyMachines operands keepFrameContextMachine))
    unaryWordBatchAtMachine
  let right := composePolyMachines (pairOutputMachine index (composePolyMachines operands takeFramePayloadMachine))
    unaryWordBatchAtMachine
  composePolyMachines (pairOutputMachine left right) batchEntryMachine

private theorem binary_rational_vector_dot_pair_machine_computes {n : ℕ}
    (x y : Fin n → BinaryRationalWord) (i : Fin n) :
    binaryRationalVectorDotPairMachine.computes
      (slackContextWord (unaryNatWord i.val) (slackContextWord (binaryRationalVectorWire x) (binaryRationalVectorWire y)))
      (batchEntryWord (binaryRationalPairWire (x i, y i))) := by
  let lhs := binaryRationalVectorWire x
  let rhs := binaryRationalVectorWire y
  let operands := slackContextWord lhs rhs
  have hIndex := keep_frame_context_machine_computes (unaryNatWord i.val) operands
  have hOperands := take_frame_payload_computes (unaryNatWord i.val) operands
  have hLhs := compose_poly_machines_computes _ _ _ _ _ hOperands (keep_frame_context_machine_computes lhs rhs)
  have hRhs := compose_poly_machines_computes _ _ _ _ _ hOperands (take_frame_payload_computes lhs rhs)
  have hLeft := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hIndex hLhs)
    (binary_rational_vector_at_machine_computes x i)
  have hRight := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hIndex hRhs)
    (binary_rational_vector_at_machine_computes y i)
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hLeft hRight)
    (batch_entry_machine_computes (binaryRationalPairWire (x i, y i)))

private noncomputable def binaryRationalVectorDotMachine : PolyMachine :=
  composePolyMachines (unaryIndexedBatchMachine binaryRationalVectorDotPairMachine) binaryRationalDotMachine

private theorem binary_rational_vector_dot_machine_computes {n : ℕ}
    (x y : Fin n → BinaryRationalWord) (hx : ∀ j, (x j).valid) (hy : ∀ j, (y j).valid) :
    ∃ d : BinaryRationalWord, d.valid ∧ d.value = (fun j => (x j).value) ⬝ᵥ (fun j => (y j).value) ∧
      binaryRationalVectorDotMachine.computes
        (slackContextWord (unaryNatWord n) (slackContextWord (binaryRationalVectorWire x) (binaryRationalVectorWire y)))
        d.wire := by
  let pairs := List.ofFn (fun j => (x j, y j))
  have hEntries := unary_indexed_batch_machine_computes binaryRationalVectorDotPairMachine n
    (slackContextWord (binaryRationalVectorWire x) (binaryRationalVectorWire y))
    (fun j => batchEntryWord (binaryRationalPairWire (x j, y j)))
    (binary_rational_vector_dot_pair_machine_computes x y)
  have hWire : (List.finRange n).flatMap (fun j => batchEntryWord (binaryRationalPairWire (x j, y j))) =
      wordBatch (pairs.map binaryRationalPairWire) := by
    simp only [pairs, List.ofFn_eq_map, wordBatch, List.map_map, List.flatMap_map, Function.comp_def]
  rw [hWire] at hEntries
  have hValid : ∀ p ∈ pairs, p.1.valid ∧ p.2.valid := by
    intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨hx j, hy j⟩
  obtain ⟨d, hValid, hValue, hDot⟩ := binary_rational_dot_machine_computes pairs hValid
  refine ⟨d, hValid, ?_, compose_poly_machines_computes _ _ _ _ _ hEntries hDot⟩
  simp only [hValue, pairs, List.map_ofFn, List.sum_ofFn, Function.comp_def, binaryRationalPairValue, dotProduct]

private noncomputable def ellipsoidCutDirectionMachine : PolyMachine :=
  let count := keepFrameContextMachine
  let normal := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let quadratic := composePolyMachines (pairOutputMachine count (pairOutputMachine normal ellipsoidMatrixVectorMachine))
    binaryRationalVectorDotMachine
  pairOutputMachine ellipsoidMatrixVectorMachine quadratic

/-- Return both the exact cut direction and its quadratic form. -/
private theorem ellipsoid_cut_direction_machine_computes {n outer step grid steps : ℕ}
    {s : RationalEllipsoidState n} (h : EllipsoidWireBounds s outer step grid) (hj : step ≤ steps)
    (g : Fin n → BinaryRationalWord) (hg : ∀ j, (g j).valid) :
    let width := ellipsoidSlotWidth grid outer steps
    let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
    let normal := fun j => (g j).value
    ∃ (v : Fin n → BinaryRationalWord) (d : BinaryRationalWord), (∀ j, (v j).valid) ∧ d.valid ∧
      (fun j => (v j).value) = s.shape *ᵥ normal ∧ d.value = normal ⬝ᵥ (s.shape *ᵥ normal) ∧
      ellipsoidCutDirectionMachine.computes (ellipsoidMatrixVectorInputWord n state (binaryRationalVectorWire g))
        (slackContextWord (binaryRationalVectorWire v) d.wire) := by
  let width := ellipsoidSlotWidth grid outer steps
  let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
  let normal := binaryRationalVectorWire g
  let operands := slackContextWord state normal
  obtain ⟨v, hv, hValue, hVector⟩ := ellipsoid_matrix_vector_machine_computes h hj g hg
  obtain ⟨d, hd, hDotValue, hDot⟩ := binary_rational_vector_dot_machine_computes g v hg hv
  rw [hValue] at hDotValue
  have hCount := keep_frame_context_machine_computes (unaryNatWord n) operands
  have hNormal := compose_poly_machines_computes _ _ _ _ _
    (take_frame_payload_computes (unaryNatWord n) operands) (take_frame_payload_computes state normal)
  have hInput := pair_output_machine_computes _ _ _ _ _ hCount
    (pair_output_machine_computes _ _ _ _ _ hNormal hVector)
  exact ⟨v, d, hv, hd, hValue, hDotValue, pair_output_machine_computes _ _ _ _ _ hVector
    (compose_poly_machines_computes _ _ _ _ _ hInput hDot)⟩

end BoundedWeights.ExactLP
