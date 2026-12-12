module

public import Solution.Optimization.ExactLP.Slack.BinaryRationalSum
public import Solution.Optimization.ExactLP.Slack.RationalLPRegionQuery
import all Solution.Optimization.ExactLP.Slack.BinaryRationalSum
import all Solution.Optimization.ExactLP.Slack.RationalLPRegionQuery
import Solution.Optimization.ExactLP.Imports

/-! # Encoded dot products and relaxed LP row tests -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open scoped Matrix

private def binaryRationalPairWire (pair : BinaryRationalWord × BinaryRationalWord) : Word :=
  slackContextWord pair.1.wire pair.2.wire

private def binaryRationalPairValue (pair : BinaryRationalWord × BinaryRationalWord) : ℚ :=
  pair.1.value * pair.2.value

private noncomputable def binaryRationalProductEntryMachine : PolyMachine :=
  composePolyMachines binaryRationalMultiplicationMachine batchEntryMachine

private theorem binary_rational_product_batch_trace (pairs : List (BinaryRationalWord × BinaryRationalWord))
    (hPairs : ∀ pair ∈ pairs, pair.1.valid ∧ pair.2.valid) :
    ∃ products : List BinaryRationalWord, (∀ q ∈ products, q.valid) ∧
      products.map BinaryRationalWord.value = pairs.map binaryRationalPairValue ∧
      List.Forall₂ binaryRationalProductEntryMachine.computes
        (pairs.map binaryRationalPairWire) (products.map fun q => batchEntryWord q.wire) := by
  induction pairs with
  | nil => exact ⟨[], by simp, rfl, .nil⟩
  | cons pair tail ih =>
    obtain ⟨hLeft, hRight⟩ := hPairs pair List.mem_cons_self
    obtain ⟨prod, hProd, _, hValue, _, _, hRun⟩ :=
      binary_rational_multiplication_machine_computes pair.1 pair.2 hLeft hRight
    obtain ⟨rest, hRest, hValues, hTrace⟩ := ih (fun q hq => hPairs q (List.mem_cons_of_mem _ hq))
    refine ⟨prod :: rest, ?_, ?_, .cons ?_ hTrace⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hProd
      · exact hRest q hq
    · simp only [List.map_cons, hValues, hValue, binaryRationalPairValue]
    · exact compose_poly_machines_computes _ _ _ _ _ hRun (batch_entry_machine_computes prod.wire)

private noncomputable def binaryRationalDotMachine : PolyMachine :=
  composePolyMachines (batchMachine binaryRationalProductEntryMachine) binaryRationalSumMachine

/-- Multiply pairs of rational coordinates and sum the resulting records,
preserving exact values even when the fractions are unreduced. -/
private theorem binary_rational_dot_machine_computes (pairs : List (BinaryRationalWord × BinaryRationalWord))
    (hPairs : ∀ pair ∈ pairs, pair.1.valid ∧ pair.2.valid) :
    ∃ total : BinaryRationalWord, total.valid ∧ total.value = (pairs.map binaryRationalPairValue).sum ∧
      binaryRationalDotMachine.computes (wordBatch (pairs.map binaryRationalPairWire)) total.wire := by
  obtain ⟨products, hProducts, hValues, hTrace⟩ := binary_rational_product_batch_trace pairs hPairs
  have hProductRun := batch_machine_computes _ _ _ hTrace
  have hBatch : (products.map fun q => batchEntryWord q.wire).flatten =
      wordBatch (products.map BinaryRationalWord.wire) := by
    simp only [wordBatch, List.flatten_eq_flatMap, List.flatMap_map, id_eq]
  rw [hBatch] at hProductRun
  obtain ⟨total, hTotal, hValue, hSum⟩ := binary_rational_sum_machine_computes products hProducts
  rw [hValues] at hValue
  exact ⟨total, hTotal, hValue, compose_poly_machines_computes _ _ _ _ _ hProductRun hSum⟩

private structure BinaryRationalRowQuery where
  tolerance : BinaryRationalWord
  rhs : BinaryRationalWord
  coordinates : List (BinaryRationalWord × BinaryRationalWord)

private def BinaryRationalRowQuery.wire (query : BinaryRationalRowQuery) : Word :=
  slackContextWord query.tolerance.wire
    (slackContextWord query.rhs.wire (wordBatch (query.coordinates.map binaryRationalPairWire)))

private def BinaryRationalRowQuery.valid (query : BinaryRationalRowQuery) : Prop :=
  query.tolerance.valid ∧ query.rhs.valid ∧
    ∀ pair ∈ query.coordinates, pair.1.valid ∧ pair.2.valid

private def BinaryRationalRowQuery.violated (query : BinaryRationalRowQuery) : Bool :=
  decide (query.tolerance.value + (query.coordinates.map binaryRationalPairValue).sum < query.rhs.value)

private noncomputable def binaryRationalRowTestMachine : PolyMachine :=
  let tolerance := keepFrameContextMachine
  let payload := takeFramePayloadMachine
  let rhs := composePolyMachines payload keepFrameContextMachine
  let coordinates := composePolyMachines payload takeFramePayloadMachine
  let dot := composePolyMachines coordinates binaryRationalDotMachine
  let lhs := composePolyMachines (pairOutputMachine tolerance dot) (binaryRationalAddSubMachine false)
  composePolyMachines (pairOutputMachine lhs rhs) binaryRationalLessMachine

private theorem binary_rational_row_test_machine_computes (query : BinaryRationalRowQuery) (hq : query.valid) :
    binaryRationalRowTestMachine.computes query.wire [query.violated] := by
  let terms := wordBatch (query.coordinates.map binaryRationalPairWire)
  let payload := slackContextWord query.rhs.wire terms
  obtain ⟨dot, hDotValid, hDotValue, hDotRun⟩ := binary_rational_dot_machine_computes query.coordinates hq.2.2
  obtain ⟨lhs, hLhsValid, _, hLhsVal, _, _, hAddRun⟩ :=
    binary_rational_add_sub_machine_computes false query.tolerance dot hq.1 hDotValid
  have hTolerance := keep_frame_context_machine_computes query.tolerance.wire payload
  have hPayload := take_frame_payload_computes query.tolerance.wire payload
  have hCoordinates := compose_poly_machines_computes _ _ _ _ _ hPayload
    (take_frame_payload_computes query.rhs.wire terms)
  have hDot := compose_poly_machines_computes _ _ _ _ _ hCoordinates hDotRun
  have hLhs := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hTolerance hDot) hAddRun
  have hRhs := compose_poly_machines_computes _ _ _ _ _ hPayload
    (keep_frame_context_machine_computes query.rhs.wire terms)
  have hLess := binary_rational_less_machine_computes lhs query.rhs hLhsValid hq.2.1
  have hTest : lhs.value = query.tolerance.value + (query.coordinates.map binaryRationalPairValue).sum := by
    simpa only [Bool.false_eq_true, ite_false, hDotValue] using hLhsVal
  rw [hTest] at hLess
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hLhs hRhs) hLess

private def listedBinaryLPRationalRowQuery (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (x : Fin lp.1.length → BinaryRationalWord) (i : Fin lp.2.length) : BinaryRationalRowQuery :=
  ⟨binaryRationalWordOfRat (feasibilityTolerance (listedLPWord lp).length),
    binaryRationalWordOfRat (listedLPRhs lp i),
    List.ofFn (fun j => (binaryRationalWordOfRat (listedLPCoefficients lp hr i j), x j))⟩

private theorem listed_binary_lp_rational_row_query_valid (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (x : Fin lp.1.length → BinaryRationalWord) (hx : ∀ j, (x j).valid) (i : Fin lp.2.length) :
    (listedBinaryLPRationalRowQuery lp hr x i).valid := by
  refine ⟨binary_rational_word_of_rat_valid _, binary_rational_word_of_rat_valid _, ?_⟩
  intro pair hPair
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hPair
  exact ⟨binary_rational_word_of_rat_valid _, hx j⟩

private theorem listed_binary_lp_rational_row_query_violated (lp : ListedRationalLP)
    (hr : ListedLPRectangular lp) (x : Fin lp.1.length → BinaryRationalWord) (i : Fin lp.2.length) :
    (listedBinaryLPRationalRowQuery lp hr x i).violated = decide
      (feasibilityTolerance (listedLPWord lp).length +
        listedLPCoefficients lp hr i ⬝ᵥ (fun j => (x j).value) < listedLPRhs lp i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [BinaryRationalRowQuery.violated, decide_eq_true_eq, listedBinaryLPRationalRowQuery, List.map_ofFn,
    List.sum_ofFn, Function.comp_apply, binaryRationalPairValue, binary_rational_word_of_rat_value, dotProduct]

private theorem listed_lp_rational_row_test_machine_computes (lp : ListedRationalLP)
    (hr : ListedLPRectangular lp) (x : Fin lp.1.length → BinaryRationalWord) (hx : ∀ j, (x j).valid)
    (i : Fin lp.2.length) :
    binaryRationalRowTestMachine.computes (listedBinaryLPRationalRowQuery lp hr x i).wire
      [decide (feasibilityTolerance (listedLPWord lp).length +
        listedLPCoefficients lp hr i ⬝ᵥ (fun j => (x j).value) < listedLPRhs lp i)] := by
  have h := binary_rational_row_test_machine_computes (listedBinaryLPRationalRowQuery lp hr x i)
    (listed_binary_lp_rational_row_query_valid lp hr x hx i)
  simpa only [listed_binary_lp_rational_row_query_violated] using h

end BoundedWeights.ExactLP
