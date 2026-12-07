module

public import Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import Solution.Optimization.ExactLP.Imports

/-! # Width-bounded binary search with an encoded comparison -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def binarySearchBoundary (test : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, low => low
  | width + 1, low =>
    let middle := low + 2 ^ width
    binarySearchBoundary test width (if test middle then middle else low)

private theorem binary_search_boundary_spec (test : ℕ → Bool) (width low : ℕ)
    (hLow : test low = true) (hHigh : test (low + 2 ^ width) = false) :
    let result := binarySearchBoundary test width low
    low ≤ result ∧ result < low + 2 ^ width ∧ test result = true ∧ test (result + 1) = false := by
  dsimp only
  induction width generalizing low with
  | zero =>
    simp [binarySearchBoundary, hLow]
    simpa using hHigh
  | succ width ih =>
    let middle := low + 2 ^ width
    have hTop : middle + 2 ^ width = low + 2 ^ (width + 1) := by
      simp only [middle, pow_succ, mul_two, Nat.add_assoc]
    let result := binarySearchBoundary test width (if test middle then middle else low)
    change low ≤ result ∧ result < low + 2 ^ (width + 1) ∧ test result = true ∧ test (result + 1) = false
    cases hMiddle : test middle with
    | true =>
      have hMiddleTop : test (middle + 2 ^ width) = false := by rwa [hTop]
      obtain ⟨hFloor, hCeil, hOk, hNext⟩ := ih middle hMiddle hMiddleTop
      simp only [result, hMiddle, ite_true, ← hTop]
      exact ⟨(Nat.le_add_right low _).trans hFloor, hCeil, hOk, hNext⟩
    | false =>
      obtain ⟨hFloor, hCeil, hOk, hNext⟩ := ih low hLow hMiddle
      simp only [result, hMiddle, Bool.false_eq_true, ite_false, ← hTop]
      exact ⟨hFloor, hCeil.trans_le (Nat.le_add_right middle _), hOk, hNext⟩

private theorem binary_word_value_zero_prefix (k : ℕ) (bits : Word) :
    binaryWordValue (List.replicate k false ++ bits) = 2 ^ k * binaryWordValue bits := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, binary_word_value_cons, Bool.toNat_false,
      Nat.add_zero, ih, pow_succ', Nat.mul_assoc]

private noncomputable def binaryBoundarySearchStep (check : PolyMachine) : PolyMachine :=
  let zeros := composePolyMachines keepFrameContextMachine (composePolyMachines keepFrameContextMachine dropHeadMachine)
  let checked := composePolyMachines keepFrameContextMachine takeFramePayloadMachine
  let trial := concatenateOutputsMachine zeros (composePolyMachines checked (addWordPrefixMachine [true]))
  let accepted := composePolyMachines (pairOutputMachine trial takeFramePayloadMachine) check
  pairOutputMachine zeros (concatenateOutputsMachine accepted checked)

private theorem binary_boundary_search_step_computes (check : PolyMachine) (test : ℕ → Bool) (remaining : ℕ)
    (checked parameters : Word)
    (hCheck : ∀ trial : Word, check.computes (slackContextWord trial parameters) [test (binaryWordValue trial)]) :
    let zeros := List.replicate remaining false
    (binaryBoundarySearchStep check).computes
      (slackContextWord (slackContextWord (false :: zeros) checked) parameters)
      (slackContextWord zeros (test (binaryWordValue (zeros ++ true :: checked)) :: checked)) := by
  let zeros := List.replicate remaining false
  let state := slackContextWord (false :: zeros) checked
  let trial := zeros ++ true :: checked
  have hState := keep_frame_context_machine_computes state parameters
  have hParameters := take_frame_payload_computes state parameters
  have hZeros := compose_poly_machines_computes _ _ _ _ _ hState
    (compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes (false :: zeros) checked)
      (drop_head_machine_computes (false :: zeros)))
  have hPrefix := compose_poly_machines_computes _ _ _ _ _ hState
    (take_frame_payload_computes (false :: zeros) checked)
  have hTrial := concatenate_outputs_machine_computes hZeros
    (compose_poly_machines_computes _ _ _ _ _ hPrefix (add_word_prefix_machine_computes [true] checked))
  have hAccepted := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hTrial hParameters) (hCheck trial)
  exact pair_output_machine_computes _ _ _ _ _ hZeros (concatenate_outputs_machine_computes hAccepted hPrefix)

private theorem binary_boundary_search_fold_trace (check : PolyMachine) (test : ℕ → Bool) (width : ℕ)
    (checked parameters : Word)
    (hCheck : ∀ trial : Word, check.computes (slackContextWord trial parameters) [test (binaryWordValue trial)]) :
    ∃ digits : Word, digits.length = width + checked.length ∧
      binaryWordValue digits = binarySearchBoundary test width (2 ^ width * binaryWordValue checked) ∧
      NonincreasingWordFold (binaryBoundarySearchStep check)
        (slackContextWord (List.replicate width false) checked)
        (List.replicate width parameters) (slackContextWord [] digits) := by
  induction width generalizing checked with
  | zero => exact ⟨checked, by simp, by simp [binarySearchBoundary], .nil _⟩
  | succ width ih =>
    let zeros := List.replicate width false
    let trial := zeros ++ true :: checked
    let bit := test (binaryWordValue trial)
    let next := bit :: checked
    obtain ⟨digits, hLength, hValue, hRest⟩ := ih next
    have hMiddle : binaryWordValue trial = 2 ^ (width + 1) * binaryWordValue checked + 2 ^ width := by
      dsimp only [trial, zeros]
      rw [binary_word_value_zero_prefix, binary_word_value_cons, pow_succ, Bool.toNat_true]
      ring
    have hNext : (2 : ℕ) ^ width * binaryWordValue next =
        if bit then binaryWordValue trial else 2 ^ (width + 1) * binaryWordValue checked := by
      dsimp only [next]
      rw [binary_word_value_cons, hMiddle, pow_succ]
      cases bit <;> simp only [Bool.false_eq_true, ite_false, ite_true, Bool.toNat_false, Bool.toNat_true] <;> ring
    refine ⟨digits, ?_, ?_, ?_⟩
    · simp only [next, List.length_cons] at hLength
      omega
    · rw [hValue, hNext]
      dsimp only [bit]
      simp only [hMiddle, binarySearchBoundary]
    · rw [List.replicate_succ, List.replicate_succ]
      apply WordFoldTrace.cons (binary_boundary_search_step_computes check test width checked parameters hCheck)
      · simp only [slack_context_word_length, List.length_cons, List.length_replicate]
        omega
      · exact hRest

private noncomputable def binaryBoundarySearchInputMachine : PolyMachine :=
  let zeros := composePolyMachines keepFrameContextMachine (mapWordMachine (fun _ => [false]) [])
  let state := pairOutputMachine zeros (mapWordMachine (fun _ => []) [])
  let entries := composePolyMachines (pairOutputMachine takeFramePayloadMachine zeros) sharedBatchMachine
  pairOutputMachine state entries

private theorem binary_boundary_search_input_machine_computes (width : ℕ) (parameters : Word) :
    binaryBoundarySearchInputMachine.computes (slackContextWord (unaryNatWord width) parameters)
      (slackContextWord (slackContextWord (List.replicate width false) []) (wordBatch (List.replicate width parameters))) := by
  let input := slackContextWord (unaryNatWord width) parameters
  have hZeros := map_word_machine_computes (fun _ => [false]) [] (unaryNatWord width)
  simp only [List.append_nil, unaryNatWord, List.flatMap_replicate, List.flatten_replicate_singleton] at hZeros
  have hTicks := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (unaryNatWord width) parameters) hZeros
  have hState := pair_output_machine_computes _ _ _ _ _ hTicks (constant_word_machine_computes input [])
  have hShared := shared_batch_machine_computes parameters (List.replicate width [])
  simp only [word_batch_empty_entries, sharedBatchWord, List.map_replicate, List.nil_append] at hShared
  have hEntries := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (take_frame_payload_computes (unaryNatWord width) parameters) hTicks) hShared
  exact pair_output_machine_computes _ _ _ _ _ hState hEntries

private noncomputable def binaryBoundarySearchMachine (check : PolyMachine) : PolyMachine :=
  composePolyMachines (composePolyMachines binaryBoundarySearchInputMachine (wordFoldMachine (binaryBoundarySearchStep check)))
    takeFramePayloadMachine

/-- Search the nonnegative integers below a prescribed power of two while
keeping the encoded state bounded by the allotted number of bits. -/
private theorem binary_boundary_search_machine_computes (check : PolyMachine) (test : ℕ → Bool) (width : ℕ)
    (parameters : Word)
    (hCheck : ∀ trial : Word, check.computes (slackContextWord trial parameters) [test (binaryWordValue trial)]) :
    ∃ digits : Word, digits.length = width ∧ binaryWordValue digits = binarySearchBoundary test width 0 ∧
      (binaryBoundarySearchMachine check).computes (slackContextWord (unaryNatWord width) parameters) digits := by
  obtain ⟨digits, hLength, hValue, hTrace⟩ := binary_boundary_search_fold_trace check test width [] parameters hCheck
  have hFold := word_fold_machine_computes_nonincreasing _ _ _ _ hTrace
  have hBase : (2 : ℕ) ^ width * binaryWordValue [] = 0 := by rfl
  rw [hBase] at hValue
  exact ⟨digits, by simpa only [List.length_nil, Nat.add_zero] using hLength, hValue,
    compose_poly_machines_computes _ _ _ _ _
      (compose_poly_machines_computes _ _ _ _ _ (binary_boundary_search_input_machine_computes width parameters) hFold)
      (take_frame_payload_computes [] digits)⟩

end BoundedWeights.ExactLP
