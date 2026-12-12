module

public import Solution.Optimization.ExactLP.Machines.BinaryAddition
public import Solution.Optimization.ExactLP.Slack.OverlapReport
public import Solution.Optimization.ExactLP.Slack.ResidualQueries
import all Solution.Optimization.ExactLP.Machines.BinaryAddition
import all Solution.Optimization.ExactLP.Slack.OverlapReport
import all Solution.Optimization.ExactLP.Slack.ResidualQueries
import Solution.Optimization.ExactLP.Imports

/-! # Binary addition on separately encoded operands -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private noncomputable def pairFixedWidthBinaryWordsMachine : PolyMachine :=
  let tag := mapWordMachine (fun b => [true, b]) [false]
  let rows := concatenateOutputsMachine (composePolyMachines keepFrameContextMachine tag)
    (composePolyMachines takeFramePayloadMachine tag)
  let withWidth := pairOutputMachine keepFrameContextMachine rows
  composePolyMachines (composePolyMachines withWidth transposeTaggedRowsMachine) flattenTaggedMatrixMachine

private theorem pair_fixed_width_binary_words_machine_computes (a b : Word) (hWidth : a.length = b.length) :
    pairFixedWidthBinaryWordsMachine.computes (slackContextWord a b) (binaryPairWord (a.zip b)) := by
  let rows := [a, b]
  let columns := (List.range a.length).map (fun i => rows.map (fun row => row[i]?.getD false))
  have hLeft := keep_frame_context_machine_computes a b
  have hRight := take_frame_payload_computes a b
  have hLeftTag := compose_poly_machines_computes _ _ _ _ _ hLeft
    (map_word_machine_computes (fun bit => [true, bit]) [false] a)
  have hRightTag := compose_poly_machines_computes _ _ _ _ _ hRight
    (map_word_machine_computes (fun bit => [true, bit]) [false] b)
  have hRows := concatenate_outputs_machine_computes hLeftTag hRightTag
  have hTagged : maskMatrixWord rows = maskRowWord a ++ maskRowWord b := by simp [rows, maskMatrixWord]
  have hPrepare := pair_output_machine_computes _ _ _ _ _ hLeft hRows
  have hTranspose :=
    transpose_tagged_rows_machine_computes a rows (by
      intro row hMem
      simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · rfl
      · exact hWidth.symm)
  rw [hTagged] at hTranspose
  have hTransposeRun := compose_poly_machines_computes _ _ _ _ _ hPrepare hTranspose
  have hFlatten := flatten_tagged_matrix_machine_computes columns
  have hColumns : columns = (a.zip b).map fun p => [p.1, p.2] := by
    apply List.ext_getElem
    · simp [columns, hWidth]
    · intro i hi hj
      have hA : i < a.length := by simpa only [columns, List.length_map, List.length_range] using hi
      have hB : i < b.length := hWidth ▸ hA
      simp only [columns, rows, List.getElem_map, List.getElem_range, List.map_cons, List.map_nil,
        List.getElem?_eq_getElem hA, List.getElem?_eq_getElem hB, Option.getD_some, List.getElem_zip]
  have hResult := compose_poly_machines_computes _ _ _ _ _ hTransposeRun hFlatten
  rw [hColumns, List.flatten_eq_flatMap, List.flatMap_map] at hResult
  exact hResult

private noncomputable def padBinaryLeftWordMachine : PolyMachine :=
  let zeros := composePolyMachines takeFramePayloadMachine (mapWordMachine (fun _ => [false]) [])
  concatenateOutputsMachine keepFrameContextMachine zeros

private theorem pad_binary_left_word_machine_computes (a b : Word) :
    padBinaryLeftWordMachine.computes (slackContextWord a b) (a ++ List.replicate b.length false) := by
  have hZeros := map_word_machine_computes (fun _ => [false]) [] b
  have hReplicate (w : Word) : w.flatMap (fun _ => [false]) = List.replicate w.length false := by
    induction w with
    | nil => rfl
    | cons bit tail ih => simp only [List.flatMap_cons, ih, List.singleton_append, List.length_cons, List.replicate_succ]
  rw [List.append_nil, hReplicate] at hZeros
  exact concatenate_outputs_machine_computes (keep_frame_context_machine_computes a b)
    (compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes a b) hZeros)

private noncomputable def padBinaryOperandsMachine : PolyMachine :=
  pairOutputMachine padBinaryLeftWordMachine (composePolyMachines swapFrameMachine padBinaryLeftWordMachine)

private theorem pad_binary_operands_machine_computes (a b : Word) :
    padBinaryOperandsMachine.computes (slackContextWord a b)
      (slackContextWord (a ++ List.replicate b.length false) (b ++ List.replicate a.length false)) :=
  pair_output_machine_computes _ _ _ _ _
    (pad_binary_left_word_machine_computes a b)
    (compose_poly_machines_computes _ _ _ _ _ (swap_frame_machine_computes a b)
      (pad_binary_left_word_machine_computes b a))

private theorem padded_binary_operand_widths (a b : Word) :
    (a ++ List.replicate b.length false).length = (b ++ List.replicate a.length false).length := by
  simp only [List.length_append, List.length_replicate, Nat.add_comm]

private noncomputable def binaryWordAdditionMachine : PolyMachine :=
  let pair := composePolyMachines padBinaryOperandsMachine pairFixedWidthBinaryWordsMachine
  composePolyMachines pair binaryPairedAdditionMachine

/-- Exact addition of arbitrary little-endian binary words. The associated
word machine uses polynomial time in the two encoded operand lengths. -/
private theorem binary_word_addition_machine_computes (a b : Word) :
    ∃ sum : Word, sum.length = a.length + b.length + 1 ∧
      binaryWordValue sum = binaryWordValue a + binaryWordValue b ∧
      binaryWordAdditionMachine.computes (slackContextWord a b) sum := by
  let a' := a ++ List.replicate b.length false
  let b' := b ++ List.replicate a.length false
  have hA : a'.length = a.length + b.length := by simp only [a', List.length_append, List.length_replicate]
  have hEq : a'.length = b'.length := padded_binary_operand_widths a b
  let pairs := a'.zip b'
  have hPairs := compose_poly_machines_computes _ _ _ _ _ (pad_binary_operands_machine_computes a b)
    (pair_fixed_width_binary_words_machine_computes a' b' hEq)
  refine ⟨binaryPairedSum pairs, ?_, ?_, ?_⟩
  · simp only [binary_paired_sum_length, pairs, List.length_zip, ← hEq, min_self, hA]
  · rw [binary_paired_sum_value]
    simp only [pairs, List.map_fst_zip hEq.le, List.map_snd_zip hEq.ge, a', b', binary_word_value_padding]
  · exact compose_poly_machines_computes _ _ _ _ _ hPairs (binary_paired_addition_machine_computes pairs)

end BoundedWeights.ExactLP
