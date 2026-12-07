module

public import Solution.Optimization.ExactLP.Machines.BinarySubtraction
public import Solution.Optimization.ExactLP.Slack.BinaryWordAddition
import all Solution.Optimization.ExactLP.Machines.BinarySubtraction
import all Solution.Optimization.ExactLP.Slack.BinaryWordAddition
import Solution.Optimization.ExactLP.Imports

/-! # Subtraction on separately encoded unsigned operands -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private noncomputable def complementBinaryWordMachine : PolyMachine :=
  mapWordMachine (fun bit => [!bit]) []

private theorem complement_binary_word_machine_computes (w : Word) :
    complementBinaryWordMachine.computes w (w.map Bool.not) := by
  have h := map_word_machine_computes (fun bit => [!bit]) [] w
  have hMap (bits : Word) : bits.flatMap (fun bit => [!bit]) = bits.map Bool.not := by
    induction bits with
    | nil => rfl
    | cons bit tail ih => simp only [List.flatMap_cons, List.singleton_append, ih, List.map_cons]
  simpa only [complementBinaryWordMachine, hMap, List.append_nil] using h

private noncomputable def binaryWordSubtractionMachine : PolyMachine :=
  let complement := pairOutputMachine keepFrameContextMachine
    (composePolyMachines takeFramePayloadMachine complementBinaryWordMachine)
  let operands := composePolyMachines padBinaryOperandsMachine complement
  composePolyMachines (composePolyMachines operands pairFixedWidthBinaryWordsMachine) binaryCarryAdditionMachine

/-- The machine always returns a word of the padded operand width. Its value
is the unsigned difference whenever the minuend is at least the subtrahend. -/
private theorem binary_word_subtraction_machine_computes (a b : Word) :
    ∃ diff : Word, diff.length = a.length + b.length ∧
      (binaryWordValue b ≤ binaryWordValue a →
        binaryWordValue diff = binaryWordValue a - binaryWordValue b) ∧
      binaryWordSubtractionMachine.computes (slackContextWord a b) diff := by
  let a' := a ++ List.replicate b.length false
  let b' := b ++ List.replicate a.length false
  let bNot := b'.map Bool.not
  let pairs := a'.zip bNot
  have hA : a'.length = a.length + b.length := by simp only [a', List.length_append, List.length_replicate]
  have hEq : a'.length = bNot.length := by
    change a'.length = (b'.map Bool.not).length
    rw [List.length_map]
    exact padded_binary_operand_widths a b
  have hLeft := keep_frame_context_machine_computes a' b'
  have hRight := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes a' b')
    (complement_binary_word_machine_computes b')
  have hComplement := compose_poly_machines_computes _ _ _ _ _
    (pad_binary_operands_machine_computes a b) (pair_output_machine_computes _ _ _ _ _ hLeft hRight)
  have hPair := compose_poly_machines_computes _ _ _ _ _ hComplement
    (pair_fixed_width_binary_words_machine_computes a' bNot hEq)
  refine ⟨binaryCarrySum pairs, ?_, ?_, ?_⟩
  · simp only [binary_carry_sum_length, pairs, List.length_zip, ← hEq, min_self, hA]
  · intro h
    have hFst : pairs.map Prod.fst = a' := List.map_fst_zip hEq.le
    have hSnd : pairs.map Prod.snd = bNot := List.map_snd_zip hEq.ge
    have hValA : binaryWordValue a' = binaryWordValue a := binary_word_value_padding _ _
    have hValB : binaryWordValue b' = binaryWordValue b := binary_word_value_padding _ _
    have hLe : binaryWordValue b' ≤ binaryWordValue (pairs.map Prod.fst) := by
      rw [hFst, hValA, hValB]
      exact h
    rw [binary_carry_sum_subtraction_value pairs b' hSnd hLe, hFst, hValA, hValB]
  · exact compose_poly_machines_computes _ _ _ _ _ hPair (binary_carry_addition_machine_computes pairs)

end BoundedWeights.ExactLP
