module

public import Solution.Optimization.ExactLP.Slack.BinaryWordAddition
import all Solution.Optimization.ExactLP.Slack.BinaryWordAddition
import Solution.Optimization.ExactLP.Imports

/-! # Fitting a binary word into a declared width -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private theorem binary_word_value_append (low high : Word) :
    binaryWordValue (low ++ high) = binaryWordValue low + 2 ^ low.length * binaryWordValue high := by
  induction low with
  | nil => simp [binaryWordValue]
  | cons bit low ih =>
    simp only [List.cons_append, binary_word_value_cons, ih, List.length_cons, pow_succ']
    ring

private theorem binary_word_eq_of_length_eq_of_value_eq (a b : Word)
    (hLength : a.length = b.length) (hValue : binaryWordValue a = binaryWordValue b) : a = b := by
  induction a generalizing b with
  | nil => exact (List.length_eq_zero_iff.mp hLength.symm).symm
  | cons head tail ih =>
    cases b with
    | nil => simp at hLength
    | cons other rest =>
      simp only [binary_word_value_cons] at hValue
      have he : head = other := by
        cases head <;> cases other <;>
          simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at hValue <;> first | rfl | (exfalso; omega)
      subst other
      have ht : tail = rest := ih rest (Nat.succ.inj hLength) (by omega)
      rw [ht]

private def resizedBinaryWord (width : ℕ) (digits : Word) : Word :=
  (digits ++ List.replicate width false).take width

private theorem resized_binary_word_length (width : ℕ) (digits : Word) :
    (resizedBinaryWord width digits).length = width := by
  unfold resizedBinaryWord
  apply List.length_take_of_le
  simp only [List.length_append, List.length_replicate]
  omega

private theorem resized_binary_word_value (width : ℕ) (digits : Word)
    (hFit : binaryWordValue digits < 2 ^ width) :
    binaryWordValue (resizedBinaryWord width digits) = binaryWordValue digits := by
  let padded := digits ++ List.replicate width false
  let low := resizedBinaryWord width digits
  let high := padded.drop width
  have hDecomp : low ++ high = padded := List.take_append_drop width padded
  have hLength : low.length = width := resized_binary_word_length width digits
  have hValue := binary_word_value_append low high
  rw [hDecomp, hLength, binary_word_value_padding] at hValue
  have hHigh : binaryWordValue high = 0 := by
    by_contra! h
    have hp : 2 ^ width ≤ (2 : ℕ) ^ width * binaryWordValue high :=
      Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)
    omega
  rw [hHigh, Nat.mul_zero, Nat.add_zero] at hValue
  exact hValue.symm

private noncomputable def resizeBinaryWordMachine : PolyMachine :=
  let header := composePolyMachines keepFrameContextMachine (mapWordMachine (fun b => [b]) [false])
  let padded := composePolyMachines swapFrameMachine padBinaryLeftWordMachine
  composePolyMachines (concatenateOutputsMachine header padded) keepFrameContextMachine

private theorem resize_binary_word_machine_computes (width : ℕ) (digits : Word) :
    resizeBinaryWordMachine.computes (slackContextWord (unaryNatWord width) digits) (resizedBinaryWord width digits) := by
  let ticks := unaryNatWord width
  let padded := digits ++ List.replicate width false
  let low := resizedBinaryWord width digits
  let high := padded.drop width
  have ht : ticks.length = width := by simp only [ticks, unaryNatWord, List.length_replicate]
  have hHeaderMap := map_word_machine_computes (fun b => [b]) [false] ticks
  rw [List.flatMap_singleton'] at hHeaderMap
  have hHeader := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes ticks digits) hHeaderMap
  have hPad := compose_poly_machines_computes _ _ _ _ _ (swap_frame_machine_computes ticks digits)
    (pad_binary_left_word_machine_computes digits ticks)
  rw [ht] at hPad
  have hRaw := concatenate_outputs_machine_computes hHeader hPad
  have hWords : ticks ++ [false] ++ padded = slackContextWord low high := by
    have hLen : low.length = width := resized_binary_word_length width digits
    have hDecomp : low ++ high = padded := List.take_append_drop width padded
    simp only [slackContextWord, hLen, hDecomp, ticks, unaryNatWord, List.append_assoc, List.singleton_append]
  rw [hWords] at hRaw
  exact compose_poly_machines_computes _ _ _ _ _ hRaw (keep_frame_context_machine_computes low high)

private theorem resized_binary_word_eq_append_padding (width : ℕ) (body : Word)
    (hFit : body.length ≤ width) :
    resizedBinaryWord width body = body ++ List.replicate (width - body.length) false := by
  rw [resizedBinaryWord, List.take_append, List.take_of_length_le hFit, List.take_replicate,
    Nat.min_eq_left (Nat.sub_le _ _)]

private def paddedFramedWord (width : ℕ) (body : Word) : Word :=
  resizedBinaryWord width (slackContextWord body [])

private theorem keep_padded_framed_word_computes (width : ℕ) (body : Word)
    (hFit : (slackContextWord body []).length ≤ width) :
    keepFrameContextMachine.computes (paddedFramedWord width body) body := by
  rw [paddedFramedWord, resized_binary_word_eq_append_padding width _ hFit]
  have hFrame (tail : Word) : slackContextWord body [] ++ tail = slackContextWord body tail := by
    simp only [slackContextWord, List.append_assoc, List.cons_append, List.append_nil]
  rw [hFrame]
  exact keep_frame_context_machine_computes _ _

private theorem word_length_le_of_mem_batch (w : Word) (entries : List Word) (hw : w ∈ entries) :
    w.length ≤ (wordBatch entries).length := by
  induction entries with
  | nil => simp at hw
  | cons first tail ih =>
    change w.length ≤ (batchEntryWord first ++ wordBatch tail).length
    rw [List.length_append, batch_entry_word_length]
    rcases List.mem_cons.mp hw with rfl | ht
    · omega
    · have h := ih ht
      omega

end BoundedWeights.ExactLP
