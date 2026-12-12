module

public import Solution.Optimization.ExactLP.Slack.BinaryWordSubtraction
public import Solution.Optimization.ExactLP.Slack.ResidualQueries
import all Solution.Optimization.ExactLP.Slack.BinaryWordSubtraction
import all Solution.Optimization.ExactLP.Slack.ResidualQueries
import Solution.Optimization.ExactLP.Imports

/-! # Exact arithmetic on signed binary words -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private noncomputable def binarySecondBitMachine : PolyMachine :=
  composePolyMachines dropHeadMachine headBitMachine

private theorem binary_second_bit_machine_computes (a b : Bool) :
    binarySecondBitMachine.computes [a, b] [b] :=
  compose_poly_machines_computes _ _ _ _ _ (drop_head_machine_computes [a, b])
    (head_bit_machine_computes b [])

private noncomputable def binarySignsXorMachine : PolyMachine :=
  let negated := composePolyMachines binarySecondBitMachine complementBinaryWordMachine
  let options := pairOutputMachine negated binarySecondBitMachine
  composePolyMachines (pairOutputMachine headBitMachine options) selectFramedWordMachine

private theorem binary_signs_xor_machine_computes (a b : Bool) :
    binarySignsXorMachine.computes [a, b] [a ^^ b] := by
  have hB := binary_second_bit_machine_computes a b
  have hNot := compose_poly_machines_computes _ _ _ _ _ hB (complement_binary_word_machine_computes [b])
  have hOpts := pair_output_machine_computes _ _ _ _ _ hNot hB
  have h := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (head_bit_machine_computes a [b]) hOpts)
    (select_framed_word_machine_computes a [!b] [b])
  cases a <;> cases b <;> exact h

private noncomputable def signedBinaryOperandsMachine : PolyMachine :=
  let left := keepFrameContextMachine
  let right := takeFramePayloadMachine
  let signs := concatenateOutputsMachine (composePolyMachines left headBitMachine)
    (composePolyMachines right headBitMachine)
  let digits := pairOutputMachine (composePolyMachines left dropHeadMachine) (composePolyMachines right dropHeadMachine)
  pairOutputMachine signs digits

private theorem signed_binary_operands_machine_computes (sa sb : Bool) (a b : Word) :
    signedBinaryOperandsMachine.computes (slackContextWord (sa :: a) (sb :: b))
      (slackContextWord [sa, sb] (slackContextWord a b)) := by
  have hA := keep_frame_context_machine_computes (sa :: a) (sb :: b)
  have hB := take_frame_payload_computes (sa :: a) (sb :: b)
  have hSigns := concatenate_outputs_machine_computes
    (compose_poly_machines_computes _ _ _ _ _ hA (head_bit_machine_computes sa a))
    (compose_poly_machines_computes _ _ _ _ _ hB (head_bit_machine_computes sb b))
  have hDigits := pair_output_machine_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hA (drop_head_machine_computes (sa :: a)))
    (compose_poly_machines_computes _ _ _ _ _ hB (drop_head_machine_computes (sb :: b)))
  exact pair_output_machine_computes _ _ _ _ _ hSigns hDigits

private noncomputable def orderBinaryOperandsMachine : PolyMachine :=
  let identity := mapWordMachine (fun bit => [bit]) []
  let options := pairOutputMachine swapFrameMachine identity
  composePolyMachines (pairOutputMachine binaryLessMachine options) selectFramedWordMachine

private theorem order_binary_operands_machine_computes (a b : Word) :
    let flip := decide (binaryWordValue a < binaryWordValue b)
    orderBinaryOperandsMachine.computes (slackContextWord a b)
      (slackContextWord (if flip then b else a) (if flip then a else b)) := by
  let flip := decide (binaryWordValue a < binaryWordValue b)
  have hIdentity := map_word_machine_computes (fun bit => [bit]) [] (slackContextWord a b)
  rw [List.flatMap_singleton', List.append_nil] at hIdentity
  have hOpts := pair_output_machine_computes _ _ _ _ _ (swap_frame_machine_computes a b) hIdentity
  have h := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (binary_less_machine_computes a b) hOpts)
    (select_framed_word_machine_computes flip (slackContextWord b a) (slackContextWord a b))
  rw [show (if flip then slackContextWord b a else slackContextWord a b) =
    slackContextWord (if flip then b else a) (if flip then a else b) by cases flip <;> rfl] at h
  exact h

private def normalizedSignedBinaryWord (sign : Bool) (digits : Word) : Word :=
  (if 0 < binaryWordValue digits then sign else false) :: digits

private theorem normalized_signed_binary_word_value (sign : Bool) (digits : Word) :
    signedBinaryWordValue (normalizedSignedBinaryWord sign digits) =
      signedBinaryWordValue (sign :: digits) := by
  by_cases h : 0 < binaryWordValue digits
  · simp [normalizedSignedBinaryWord, h]
  · have hz : binaryWordValue digits = 0 := Nat.eq_zero_of_not_pos h
    cases sign <;> simp [normalizedSignedBinaryWord, signedBinaryWordValue, hz]

private theorem normalized_signed_binary_word_sign (sign : Bool) (digits : Word) :
    (normalizedSignedBinaryWord sign digits).head? =
      some (decide (signedBinaryWordValue (normalizedSignedBinaryWord sign digits) < 0)) := by
  rw [normalized_signed_binary_word_value]
  by_cases h : 0 < binaryWordValue digits
  · have h' : 0 < (binaryWordValue digits : ℤ) := by exact_mod_cast h
    cases sign <;> simp [normalizedSignedBinaryWord, signedBinaryWordValue, h, not_lt_of_ge h'.le]
  · have hz : binaryWordValue digits = 0 := Nat.eq_zero_of_not_pos h
    cases sign <;> simp [normalizedSignedBinaryWord, signedBinaryWordValue, hz]

private noncomputable def normalizeSignedBinaryWordMachine : PolyMachine :=
  let withZero := composePolyMachines dropHeadMachine (addWordPrefixMachine [false])
  let positive := composePolyMachines withZero binaryLessMachine
  let options := pairOutputMachine headBitMachine (mapWordMachine (fun _ => []) [false])
  let sign := composePolyMachines (pairOutputMachine positive options) selectFramedWordMachine
  concatenateOutputsMachine sign dropHeadMachine

private theorem normalize_signed_binary_word_machine_computes (sign : Bool) (digits : Word) :
    normalizeSignedBinaryWordMachine.computes (sign :: digits) (normalizedSignedBinaryWord sign digits) := by
  have hDigits := drop_head_machine_computes (sign :: digits)
  have hZero := compose_poly_machines_computes _ _ _ _ _ hDigits (add_word_prefix_machine_computes [false] digits)
  have hTest := binary_less_machine_computes [] digits
  change binaryLessMachine.computes ([false] ++ digits) [decide (0 < binaryWordValue digits)] at hTest
  have hPositive := compose_poly_machines_computes _ _ _ _ _ hZero hTest
  have hOptions := pair_output_machine_computes _ _ _ _ _ (head_bit_machine_computes sign digits)
    (constant_word_machine_computes (sign :: digits) [false])
  have hSign := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hPositive hOptions)
    (select_framed_word_machine_computes (decide (0 < binaryWordValue digits)) [sign] [false])
  have h := concatenate_outputs_machine_computes hSign hDigits
  by_cases hp : 0 < binaryWordValue digits
  · simpa only [normalizeSignedBinaryWordMachine, normalizedSignedBinaryWord, hp, decide_true, ite_true,
      List.singleton_append, List.tail_cons] using h
  · simpa only [normalizeSignedBinaryWordMachine, normalizedSignedBinaryWord, hp, decide_false, Bool.false_eq_true,
      ite_false, List.singleton_append, List.tail_cons] using h

private noncomputable def signedBinaryAdditionBodyMachine : PolyMachine :=
  let signs := keepFrameContextMachine
  let magnitudes := takeFramePayloadMachine
  let flip := composePolyMachines magnitudes binaryLessMachine
  let first := composePolyMachines signs headBitMachine
  let second := composePolyMachines signs binarySecondBitMachine
  let sign := composePolyMachines (pairOutputMachine flip (pairOutputMachine second first)) selectFramedWordMachine
  let unequal := composePolyMachines signs binarySignsXorMachine
  let ordered := composePolyMachines magnitudes orderBinaryOperandsMachine
  let diff := composePolyMachines ordered binaryWordSubtractionMachine
  let sum := composePolyMachines magnitudes binaryWordAdditionMachine
  let digits := composePolyMachines (pairOutputMachine unequal (pairOutputMachine diff sum)) selectFramedWordMachine
  composePolyMachines (concatenateOutputsMachine sign digits) normalizeSignedBinaryWordMachine

private theorem signed_binary_addition_body_machine_computes (sa sb : Bool) (a b : Word) :
    ∃ out : Word, signedBinaryWordValue out = signedBinaryWordValue (sa :: a) + signedBinaryWordValue (sb :: b) ∧
      out.length ≤ a.length + b.length + 2 ∧
      out.head? = some (decide (signedBinaryWordValue out < 0)) ∧
      signedBinaryAdditionBodyMachine.computes (slackContextWord [sa, sb] (slackContextWord a b)) out := by
  let flip := decide (binaryWordValue a < binaryWordValue b)
  let big := if flip then b else a
  let small := if flip then a else b
  let sign := if flip then sb else sa
  have hSigns := keep_frame_context_machine_computes [sa, sb] (slackContextWord a b)
  have hMagnitudes := take_frame_payload_computes [sa, sb] (slackContextWord a b)
  have hFlip := compose_poly_machines_computes _ _ _ _ _ hMagnitudes (binary_less_machine_computes a b)
  have hFirst := compose_poly_machines_computes _ _ _ _ _ hSigns (head_bit_machine_computes sa [sb])
  have hSecond := compose_poly_machines_computes _ _ _ _ _ hSigns (binary_second_bit_machine_computes sa sb)
  have hSignChoice := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hFlip (pair_output_machine_computes _ _ _ _ _ hSecond hFirst))
    (select_framed_word_machine_computes flip [sb] [sa])
  rw [show (if flip then [sb] else [sa]) = [sign] by
    dsimp only [sign]
    cases flip <;> rfl] at hSignChoice
  obtain ⟨sum, hSumLen, hSum, hSumRun⟩ := binary_word_addition_machine_computes a b
  obtain ⟨diff, hDiffLen, hDiffIf, hDiffRun⟩ := binary_word_subtraction_machine_computes big small
  have hOrdered : binaryWordValue small ≤ binaryWordValue big := by
    by_cases h : binaryWordValue a < binaryWordValue b
    · simpa only [big, small, flip, h, decide_true, ite_true] using h.le
    · simpa only [big, small, flip, h, decide_false, Bool.false_eq_true, ite_false] using Nat.le_of_not_gt h
  have hDiff := hDiffIf hOrdered
  let digits := if sa ^^ sb then diff else sum
  have hDigitChoice := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _
      (compose_poly_machines_computes _ _ _ _ _ hSigns (binary_signs_xor_machine_computes sa sb))
      (pair_output_machine_computes _ _ _ _ _
        (compose_poly_machines_computes _ _ _ _ _
          (compose_poly_machines_computes _ _ _ _ _ hMagnitudes (order_binary_operands_machine_computes a b))
          hDiffRun)
        (compose_poly_machines_computes _ _ _ _ _ hMagnitudes hSumRun)))
    (select_framed_word_machine_computes (sa ^^ sb) diff sum)
  have hRun := compose_poly_machines_computes _ _ _ _ _
    (concatenate_outputs_machine_computes hSignChoice hDigitChoice)
    (normalize_signed_binary_word_machine_computes sign digits)
  refine ⟨normalizedSignedBinaryWord sign digits, ?_, ?_, normalized_signed_binary_word_sign sign digits, hRun⟩
  · rw [normalized_signed_binary_word_value]
    by_cases h : binaryWordValue a < binaryWordValue b
    · have hBa : binaryWordValue a ≤ binaryWordValue b := h.le
      simp only [big, small, flip, h, decide_true, ite_true] at hDiff
      cases sa <;> cases sb <;>
        simp [digits, sign, flip, h, signedBinaryWordValue, hSum, hDiff, Nat.cast_sub hBa] <;> omega
    · have hAb : binaryWordValue b ≤ binaryWordValue a := Nat.le_of_not_gt h
      simp only [big, small, flip, h, decide_false, Bool.false_eq_true, ite_false] at hDiff
      cases sa <;> cases sb <;>
        simp [digits, sign, flip, h, signedBinaryWordValue, hSum, hDiff, Nat.cast_sub hAb] <;> omega
  · have hDiffBound : diff.length ≤ a.length + b.length := by
      rw [hDiffLen]
      by_cases h : flip = true <;> simp [big, small, h, Nat.add_comm]
    change digits.length + 1 ≤ a.length + b.length + 2
    by_cases h : sa ^^ sb
    · simp only [digits, h, ite_true]
      omega
    · simp only [digits, h, Bool.false_eq_true, ite_false, hSumLen]
      omega

private noncomputable def signedBinaryWordAdditionMachine : PolyMachine :=
  composePolyMachines signedBinaryOperandsMachine signedBinaryAdditionBodyMachine

/-- Add any signed binary words and canonicalize the sign of a zero result. -/
private theorem signed_binary_word_addition_machine_computes (sa sb : Bool) (a b : Word) :
    ∃ out : Word, signedBinaryWordValue out = signedBinaryWordValue (sa :: a) + signedBinaryWordValue (sb :: b) ∧
      out.length ≤ a.length + b.length + 2 ∧ out.head? = some (decide (signedBinaryWordValue out < 0)) ∧
      signedBinaryWordAdditionMachine.computes (slackContextWord (sa :: a) (sb :: b)) out := by
  obtain ⟨out, hVal, hLength, hSign, hRun⟩ := signed_binary_addition_body_machine_computes sa sb a b
  exact ⟨out, hVal, hLength, hSign, compose_poly_machines_computes _ _ _ _ _
    (signed_binary_operands_machine_computes sa sb a b) hRun⟩

private noncomputable def negateSignedBinaryWordMachine : PolyMachine :=
  let negate := composePolyMachines headBitMachine complementBinaryWordMachine
  concatenateOutputsMachine negate dropHeadMachine

private theorem negate_signed_binary_word_machine_computes (sign : Bool) (digits : Word) :
    negateSignedBinaryWordMachine.computes (sign :: digits) ((!sign) :: digits) := by
  exact concatenate_outputs_machine_computes
    (compose_poly_machines_computes _ _ _ _ _ (head_bit_machine_computes sign digits)
      (complement_binary_word_machine_computes [sign]))
    (drop_head_machine_computes (sign :: digits))

private theorem negate_signed_binary_word_value (sign : Bool) (digits : Word) :
    signedBinaryWordValue ((!sign) :: digits) = -signedBinaryWordValue (sign :: digits) := by
  cases sign <;> simp [signedBinaryWordValue]

private noncomputable def signedBinaryWordSubtractionMachine : PolyMachine :=
  let negate := composePolyMachines takeFramePayloadMachine negateSignedBinaryWordMachine
  composePolyMachines (pairOutputMachine keepFrameContextMachine negate) signedBinaryWordAdditionMachine

private theorem signed_binary_word_subtraction_machine_computes (sa sb : Bool) (a b : Word) :
    ∃ out : Word, signedBinaryWordValue out = signedBinaryWordValue (sa :: a) - signedBinaryWordValue (sb :: b) ∧
      out.length ≤ a.length + b.length + 2 ∧ out.head? = some (decide (signedBinaryWordValue out < 0)) ∧
      signedBinaryWordSubtractionMachine.computes (slackContextWord (sa :: a) (sb :: b)) out := by
  obtain ⟨out, hVal, hLen, hSign, hAdd⟩ := signed_binary_word_addition_machine_computes sa (!sb) a b
  rw [negate_signed_binary_word_value, ← sub_eq_add_neg] at hVal
  have hLeft := keep_frame_context_machine_computes (sa :: a) (sb :: b)
  have hRight := take_frame_payload_computes (sa :: a) (sb :: b)
  have hNeg := compose_poly_machines_computes _ _ _ _ _ hRight (negate_signed_binary_word_machine_computes sb b)
  exact ⟨out, hVal, hLen, hSign,
    compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hLeft hNeg) hAdd⟩

private noncomputable def signedBinaryMultiplicationBodyMachine : PolyMachine :=
  let sign := composePolyMachines keepFrameContextMachine binarySignsXorMachine
  let magnitude := composePolyMachines takeFramePayloadMachine binaryMultiplicationMachine
  composePolyMachines (concatenateOutputsMachine sign magnitude) normalizeSignedBinaryWordMachine

private noncomputable def signedBinaryWordMultiplicationMachine : PolyMachine :=
  composePolyMachines signedBinaryOperandsMachine signedBinaryMultiplicationBodyMachine

private theorem signed_binary_word_multiplication_machine_computes (sa sb : Bool) (a b : Word) :
    ∃ out : Word, signedBinaryWordValue out = signedBinaryWordValue (sa :: a) * signedBinaryWordValue (sb :: b) ∧
      out.length = a.length + b.length + 1 ∧ out.head? = some (decide (signedBinaryWordValue out < 0)) ∧
      signedBinaryWordMultiplicationMachine.computes (slackContextWord (sa :: a) (sb :: b)) out := by
  obtain ⟨product, hLen, hVal, hProd⟩ := binary_multiplication_machine_computes a b
  let sign := sa ^^ sb
  let digits := slackContextWord a b
  have hSign := compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes [sa, sb] digits)
    (binary_signs_xor_machine_computes sa sb)
  have hMagnitude := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes [sa, sb] digits) hProd
  have hBody := compose_poly_machines_computes _ _ _ _ _ (concatenate_outputs_machine_computes hSign hMagnitude)
    (normalize_signed_binary_word_machine_computes sign product)
  refine ⟨normalizedSignedBinaryWord sign product, ?_, ?_, normalized_signed_binary_word_sign sign product,
    compose_poly_machines_computes _ _ _ _ _ (signed_binary_operands_machine_computes sa sb a b) hBody⟩
  · rw [normalized_signed_binary_word_value]
    cases sa <;> cases sb <;> simp [sign, signedBinaryWordValue, hVal]
  · change product.length + 1 = _
    rw [hLen]

end BoundedWeights.ExactLP
