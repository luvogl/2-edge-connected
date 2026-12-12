module

public import Solution.Optimization.ExactLP.Slack.SignedBinaryWordArithmetic
import all Solution.Optimization.ExactLP.Slack.SignedBinaryWordArithmetic
import Solution.Optimization.ExactLP.Imports

/-! # Exact rational arithmetic on binary numerators and denominators -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private structure BinaryRationalWord where
  numerator : Word
  denominator : Word

private def BinaryRationalWord.wire (q : BinaryRationalWord) : Word :=
  slackContextWord q.numerator q.denominator

private def BinaryRationalWord.value (q : BinaryRationalWord) : ℚ :=
  (signedBinaryWordValue q.numerator : ℚ) / (binaryWordValue q.denominator : ℚ)

private def BinaryRationalWord.valid (q : BinaryRationalWord) : Prop :=
  q.numerator ≠ [] ∧ 0 < binaryWordValue q.denominator

private def BinaryRationalWord.canonicalSign (q : BinaryRationalWord) : Prop :=
  q.numerator.head? = some (decide (signedBinaryWordValue q.numerator < 0))

private def binaryRationalWordOfRat (q : ℚ) : BinaryRationalWord :=
  ⟨decide (q.num < 0) :: rationalNumeratorBits q, rationalDenominatorBits q⟩

private theorem binary_rational_word_of_rat_valid (q : ℚ) : (binaryRationalWordOfRat q).valid := by
  constructor
  · exact List.cons_ne_nil _ _
  · change 0 < binaryWordValue (Computability.encodeNat q.den)
    rw [binary_word_value_encode]
    exact q.pos

private theorem binary_rational_word_of_rat_value (q : ℚ) : (binaryRationalWordOfRat q).value = q := by
  have hNum : signedBinaryWordValue (decide (q.num < 0) :: rationalNumeratorBits q) = q.num := by
    rw [signedBinaryWordValue, rationalNumeratorBits, binary_word_value_encode]
    by_cases h : q.num < 0
    · simp only [h, decide_true, ite_true, Int.ofNat_natAbs_of_nonpos h.le, neg_neg]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, Int.ofNat_natAbs_of_nonneg (le_of_not_gt h)]
  change (signedBinaryWordValue (decide (q.num < 0) :: rationalNumeratorBits q) : ℚ) /
    (binaryWordValue (Computability.encodeNat q.den) : ℚ) = q
  rw [hNum, binary_word_value_encode]
  have hDen : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.pos.ne'
  exact (div_eq_iff hDen).2 (Rat.mul_den_eq_num q).symm

private noncomputable def binaryRationalWordOfRatMachine : PolyMachine :=
  let numerator := concatenateOutputsMachine headBitMachine rationalNumeratorMachine
  pairOutputMachine numerator rationalDenominatorMachine

private theorem binary_rational_word_of_rat_machine_computes (q : ℚ) (tail : Word) :
    binaryRationalWordOfRatMachine.computes (ratWord q ++ tail) (binaryRationalWordOfRat q).wire := by
  have hSign : headBitMachine.computes (ratWord q ++ tail) [decide (q.num < 0)] := by
    rw [rat_word_append_fields]
    exact head_bit_machine_computes _ _
  exact pair_output_machine_computes _ _ _ _ _
    (concatenate_outputs_machine_computes hSign (rational_numerator_machine_computes q tail))
    (rational_denominator_machine_computes q tail)

private theorem signed_word_ne_nil_of_sign {digits : Word}
    (h : digits.head? = some (decide (signedBinaryWordValue digits < 0))) : digits ≠ [] := by
  intro he
  simp [he] at h

private noncomputable def binaryRationalDenominatorProductMachine : PolyMachine :=
  let left := composePolyMachines keepFrameContextMachine takeFramePayloadMachine
  let right := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  composePolyMachines (pairOutputMachine left right) binaryMultiplicationMachine

private theorem binary_rational_denominator_product_machine_computes (a b : BinaryRationalWord) :
    ∃ output : Word, output.length = a.denominator.length + b.denominator.length ∧
      binaryWordValue output = binaryWordValue a.denominator * binaryWordValue b.denominator ∧
      binaryRationalDenominatorProductMachine.computes (slackContextWord a.wire b.wire) output := by
  obtain ⟨output, hLen, hVal, hProduct⟩ :=
    binary_multiplication_machine_computes a.denominator b.denominator
  have hLeft := compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes a.wire b.wire)
    (take_frame_payload_computes a.numerator a.denominator)
  have hRight := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes a.wire b.wire)
    (take_frame_payload_computes b.numerator b.denominator)
  exact ⟨output, hLen, hVal,
    compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hLeft hRight) hProduct⟩

private noncomputable def binaryRationalMultiplicationMachine : PolyMachine :=
  let left := composePolyMachines keepFrameContextMachine keepFrameContextMachine
  let right := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let numerator := composePolyMachines (pairOutputMachine left right) signedBinaryWordMultiplicationMachine
  pairOutputMachine numerator binaryRationalDenominatorProductMachine

private theorem binary_rational_multiplication_machine_computes (a b : BinaryRationalWord)
    (ha : a.valid) (hb : b.valid) :
    ∃ output : BinaryRationalWord, output.valid ∧ output.canonicalSign ∧ output.value = a.value * b.value ∧
      output.numerator.length ≤ a.numerator.length + b.numerator.length ∧
      output.denominator.length = a.denominator.length + b.denominator.length ∧
      binaryRationalMultiplicationMachine.computes (slackContextWord a.wire b.wire) output.wire := by
  obtain ⟨sa, da, hA⟩ := List.exists_cons_of_ne_nil ha.1
  obtain ⟨sb, db, hB⟩ := List.exists_cons_of_ne_nil hb.1
  obtain ⟨num, hNum, hNumLen, hSign, hNumRun⟩ := signed_binary_word_multiplication_machine_computes sa sb da db
  rw [← hA, ← hB] at hNum hNumRun
  obtain ⟨den, hDenLen, hDen, hDenRun⟩ := binary_rational_denominator_product_machine_computes a b
  have hPositive : 0 < binaryWordValue den := by rw [hDen]; exact Nat.mul_pos ha.2 hb.2
  have hLeft := compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes a.wire b.wire)
    (keep_frame_context_machine_computes a.numerator a.denominator)
  have hRight := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes a.wire b.wire)
    (keep_frame_context_machine_computes b.numerator b.denominator)
  have hNumResult := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hLeft hRight) hNumRun
  refine ⟨⟨num, den⟩, ⟨signed_word_ne_nil_of_sign hSign, hPositive⟩, hSign, ?_, ?_, hDenLen,
    pair_output_machine_computes _ _ _ _ _ hNumResult hDenRun⟩
  · simp only [BinaryRationalWord.value, hNum, hDen, Int.cast_mul, Nat.cast_mul, div_mul_div_comm]
  · simp only [hNumLen, hA, hB, List.length_cons]
    omega

private noncomputable def signedUnsignedBinaryProductMachine : PolyMachine :=
  let nonnegative := composePolyMachines takeFramePayloadMachine (addWordPrefixMachine [false])
  composePolyMachines (pairOutputMachine keepFrameContextMachine nonnegative) signedBinaryWordMultiplicationMachine

private theorem signed_unsigned_binary_product_machine_computes (a b : Word) (ha : a ≠ []) :
    ∃ output : Word, output ≠ [] ∧ output.length = a.length + b.length ∧
      signedBinaryWordValue output = signedBinaryWordValue a * (binaryWordValue b : ℤ) ∧
      signedUnsignedBinaryProductMachine.computes (slackContextWord a b) output := by
  obtain ⟨sign, bits, rfl⟩ := List.exists_cons_of_ne_nil ha
  obtain ⟨out, hVal, hLen, hSign, hRun⟩ := signed_binary_word_multiplication_machine_computes sign false bits b
  have hRight := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes (sign :: bits) b)
    (add_word_prefix_machine_computes [false] b)
  refine ⟨out, signed_word_ne_nil_of_sign hSign, ?_, hVal, ?_⟩
  · simp only [hLen, List.length_cons]
    omega
  · exact compose_poly_machines_computes _ _ _ _ _
      (pair_output_machine_computes _ _ _ _ _ (keep_frame_context_machine_computes (sign :: bits) b) hRight) hRun

private noncomputable def binaryRationalCrossNumeratorsMachine : PolyMachine :=
  let numA := composePolyMachines keepFrameContextMachine keepFrameContextMachine
  let denA := composePolyMachines keepFrameContextMachine takeFramePayloadMachine
  let numB := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let denB := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  pairOutputMachine
    (composePolyMachines (pairOutputMachine numA denB) signedUnsignedBinaryProductMachine)
    (composePolyMachines (pairOutputMachine numB denA) signedUnsignedBinaryProductMachine)

private theorem binary_rational_cross_numerators_machine_computes (a b : BinaryRationalWord)
    (ha : a.valid) (hb : b.valid) :
    ∃ left right : Word, left ≠ [] ∧ right ≠ [] ∧
      left.length = a.numerator.length + b.denominator.length ∧
      right.length = b.numerator.length + a.denominator.length ∧
      signedBinaryWordValue left = signedBinaryWordValue a.numerator * (binaryWordValue b.denominator : ℤ) ∧
      signedBinaryWordValue right = signedBinaryWordValue b.numerator * (binaryWordValue a.denominator : ℤ) ∧
      binaryRationalCrossNumeratorsMachine.computes (slackContextWord a.wire b.wire) (slackContextWord left right) := by
  obtain ⟨left, hLeftNonempty, hLeftLength, hLeftVal, hLeftProduct⟩ :=
    signed_unsigned_binary_product_machine_computes a.numerator b.denominator ha.1
  obtain ⟨right, hRightNonempty, hRightLength, hRightVal, hRightProduct⟩ :=
    signed_unsigned_binary_product_machine_computes b.numerator a.denominator hb.1
  have hA := keep_frame_context_machine_computes a.wire b.wire
  have hB := take_frame_payload_computes a.wire b.wire
  have hNumA := compose_poly_machines_computes _ _ _ _ _ hA
    (keep_frame_context_machine_computes a.numerator a.denominator)
  have hDenA := compose_poly_machines_computes _ _ _ _ _ hA
    (take_frame_payload_computes a.numerator a.denominator)
  have hNumB := compose_poly_machines_computes _ _ _ _ _ hB
    (keep_frame_context_machine_computes b.numerator b.denominator)
  have hDenB := compose_poly_machines_computes _ _ _ _ _ hB
    (take_frame_payload_computes b.numerator b.denominator)
  exact ⟨left, right, hLeftNonempty, hRightNonempty, hLeftLength, hRightLength, hLeftVal, hRightVal,
    pair_output_machine_computes _ _ _ _ _
      (compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hNumA hDenB) hLeftProduct)
      (compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hNumB hDenA) hRightProduct)⟩

private noncomputable def signedBinaryAddSubMachine (subtract : Bool) : PolyMachine :=
  if subtract then signedBinaryWordSubtractionMachine else signedBinaryWordAdditionMachine

private theorem signed_binary_add_sub_machine_computes (subtract : Bool) (a b : Word) (ha : a ≠ []) (hb : b ≠ []) :
    ∃ out : Word, out.length ≤ a.length + b.length ∧
      out.head? = some (decide (signedBinaryWordValue out < 0)) ∧
      signedBinaryWordValue out = (if subtract then signedBinaryWordValue a - signedBinaryWordValue b
        else signedBinaryWordValue a + signedBinaryWordValue b) ∧
      (signedBinaryAddSubMachine subtract).computes (slackContextWord a b) out := by
  obtain ⟨sa, da, rfl⟩ := List.exists_cons_of_ne_nil ha
  obtain ⟨sb, db, rfl⟩ := List.exists_cons_of_ne_nil hb
  cases subtract
  · obtain ⟨out, hVal, hLen, hSign, hRun⟩ := signed_binary_word_addition_machine_computes sa sb da db
    exact ⟨out, by simp only [List.length_cons]; omega, hSign, hVal, hRun⟩
  · obtain ⟨out, hVal, hLen, hSign, hRun⟩ := signed_binary_word_subtraction_machine_computes sa sb da db
    exact ⟨out, by simp only [List.length_cons]; omega, hSign, hVal, hRun⟩

private noncomputable def binaryRationalAddSubMachine (subtract : Bool) : PolyMachine :=
  let numerator := composePolyMachines binaryRationalCrossNumeratorsMachine (signedBinaryAddSubMachine subtract)
  pairOutputMachine numerator binaryRationalDenominatorProductMachine

/-- Cross multiplication gives exact addition and subtraction, with no
reduction step needed for the binary numerator and denominator fields. -/
private theorem binary_rational_add_sub_machine_computes (subtract : Bool) (a b : BinaryRationalWord)
    (ha : a.valid) (hb : b.valid) :
    ∃ output : BinaryRationalWord, output.valid ∧ output.canonicalSign ∧
      output.value = (if subtract then a.value - b.value else a.value + b.value) ∧
      output.numerator.length ≤ a.numerator.length + b.numerator.length + a.denominator.length + b.denominator.length ∧
      output.denominator.length = a.denominator.length + b.denominator.length ∧
      (binaryRationalAddSubMachine subtract).computes (slackContextWord a.wire b.wire) output.wire := by
  obtain ⟨left, right, hLeft, hRight, hLLen, hRLen, hLVal, hRVal, hCross⟩ :=
    binary_rational_cross_numerators_machine_computes a b ha hb
  obtain ⟨num, hNumLen, hSign, hNum, hNumRun⟩ := signed_binary_add_sub_machine_computes subtract left right hLeft hRight
  obtain ⟨den, hDenLen, hDen, hDenRun⟩ := binary_rational_denominator_product_machine_computes a b
  have hPositive : 0 < binaryWordValue den := by rw [hDen]; exact Nat.mul_pos ha.2 hb.2
  have hNumResult := compose_poly_machines_computes _ _ _ _ _ hCross hNumRun
  refine ⟨⟨num, den⟩, ⟨signed_word_ne_nil_of_sign hSign, hPositive⟩, hSign, ?_, by change num.length ≤ _; omega, hDenLen,
    pair_output_machine_computes _ _ _ _ _ hNumResult hDenRun⟩
  have hDa : (binaryWordValue a.denominator : ℚ) ≠ 0 := by exact_mod_cast ha.2.ne'
  have hDb : (binaryWordValue b.denominator : ℚ) ≠ 0 := by exact_mod_cast hb.2.ne'
  change (signedBinaryWordValue num : ℚ) / (binaryWordValue den : ℚ) = _
  cases subtract <;>
    simp only [hNum, hLVal, hRVal, hDen, Bool.false_eq_true, ite_false, ite_true, Int.cast_add,
      Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, BinaryRationalWord.value] <;>
    field_simp [hDa, hDb]

private noncomputable def binaryRationalReciprocalMachine : PolyMachine :=
  let sign := composePolyMachines keepFrameContextMachine headBitMachine
  let numerator := concatenateOutputsMachine sign takeFramePayloadMachine
  let denominator := composePolyMachines keepFrameContextMachine dropHeadMachine
  pairOutputMachine numerator denominator

private theorem binary_rational_reciprocal_machine_computes (a : BinaryRationalWord) (ha : a.valid)
    (hNonzero : a.value ≠ 0) :
    ∃ output : BinaryRationalWord, output.valid ∧ output.value = a.value⁻¹ ∧
      output.numerator.length = a.denominator.length + 1 ∧ output.denominator.length + 1 = a.numerator.length ∧
      binaryRationalReciprocalMachine.computes a.wire output.wire := by
  obtain ⟨sign, digits, hNum⟩ := List.exists_cons_of_ne_nil ha.1
  have hDigits : 0 < binaryWordValue digits := by
    by_contra! h
    have hz : binaryWordValue digits = 0 := Nat.eq_zero_of_le_zero h
    apply hNonzero
    cases sign <;> simp [BinaryRationalWord.value, hNum, signedBinaryWordValue, hz]
  have hLeft := keep_frame_context_machine_computes a.numerator a.denominator
  have hRight := take_frame_payload_computes a.numerator a.denominator
  have hSignRun : headBitMachine.computes a.numerator [sign] := by
    rw [hNum]
    exact head_bit_machine_computes sign digits
  have hDenRun : dropHeadMachine.computes a.numerator digits := by
    rw [hNum]
    exact drop_head_machine_computes (sign :: digits)
  have hNewNum := concatenate_outputs_machine_computes
    (compose_poly_machines_computes _ _ _ _ _ hLeft hSignRun) hRight
  have hNewDen := compose_poly_machines_computes _ _ _ _ _ hLeft hDenRun
  refine ⟨⟨sign :: a.denominator, digits⟩, ⟨List.cons_ne_nil _ _, hDigits⟩, ?_, rfl, ?_,
    pair_output_machine_computes _ _ _ _ _ hNewNum hNewDen⟩
  · cases sign <;> simp [BinaryRationalWord.value, hNum, signedBinaryWordValue, inv_div, neg_div]
  · simp only [hNum, List.length_cons]

private noncomputable def binaryRationalDivisionMachine : PolyMachine :=
  let reciprocal := composePolyMachines takeFramePayloadMachine binaryRationalReciprocalMachine
  composePolyMachines (pairOutputMachine keepFrameContextMachine reciprocal) binaryRationalMultiplicationMachine

private theorem binary_rational_division_machine_computes (a b : BinaryRationalWord) (ha : a.valid) (hb : b.valid)
    (hNonzero : b.value ≠ 0) :
    ∃ output : BinaryRationalWord, output.valid ∧ output.canonicalSign ∧ output.value = a.value / b.value ∧
      output.numerator.length ≤ a.numerator.length + b.denominator.length + 1 ∧
      output.denominator.length + 1 = a.denominator.length + b.numerator.length ∧
      binaryRationalDivisionMachine.computes (slackContextWord a.wire b.wire) output.wire := by
  obtain ⟨inverse, hInv, hInvVal, hInvNum, hInvDen, hReciprocal⟩ :=
    binary_rational_reciprocal_machine_computes b hb hNonzero
  obtain ⟨output, hOut, hOutSign, hOutVal, hOutNum, hOutDen, hMultiply⟩ :=
    binary_rational_multiplication_machine_computes a inverse ha hInv
  have hLeft := keep_frame_context_machine_computes a.wire b.wire
  have hRight := compose_poly_machines_computes _ _ _ _ _
    (take_frame_payload_computes a.wire b.wire) hReciprocal
  refine ⟨output, hOut, hOutSign, ?_, by omega, by omega, ?_⟩
  · rw [hOutVal, hInvVal, div_eq_mul_inv]
  · exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hLeft hRight) hMultiply

private noncomputable def binaryRationalLessMachine : PolyMachine :=
  let sign := composePolyMachines keepFrameContextMachine headBitMachine
  composePolyMachines (binaryRationalAddSubMachine true) sign

private theorem binary_rational_less_machine_computes (a b : BinaryRationalWord) (ha : a.valid) (hb : b.valid) :
    binaryRationalLessMachine.computes (slackContextWord a.wire b.wire) [decide (a.value < b.value)] := by
  obtain ⟨difference, hValid, hSign, hVal, _, _, hRun⟩ := binary_rational_add_sub_machine_computes true a b ha hb
  obtain ⟨sign, digits, hNum⟩ := List.exists_cons_of_ne_nil hValid.1
  have hSignEq : sign = decide (signedBinaryWordValue difference.numerator < 0) := by
    have h : difference.numerator.head? = some (decide (signedBinaryWordValue difference.numerator < 0)) := hSign
    exact Option.some.inj (by simpa only [hNum, List.head?_cons] using h)
  have hDen : 0 < (binaryWordValue difference.denominator : ℚ) := by exact_mod_cast hValid.2
  have hLess : signedBinaryWordValue difference.numerator < 0 ↔ a.value < b.value := by
    calc
      _ ↔ (signedBinaryWordValue difference.numerator : ℚ) < 0 := by exact_mod_cast Iff.rfl
      _ ↔ difference.value < 0 := by
        rw [BinaryRationalWord.value, div_lt_iff₀ hDen, zero_mul]
      _ ↔ _ := by
        change difference.value = a.value - b.value at hVal
        rw [hVal, sub_neg]
  have hFlag : sign = decide (a.value < b.value) :=
    hSignEq.trans (Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hLess))
  have hHead : headBitMachine.computes difference.numerator [decide (a.value < b.value)] := by
    rw [hNum, hFlag]
    exact head_bit_machine_computes _ _
  exact compose_poly_machines_computes _ _ _ _ _ hRun
    (compose_poly_machines_computes _ _ _ _ _
      (keep_frame_context_machine_computes difference.numerator difference.denominator) hHead)

end BoundedWeights.ExactLP
