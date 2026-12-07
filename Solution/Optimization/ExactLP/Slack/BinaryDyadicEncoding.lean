module

public import Solution.Optimization.ExactLP.Slack.BinaryCanonicalWords
public import Solution.Optimization.ExactLP.Slack.BinaryDyadicRounding
public import Solution.Optimization.ExactLP.Slack.LPFeasibilityParameters
import all Solution.Optimization.ExactLP.Slack.BinaryCanonicalWords
import all Solution.Optimization.ExactLP.Slack.BinaryDyadicRounding
import all Solution.Optimization.ExactLP.Slack.LPFeasibilityParameters
import Solution.Optimization.ExactLP.Imports

/-! # Canonical rational encodings for dyadic objective thresholds -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private theorem exists_leading_false_split (bits : Word) :
    ∃ k tail, bits = List.replicate k false ++ tail ∧ (tail = [] ∨ ∃ after, tail = true :: after) := by
  induction bits with
  | nil => exact ⟨0, [], rfl, Or.inl rfl⟩
  | cons b bits ih =>
    cases b with
    | false =>
      obtain ⟨k, tail, hBits, hTail⟩ := ih
      exact ⟨k + 1, tail, by rw [List.replicate_succ, List.cons_append, hBits], hTail⟩
    | true => exact ⟨0, true :: bits, rfl, Or.inr ⟨bits, rfl⟩⟩

private noncomputable def canonicalDyadicRationalMachine : PolyMachine :=
  let exponent := keepFrameContextMachine
  let signed := takeFramePayloadMachine
  let sign := composePolyMachines signed headBitMachine
  let magnitude := composePolyMachines signed dropHeadMachine
  let padded := concatenateOutputsMachine magnitude (composePolyMachines exponent (mapWordMachine (fun _ => [false]) []))
  let low := composePolyMachines (pairOutputMachine exponent magnitude) resizeBinaryWordMachine
  let canceled := composePolyMachines low leadingFalseTicksMachine
  let remove := composePolyMachines unframeUnarySelectorMachine takeFramePayloadMachine
  let reduced := composePolyMachines (pairOutputMachine canceled padded) remove
  let bits := composePolyMachines reduced canonicalBinaryDigitsMachine
  let normalized := composePolyMachines (concatenateOutputsMachine sign bits) normalizeSignedBinaryWordMachine
  let numerator := concatenateOutputsMachine (composePolyMachines normalized headBitMachine)
    (composePolyMachines bits batchEntryMachine)
  let remaining := composePolyMachines (pairOutputMachine canceled exponent) trimSuffixMachine
  let denominator := composePolyMachines remaining naturalPowerOfTwoWordMachine
  concatenateOutputsMachine numerator denominator

private theorem dyadic_ratio_after_cancellation (sign : Bool) (digits rest : Word) (exponent k : ℕ)
    (hk : k ≤ exponent) (hValue : binaryWordValue digits = 2 ^ k * binaryWordValue rest) :
    (signedBinaryWordValue (sign :: digits) : ℚ) / dyadicGrid exponent =
      (signedBinaryWordValue (sign :: rest) : ℚ) / ((2 : ℤ) ^ (exponent - k) : ℤ) := by
  have hSigned : signedBinaryWordValue (sign :: digits) = (2 : ℤ) ^ k * signedBinaryWordValue (sign :: rest) := by
    cases sign <;>
      simp only [signedBinaryWordValue, Bool.false_eq_true, ite_false, ite_true, hValue, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat, mul_neg]
  have hExp : exponent = k + (exponent - k) := (Nat.add_sub_of_le hk).symm
  simp only [hSigned, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, dyadicGrid]
  conv_lhs => rw [hExp, pow_add]
  exact mul_div_mul_left _ _ (by positivity : (2 : ℚ) ^ k ≠ 0)

set_option maxHeartbeats 550000 in
/-- Convert a possibly padded signed mantissa at grid exponent `exponent`
to the canonical rational word expected by the LP parser. -/
private theorem canonical_dyadic_rational_machine_computes (exponent : ℕ) (sign : Bool) (digits : Word) :
    canonicalDyadicRationalMachine.computes (slackContextWord (unaryNatWord exponent) (sign :: digits))
      (ratWord ((signedBinaryWordValue (sign :: digits) : ℚ) / dyadicGrid exponent)) := by
  let ticks := unaryNatWord exponent
  let signed := sign :: digits
  let input := slackContextWord ticks signed
  let padded := digits ++ List.replicate exponent false
  let low := resizedBinaryWord exponent digits
  let high := padded.drop exponent
  obtain ⟨k, tail, hLow, hTail⟩ := exists_leading_false_split low
  let rest := tail ++ high
  let mag := binaryWordValue rest
  let core := Computability.encodeNat mag
  let z := signedBinaryWordValue (sign :: rest)
  let remaining := exponent - k
  let q := (signedBinaryWordValue signed : ℚ) / dyadicGrid exponent
  have hLowLen : low.length = exponent := resized_binary_word_length _ _
  have hk : k ≤ exponent := by
    rw [hLow, List.length_append, List.length_replicate] at hLowLen
    omega
  have hSplit : padded = List.replicate k false ++ rest := by
    have hJoin : low ++ high = padded := List.take_append_drop exponent padded
    rw [hLow, List.append_assoc] at hJoin
    exact hJoin.symm
  have hValue : binaryWordValue digits = 2 ^ k * mag := by
    rw [← binary_word_value_padding digits exponent]
    change binaryWordValue padded = _
    rw [hSplit]
    exact binary_word_value_zero_prefix k rest
  have hAbs : z.natAbs = mag := by
    cases sign <;> simp [z, mag, signedBinaryWordValue]
  have hCoprime : Nat.Coprime z.natAbs ((2 : ℤ) ^ remaining).natAbs := by
    rw [hAbs, Int.natAbs_pow]
    change Nat.Coprime mag (2 ^ remaining)
    by_cases h : k = exponent
    · simpa only [remaining, h, Nat.sub_self, pow_zero] using Nat.coprime_one_right mag
    · have hk' : k < exponent := lt_of_le_of_ne hk h
      rcases hTail with hNil | ⟨suffix, hTrue⟩
      · rw [hLow, hNil, List.append_nil, List.length_replicate] at hLowLen
        omega
      · have hOdd : Odd mag := by
          refine ⟨binaryWordValue (suffix ++ high), ?_⟩
          simp only [mag, rest, hTrue, List.cons_append, binary_word_value_cons, Bool.toNat_true]
        exact (Nat.coprime_two_right.mpr hOdd).pow_right remaining
  have hRational : q = (z : ℚ) / ((2 : ℤ) ^ remaining : ℤ) :=
    dyadic_ratio_after_cancellation sign digits rest exponent k hk hValue
  have hDen := Rat.den_div_eq_of_coprime (by positivity : (0 : ℤ) < 2 ^ remaining) hCoprime
  have hDenEq : q.den = 2 ^ remaining := by
    rw [hRational]
    exact_mod_cast hDen
  have hNumEq : q.num = z := by
    rw [hRational]
    exact Rat.num_div_eq_of_coprime (by positivity) hCoprime
  have hTicks := keep_frame_context_machine_computes ticks signed
  have hSigned := take_frame_payload_computes ticks signed
  have hSign := compose_poly_machines_computes _ _ _ _ _ hSigned (head_bit_machine_computes sign digits)
  have hDigits := compose_poly_machines_computes _ _ _ _ _ hSigned (drop_head_machine_computes signed)
  have hZeros := map_word_machine_computes (fun _ => [false]) [] ticks
  rw [List.append_nil, zero_ticks_machine_word exponent] at hZeros
  have hPad := concatenate_outputs_machine_computes hDigits (compose_poly_machines_computes _ _ _ _ _ hTicks hZeros)
  have hLowRun := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hTicks hDigits)
    (resize_binary_word_machine_computes exponent digits)
  have hCount := leading_false_ticks_machine_computes k tail hTail
  rw [← hLow] at hCount
  have hCanceled := compose_poly_machines_computes _ _ _ _ _ hLowRun hCount
  have hDrop := frame_counted_prefix_machine_computes (List.replicate k false) rest
  rw [List.length_replicate, ← hSplit] at hDrop
  have hRest := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hCanceled hPad)
    (compose_poly_machines_computes _ _ _ _ _ hDrop (take_frame_payload_computes (List.replicate k false) rest))
  have hBits := compose_poly_machines_computes _ _ _ _ _ hRest (canonical_binary_digits_machine_computes rest)
  have hNormalized := compose_poly_machines_computes _ _ _ _ _ (concatenate_outputs_machine_computes hSign hBits)
    (normalize_signed_binary_word_machine_computes sign core)
  have hValueCore : signedBinaryWordValue (sign :: core) = z := by
    cases sign <;> simp only [z, signedBinaryWordValue, core, binary_word_value_encode, mag, Bool.false_eq_true,
      ite_false, ite_true]
  have hCanonical := normalized_signed_binary_word_sign sign core
  rw [normalized_signed_binary_word_value, hValueCore, ← hNumEq] at hCanonical
  have hReadSign : headBitMachine.computes (normalizedSignedBinaryWord sign core) [decide (q.num < 0)] := by
    unfold normalizedSignedBinaryWord at hCanonical ⊢
    simp only [List.head?_cons, Option.some.injEq] at hCanonical
    rw [hCanonical]
    exact head_bit_machine_computes _ core
  have hMag := compose_poly_machines_computes _ _ _ _ _ hBits (batch_entry_machine_computes core)
  have hNumerator := concatenate_outputs_machine_computes
    (compose_poly_machines_computes _ _ _ _ _ hNormalized hReadSign) hMag
  have hSplitTicks : unaryNatWord remaining ++ unaryNatWord k = ticks := by
    rw [unary_nat_word_append, Nat.sub_add_cancel hk]
  have hRemaining := trim_suffix_machine_computes (unaryNatWord k) (unaryNatWord remaining) (unaryNatWord k) rfl
  rw [hSplitTicks] at hRemaining
  have hDenRun := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hCanceled hTicks) hRemaining)
    (natural_power_of_two_word_machine_computes remaining)
  have hRun := concatenate_outputs_machine_computes hNumerator hDenRun
  have hWire : ([decide (q.num < 0)] ++ batchEntryWord core) ++ natWord (2 ^ remaining) = ratWord q := by
    have hCore : core = Computability.encodeNat q.num.natAbs := by rw [hNumEq, hAbs]
    simp only [ratWord, intWord, hCore, hDenEq, natWord, batchEntryWord, List.append_assoc, List.cons_append, List.nil_append]
  rwa [hWire] at hRun

end BoundedWeights.ExactLP
