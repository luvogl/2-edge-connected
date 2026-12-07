module

public import Solution.Optimization.ExactLP.Slack.BinaryDyadicRounding
public import Solution.Optimization.ExactLP.Slack.BinaryWordResize
public import Solution.Optimization.ExactLP.Slack.EllipsoidWireBounds
import all Solution.Optimization.ExactLP.Slack.BinaryDyadicRounding
import all Solution.Optimization.ExactLP.Slack.BinaryWordResize
import all Solution.Optimization.ExactLP.Slack.EllipsoidWireBounds
import Solution.Optimization.ExactLP.Imports

/-! # Reading and writing the fixed-width ellipsoid slots -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def binaryEllipsoidSlotRationalWord (grid : ℕ) (slot : Word) : BinaryRationalWord :=
  ⟨slot, List.replicate grid false ++ [true]⟩

private theorem binary_ellipsoid_slot_denominator_value (grid : ℕ) (slot : Word) :
    binaryWordValue (binaryEllipsoidSlotRationalWord grid slot).denominator = 2 ^ grid := by
  rw [binaryEllipsoidSlotRationalWord, binary_word_value_zero_prefix]
  change 2 ^ grid * 1 = 2 ^ grid
  exact Nat.mul_one _

private theorem binary_ellipsoid_slot_rational_word_valid (grid : ℕ) (slot : Word) (hs : slot ≠ []) :
    (binaryEllipsoidSlotRationalWord grid slot).valid := by
  refine ⟨hs, ?_⟩
  rw [binary_ellipsoid_slot_denominator_value]
  positivity

private theorem binary_ellipsoid_slot_rational_word_value (grid width : ℕ) (q : ℚ)
    (hq : OnEllipsoidGrid grid q) :
    (binaryEllipsoidSlotRationalWord grid (ellipsoidFixedIntWord width (scaledEllipsoidInteger grid q))).value = q := by
  rw [BinaryRationalWord.value, binary_ellipsoid_slot_denominator_value, Nat.cast_pow, Nat.cast_ofNat]
  exact ellipsoid_cell_roundtrip grid width q hq

private noncomputable def binaryEllipsoidSlotRationalWordMachine : PolyMachine :=
  let denominator := composePolyMachines keepFrameContextMachine (mapWordMachine (fun _ => [false]) [true])
  pairOutputMachine takeFramePayloadMachine denominator

/-- Attach the grid denominator to a signed slot without changing its digits. -/
private theorem binary_ellipsoid_slot_rational_word_machine_computes (grid : ℕ) (slot : Word) :
    binaryEllipsoidSlotRationalWordMachine.computes (slackContextWord (unaryNatWord grid) slot)
      (binaryEllipsoidSlotRationalWord grid slot).wire := by
  have hTicks := keep_frame_context_machine_computes (unaryNatWord grid) slot
  have hDen := map_word_machine_computes (fun _ => [false]) [true] (unaryNatWord grid)
  rw [zero_ticks_machine_word] at hDen
  exact pair_output_machine_computes _ _ _ _ _ (take_frame_payload_computes (unaryNatWord grid) slot)
    (compose_poly_machines_computes _ _ _ _ _ hTicks hDen)

private noncomputable def resizeSignedBinaryWordMachine : PolyMachine :=
  let sign := composePolyMachines takeFramePayloadMachine headBitMachine
  let digits := composePolyMachines takeFramePayloadMachine dropHeadMachine
  let magnitude := composePolyMachines (pairOutputMachine keepFrameContextMachine digits) resizeBinaryWordMachine
  concatenateOutputsMachine sign magnitude

/-- A fitting signed value with a canonical sign is written in exactly the
format expected by the fixed-width ellipsoid state. -/
private theorem resize_signed_binary_word_machine_computes (width : ℕ) (sign : Bool) (digits : Word)
    (hSign : sign = decide (signedBinaryWordValue (sign :: digits) < 0))
    (hFit : (signedBinaryWordValue (sign :: digits)).natAbs.size ≤ width) :
    resizeSignedBinaryWordMachine.computes (slackContextWord (unaryNatWord width) (sign :: digits))
      (ellipsoidFixedIntWord width (signedBinaryWordValue (sign :: digits))) := by
  let z := signedBinaryWordValue (sign :: digits)
  have hAbs : z.natAbs = binaryWordValue digits := by
    cases sign <;> simp [z, signedBinaryWordValue]
  have hDigitsFit : binaryWordValue digits < 2 ^ width := by
    rw [← hAbs]
    exact Nat.size_le.mp hFit
  let low := resizedBinaryWord width digits
  let canonical := Computability.encodeNat z.natAbs ++ List.replicate (width - z.natAbs.size) false
  have hCanonicalLength : canonical.length = width := by
    simp only [canonical, List.length_append, List.length_replicate, encode_nat_length]
    exact Nat.add_sub_of_le (show z.natAbs.size ≤ width from hFit)
  have hCanonicalValue : binaryWordValue canonical = binaryWordValue digits := by
    simp only [canonical, binary_word_value_padding, binary_word_value_encode, hAbs]
  have hSame : low = canonical :=
    binary_word_eq_of_length_eq_of_value_eq low canonical
      ((resized_binary_word_length width digits).trans hCanonicalLength.symm)
      ((resized_binary_word_value width digits hDigitsFit).trans hCanonicalValue.symm)
  let ticks := unaryNatWord width
  have hWidth := keep_frame_context_machine_computes ticks (sign :: digits)
  have hBody := take_frame_payload_computes ticks (sign :: digits)
  have hSignRun := compose_poly_machines_computes _ _ _ _ _ hBody (head_bit_machine_computes sign digits)
  have hDigits := compose_poly_machines_computes _ _ _ _ _ hBody (drop_head_machine_computes (sign :: digits))
  have hMagnitude := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hWidth hDigits) (resize_binary_word_machine_computes width digits)
  have hRun := concatenate_outputs_machine_computes hSignRun hMagnitude
  have hWire : sign :: low = ellipsoidFixedIntWord width z := by
    change sign :: low = decide (z < 0) :: canonical
    exact congrArg₂ List.cons hSign hSame
  change resizeSignedBinaryWordMachine.computes (slackContextWord ticks (sign :: digits)) _
  rw [← hWire]
  exact hRun

private noncomputable def ellipsoidGridSlotMachine (rounding : PolyMachine) : PolyMachine :=
  composePolyMachines (pairOutputMachine keepFrameContextMachine (composePolyMachines takeFramePayloadMachine rounding))
    resizeSignedBinaryWordMachine

private theorem ellipsoid_grid_slot_machine_computes (rounding : PolyMachine) (width grid : ℕ)
    (input : Word) (value : ℚ)
    (hRounded : ∃ digits : Word, (signedBinaryWordValue digits : ℚ) / dyadicGrid grid = value ∧
      digits.head? = some (decide (signedBinaryWordValue digits < 0)) ∧ rounding.computes input digits)
    (hFit : (scaledEllipsoidInteger grid value).natAbs.size ≤ width) :
    (ellipsoidGridSlotMachine rounding).computes (slackContextWord (unaryNatWord width) input)
      (ellipsoidFixedIntWord width (scaledEllipsoidInteger grid value)) := by
  obtain ⟨digits, hValue, hSign, hCompute⟩ := hRounded
  have hInt : scaledEllipsoidInteger grid value = signedBinaryWordValue digits := scaled_ellipsoid_integer_eq hValue.symm
  obtain ⟨sign, mag, hDigits⟩ := List.exists_cons_of_ne_nil (signed_word_ne_nil_of_sign hSign)
  have hCanonical : sign = decide (signedBinaryWordValue (sign :: mag) < 0) := by
    rw [hDigits, List.head?_cons, Option.some.injEq] at hSign
    exact hSign
  have hFitDigits : (signedBinaryWordValue (sign :: mag)).natAbs.size ≤ width := by
    rwa [hInt, hDigits] at hFit
  have hPrepared := pair_output_machine_computes _ _ _ _ _
    (keep_frame_context_machine_computes (unaryNatWord width) input)
    (compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes (unaryNatWord width) input) hCompute)
  rw [hDigits] at hPrepared
  rw [hInt, hDigits]
  exact compose_poly_machines_computes _ _ _ _ _ hPrepared
    (resize_signed_binary_word_machine_computes width sign mag hCanonical hFitDigits)

private theorem binary_dyadic_floor_slot_machine_computes (width k : ℕ) (a : BinaryRationalWord) (ha : a.valid)
    (hFit : (scaledEllipsoidInteger k (dyadicFloor k a.value)).natAbs.size ≤ width) :
    (ellipsoidGridSlotMachine binaryDyadicFloorMachine).computes
      (slackContextWord (unaryNatWord width) (slackContextWord (unaryNatWord k) a.wire))
      (ellipsoidFixedIntWord width (scaledEllipsoidInteger k (dyadicFloor k a.value))) :=
  ellipsoid_grid_slot_machine_computes _ width k _ _ (binary_dyadic_floor_machine_computes k a ha) hFit

private theorem binary_dyadic_sqrt_quotient_slot_machine_computes (width k : ℕ) (a b : BinaryRationalWord)
    (ha : a.valid) (hSign : a.canonicalSign) (hb : b.valid) (hPos : 0 < b.value)
    (hFit : (scaledEllipsoidInteger k (dyadicSqrtQuotient k a.value b.value)).natAbs.size ≤ width) :
    (ellipsoidGridSlotMachine binaryDyadicSqrtQuotientMachine).computes
      (slackContextWord (unaryNatWord width) (slackContextWord (unaryNatWord k) (slackContextWord a.wire b.wire)))
      (ellipsoidFixedIntWord width (scaledEllipsoidInteger k (dyadicSqrtQuotient k a.value b.value))) :=
  ellipsoid_grid_slot_machine_computes _ width k _ _
    (binary_dyadic_sqrt_quotient_machine_computes k a b ha hSign hb hPos) hFit

end BoundedWeights.ExactLP
