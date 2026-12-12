module

public import Solution.Optimization.ExactLP.Slack.BoundedLPRobustFeasibility
import all Solution.Optimization.ExactLP.Slack.BoundedLPRobustFeasibility
import Solution.Optimization.ExactLP.Imports

/-! # Encoding the box radius, tolerance, and inner radius for LP feasibility -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def powerOfTwoPosNum : ℕ → PosNum
  | 0 => .one
  | k + 1 => .bit0 (powerOfTwoPosNum k)

private theorem cast_power_of_two_pos_num (k : ℕ) : (powerOfTwoPosNum k : ℕ) = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [powerOfTwoPosNum, PosNum.cast_bit0, ih, pow_succ', two_mul]

private theorem encode_power_of_two_pos_num (k : ℕ) :
    Computability.encodePosNum (powerOfTwoPosNum k) = List.replicate k false ++ [true] := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [powerOfTwoPosNum, Computability.encodePosNum, ih, List.replicate_succ, List.cons_append]

private theorem encode_nat_of_pos_num (n : PosNum) : Computability.encodeNat (n : ℕ) = Computability.encodePosNum n := by
  simp only [Computability.encodeNat, PosNum.of_to_nat, Computability.encodeNum]

private theorem encode_nat_power_of_two (k : ℕ) : Computability.encodeNat (2 ^ k) = List.replicate k false ++ [true] := by
  rw [← cast_power_of_two_pos_num k, encode_nat_of_pos_num, encode_power_of_two_pos_num]

private theorem encode_nat_succ_power_plus_one (k : ℕ) :
    Computability.encodeNat ((2 : ℕ) ^ (k + 1) + 1) = true :: (List.replicate k false ++ [true]) := by
  have h : (PosNum.bit1 (powerOfTwoPosNum k) : ℕ) = 2 ^ (k + 1) + 1 := by
    rw [PosNum.cast_bit1, cast_power_of_two_pos_num, pow_succ', two_mul]
  rw [← h, encode_nat_of_pos_num, Computability.encodePosNum, encode_power_of_two_pos_num]

private noncomputable def naturalPowerOfTwoWordMachine : PolyMachine :=
  composePolyMachines (mapWordMachine (fun _ => [false]) [true]) batchEntryMachine

private theorem zero_ticks_machine_word (k : ℕ) :
    (unaryNatWord k).flatMap (fun _ => [false]) = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [unaryNatWord, List.replicate_succ, List.flatMap_cons, List.singleton_append] at ih ⊢
                 rw [ih]

private theorem natural_power_of_two_word_machine_computes (k : ℕ) :
    naturalPowerOfTwoWordMachine.computes (unaryNatWord k) (natWord (2 ^ k)) := by
  have h := map_word_machine_computes (fun _ => [false]) [true] (unaryNatWord k)
  rw [zero_ticks_machine_word] at h
  have hWrap : batchEntryMachine.computes (List.replicate k false ++ [true]) (natWord (2 ^ k)) := by
    rw [← encode_nat_power_of_two]
    simpa only [natWord, batchEntryWord, List.append_assoc, List.singleton_append] using
      batch_entry_machine_computes (Computability.encodeNat (2 ^ k))
  exact compose_poly_machines_computes _ _ _ _ _ h hWrap

private noncomputable def inversePowerOfTwoWordMachine : PolyMachine :=
  composePolyMachines naturalPowerOfTwoWordMachine (addWordPrefixMachine (intWord 1))

private theorem inverse_power_of_two_word_machine_computes (k : ℕ) :
    inversePowerOfTwoWordMachine.computes (unaryNatWord k) (ratWord (1 / (2 : ℚ) ^ k)) := by
  have hRat : (1 : ℚ) / (2 : ℚ) ^ k = mkRat 1 (2 ^ k) := by
    rw [Rat.mkRat_eq_div, Nat.cast_pow]
    rfl
  have hWord : ratWord (1 / (2 : ℚ) ^ k) = intWord 1 ++ natWord (2 ^ k) := by
    rw [hRat, ratWord, Rat.num_mkRat, Rat.den_mkRat]
    simp
  rw [hWord]
  exact compose_poly_machines_computes _ _ _ _ _ (natural_power_of_two_word_machine_computes k)
    (add_word_prefix_machine_computes (intWord 1) (natWord (2 ^ k)))

private noncomputable def outerBoxRadiusWordMachine : PolyMachine :=
  let bytes := composePolyMachines dropHeadMachine (mapWordMachine (fun _ => [false]) [true])
  let digits := composePolyMachines bytes (addWordPrefixMachine [true])
  let nat := composePolyMachines digits batchEntryMachine
  concatenateOutputsMachine (composePolyMachines nat (addWordPrefixMachine [false]))
    (mapWordMachine (fun _ => []) (natWord 1))

private theorem outer_box_radius_word_machine_computes (k : ℕ) :
    outerBoxRadiusWordMachine.computes (unaryNatWord (k + 1)) (ratWord (((2 : ℕ) ^ (k + 1) + 1 : ℕ) : ℚ)) := by
  let input := unaryNatWord (k + 1)
  have hTail : dropHeadMachine.computes input (unaryNatWord k) := drop_head_machine_computes input
  have hBits := map_word_machine_computes (fun _ => [false]) [true] (unaryNatWord k)
  rw [zero_ticks_machine_word] at hBits
  have hDigits := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hTail hBits)
    (add_word_prefix_machine_computes [true] (List.replicate k false ++ [true]))
  have hWrap : batchEntryMachine.computes (true :: (List.replicate k false ++ [true]))
      (natWord ((2 : ℕ) ^ (k + 1) + 1)) := by
    rw [← encode_nat_succ_power_plus_one]
    simpa only [natWord, batchEntryWord, List.append_assoc, List.singleton_append] using
      batch_entry_machine_computes (Computability.encodeNat ((2 : ℕ) ^ (k + 1) + 1))
  have hNat := compose_poly_machines_computes _ _ _ _ _ hDigits hWrap
  have hSign := compose_poly_machines_computes _ _ _ _ _ hNat
    (add_word_prefix_machine_computes [false] (natWord ((2 : ℕ) ^ (k + 1) + 1)))
  have h := concatenate_outputs_machine_computes hSign (constant_word_machine_computes input (natWord 1))
  simpa only [outerBoxRadiusWordMachine, ratWord, intWord, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast,
    Int.natCast_nonneg, not_lt_of_ge, decide_false, List.singleton_append, List.cons_append, List.nil_append] using h

private noncomputable def lpPrecisionTicksMachine : PolyMachine :=
  let base := unaryLengthMachine
  let square := unaryProductMachine base base
  let cube := unaryProductMachine square base
  unarySumMachine (unaryProductMachine (mapWordMachine (fun _ => []) (unaryNatWord 2)) cube)
    (unaryProductMachine (mapWordMachine (fun _ => []) (unaryNatWord 6)) square)

private theorem lp_precision_ticks_machine_computes (w : Word) :
    lpPrecisionTicksMachine.computes w (unaryNatWord (listedLPPrecision w.length)) := by
  have hBase := unary_length_machine_computes w
  have hSquare := unary_product_machine_computes hBase hBase
  have hCube := unary_product_machine_computes hSquare hBase
  have h := unary_sum_machine_computes
    (unary_product_machine_computes (constant_word_machine_computes w (unaryNatWord 2)) hCube)
    (unary_product_machine_computes (constant_word_machine_computes w (unaryNatWord 6)) hSquare)
  simpa only [lpPrecisionTicksMachine, listedLPPrecision, pow_succ, pow_zero, one_mul] using h

private noncomputable def gapExponentTicksMachine : PolyMachine :=
  let scaledLength := unaryProductMachine (mapWordMachine (fun _ => []) (unaryNatWord 4)) unaryLengthMachine
  let subtotal := unarySumMachine scaledLength lpPrecisionTicksMachine
  let bound := unarySumMachine subtotal (mapWordMachine (fun _ => []) (unaryNatWord 8))
  composePolyMachines bound lpPrecisionTicksMachine

private theorem gap_exponent_ticks_machine_computes (w : Word) :
    gapExponentTicksMachine.computes w (unaryNatWord (feasibilityGapExponent w.length)) := by
  let L := w.length
  have hScaled := unary_product_machine_computes (constant_word_machine_computes w (unaryNatWord 4))
    (unary_length_machine_computes w)
  have hBound := unary_sum_machine_computes (unary_sum_machine_computes hScaled (lp_precision_ticks_machine_computes w))
    (constant_word_machine_computes w (unaryNatWord 8))
  have hPrec := lp_precision_ticks_machine_computes (unaryNatWord (4 * L + listedLPPrecision L + 8))
  simp only [unaryNatWord, List.length_replicate] at hPrec
  exact compose_poly_machines_computes _ _ _ _ _ hBound hPrec

private def robustFeasibilityInputWord (lp : ListedRationalLP) : Word :=
  let w := listedLPWord lp
  let L := w.length
  slackContextWord w (slackContextWord (ratWord ((feasibilityBoxRadius L : ℚ) + 1))
    (slackContextWord (ratWord (feasibilityTolerance L)) (ratWord (feasibilityInnerRadius L lp.1.length))))

private noncomputable def robustFeasibilityParametersMachine : PolyMachine :=
  let toleranceExponent := unarySumMachine gapExponentTicksMachine (mapWordMachine (fun _ => []) (unaryNatWord 2))
  let n := composePolyMachines listedLPFieldsMachine keepFrameContextMachine
  let innerExponent := unarySumMachine (unarySumMachine toleranceExponent unaryLengthMachine) n
  let output := pairOutputMachine (composePolyMachines lpPrecisionTicksMachine outerBoxRadiusWordMachine)
    (pairOutputMachine (composePolyMachines toleranceExponent inversePowerOfTwoWordMachine)
      (composePolyMachines innerExponent inversePowerOfTwoWordMachine))
  framePolyMachine output false

/-- Compute the exact rational geometric parameters and retain the original LP. -/
private theorem robust_feasibility_parameters_machine_computes (lp : ListedRationalLP) :
    robustFeasibilityParametersMachine.computes (listedLPWord lp) (robustFeasibilityInputWord lp) := by
  let w := listedLPWord lp
  let L := w.length
  let P := listedLPPrecision L
  have hL : 0 < L := by
    simp only [L, w, listedLPWord, List.length_append, nat_word_length]
    omega
  have hPrec : 0 < P := by dsimp [P, listedLPPrecision]; positivity
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hPrec.ne'
  have hPow := outer_box_radius_word_machine_computes k
  have hBox : (feasibilityBoxRadius L : ℚ) + 1 = (((2 : ℕ) ^ (k + 1) + 1 : ℕ) : ℚ) := by
    change ((2 ^ P : ℕ) : ℚ) + 1 = _
    rw [hk, Nat.cast_add, Nat.cast_one]
  have hk' : P = k + 1 := hk
  rw [← hBox, ← hk'] at hPow
  have hOuter := compose_poly_machines_computes _ _ _ _ _ (lp_precision_ticks_machine_computes w) hPow
  have hToleranceExp := unary_sum_machine_computes (gap_exponent_ticks_machine_computes w)
    (constant_word_machine_computes w (unaryNatWord 2))
  have hTolerance := compose_poly_machines_computes _ _ _ _ _ hToleranceExp
    (inverse_power_of_two_word_machine_computes (feasibilityGapExponent L + 2))
  rw [← feasibility_tolerance_as_power] at hTolerance
  have hN := compose_poly_machines_computes _ _ _ _ _ (listed_lp_fields_machine_computes lp)
    (keep_frame_context_machine_computes (unaryNatWord lp.1.length)
      (slackContextWord (unaryNatWord lp.2.length) ((listedLPRecords lp).flatMap ratWord)))
  have hInnerExp := unary_sum_machine_computes (unary_sum_machine_computes hToleranceExp (unary_length_machine_computes w)) hN
  have hInner := compose_poly_machines_computes _ _ _ _ _ hInnerExp
    (inverse_power_of_two_word_machine_computes (feasibilityGapExponent L + 2 + L + lp.1.length))
  exact frame_machine_retains_input _ _ _ (pair_output_machine_computes _ _ _ _ _ hOuter
    (pair_output_machine_computes _ _ _ _ _ hTolerance hInner))

private def DecidesRobustListedLPFeasibility (check : PolyMachine) : Prop :=
  ∀ lp, ∀ hr : ListedLPRectangular lp, ListedLPBounded lp →
    ∃ answer : Bool, check.computes (robustFeasibilityInputWord lp) [answer] ∧
      (answer = true ↔ (robustLPRegion (listedLPCoefficients lp hr) (listedLPRhs lp) (listedLPWord lp).length).Nonempty)

/-- A checker for the full-dimensional relaxation suffices for exact
feasibility, with the original input wire format and polynomial time bound. -/
private theorem bounded_lp_feasibility_from_robust_checker (check : PolyMachine) (hCheck : DecidesRobustListedLPFeasibility check) :
    DecidesBoundedListedLPFeasibility (composePolyMachines robustFeasibilityParametersMachine check) := by
  intro lp hr hb
  obtain ⟨answer, hRun, hAnswer⟩ := hCheck lp hr hb
  refine ⟨answer, hAnswer.trans (bounded_listed_lp_feasible_iff_robust_nonempty lp hr hb).symm, ?_⟩
  exact compose_poly_machines_computes _ _ _ _ _ (robust_feasibility_parameters_machine_computes lp) hRun

end BoundedWeights.ExactLP
