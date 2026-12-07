module

public import Solution.Optimization.ExactLP.Slack.LPObjectiveGridSearch
import all Solution.Optimization.ExactLP.Slack.LPObjectiveGridSearch
import Solution.Optimization.ExactLP.Imports

/-! # Recovering a reduced nonnegative fraction from an interval -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private structure IntervalFraction where
  num : ℕ
  den : ℕ

private def IntervalFraction.value (q : IntervalFraction) : ℚ :=
  (q.num : ℚ) / (q.den : ℚ)

private def IntervalFraction.whole (q : IntervalFraction) : ℕ := q.num / q.den

private def IntervalFraction.remainder (q : IntervalFraction) : ℕ := q.num % q.den

private def IntervalFraction.invertRemainder (q : IntervalFraction) : IntervalFraction :=
  ⟨q.den, q.remainder⟩

private def IntervalFraction.prepend (k : ℕ) (q : IntervalFraction) : IntervalFraction :=
  ⟨k * q.num + q.den, q.num⟩

private def IntervalFraction.descentBudget (q : IntervalFraction) : ℕ :=
  q.num.size + q.den.size + if q.num < q.den then 1 else 0

private inductive IntervalFractionTrace : IntervalFraction → IntervalFraction → ℕ → IntervalFraction → Prop
  | leftInteger (lo hi : IntervalFraction) (h : lo.remainder = 0) :
    IntervalFractionTrace lo hi 1 ⟨lo.whole, 1⟩
  | nextInteger (lo hi : IntervalFraction) (h : lo.remainder ≠ 0) (hNext : lo.whole < hi.whole) :
    IntervalFractionTrace lo hi 1 ⟨lo.whole + 1, 1⟩
  | invert {lo hi : IntervalFraction} {steps : ℕ} {q : IntervalFraction}
      (hLo : lo.remainder ≠ 0) (hWhole : lo.whole = hi.whole)
      (tail : IntervalFractionTrace hi.invertRemainder lo.invertRemainder steps q) :
    IntervalFractionTrace lo hi (steps + 1) (q.prepend lo.whole)

private theorem interval_fraction_num_split (q : IntervalFraction) :
    q.num = q.whole * q.den + q.remainder := by
  simpa only [IntervalFraction.whole, IntervalFraction.remainder, Nat.mul_comm, Nat.add_comm] using
    (Nat.mod_add_div q.num q.den).symm

private theorem interval_fraction_value_split (q : IntervalFraction) (hd : 0 < q.den) :
    q.value = (q.whole : ℚ) + (q.remainder : ℚ) / (q.den : ℚ) := by
  have hCast : (q.num : ℚ) = (q.whole : ℚ) * (q.den : ℚ) + (q.remainder : ℚ) := by
    exact_mod_cast interval_fraction_num_split q
  have hDen : (q.den : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [IntervalFraction.value, hCast, add_div, mul_div_cancel_right₀ _ hDen]

private theorem interval_fraction_floor_bounds (q : IntervalFraction) :
    (q.whole : ℚ) ≤ q.value ∧ q.value < (q.whole : ℚ) + 1 := by
  have hFloor : ⌊q.value⌋ = (q.whole : ℤ) := by
    simp only [IntervalFraction.value, IntervalFraction.whole, Rat.floor_natCast_div_natCast, Int.ofNat_ediv_ofNat]
  have hLo : (⌊q.value⌋ : ℚ) ≤ q.value := Int.floor_le q.value
  have hHi : q.value < (⌊q.value⌋ : ℚ) + 1 := Int.lt_floor_add_one q.value
  simpa only [hFloor, Int.cast_natCast] using And.intro hLo hHi

private theorem interval_fraction_floor_eq_of_bounds (q : IntervalFraction) (k : ℕ)
    (hLo : (k : ℚ) ≤ q.value) (hHi : q.value < (k : ℚ) + 1) :
    q.whole = k := by
  have hQ := interval_fraction_floor_bounds q
  have hQ' : ⌊q.value⌋ = (q.whole : ℤ) := Int.floor_eq_iff.mpr (by exact_mod_cast hQ)
  have hK : ⌊q.value⌋ = (k : ℤ) := Int.floor_eq_iff.mpr (by exact_mod_cast And.intro hLo hHi)
  exact_mod_cast hQ'.symm.trans hK

private theorem interval_fraction_floor_mono (lo hi : IntervalFraction)
    (hOrder : lo.value ≤ hi.value) : lo.whole ≤ hi.whole := by
  have hLo := interval_fraction_floor_bounds lo
  have hHi := interval_fraction_floor_bounds hi
  by_contra! h
  have hStep : (hi.whole : ℚ) + 1 ≤ (lo.whole : ℚ) := by exact_mod_cast h
  exact (hHi.2.not_ge (hStep.trans (hLo.1.trans hOrder)))

private theorem interval_fraction_invert_value (q : IntervalFraction) (hd : 0 < q.den) (k : ℕ) (hk : q.whole = k) :
    q.invertRemainder.value = (q.value - (k : ℚ))⁻¹ := by
  rw [interval_fraction_value_split q hd, hk, add_sub_cancel_left]
  exact (inv_div _ _).symm

private theorem interval_fraction_prepend_value (q : IntervalFraction) (k : ℕ) (hn : 0 < q.num) :
    (q.prepend k).value = (k : ℚ) + q.value⁻¹ := by
  have hNum : (q.num : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [IntervalFraction.prepend, IntervalFraction.value, Nat.cast_add, Nat.cast_mul, add_div,
    mul_div_cancel_right₀ _ hNum, inv_div]

private theorem interval_fraction_whole_lt_value (q : IntervalFraction) (hd : 0 < q.den) (hr : 0 < q.remainder) :
    (q.whole : ℚ) < q.value := by
  rw [interval_fraction_value_split q hd]
  have h : 0 < (q.remainder : ℚ) / (q.den : ℚ) := by positivity
  linarith

private theorem interval_fraction_inverted_bounds (lo hi q : IntervalFraction)
    (hl : 0 < lo.den) (hh : 0 < hi.den) (hq : 0 < q.den)
    (hlR : 0 < lo.remainder) (hWhole : lo.whole = hi.whole)
    (hLo : lo.value ≤ q.value) (hHi : q.value ≤ hi.value) :
    q.whole = lo.whole ∧ 0 < q.remainder ∧
      hi.invertRemainder.value ≤ q.invertRemainder.value ∧ q.invertRemainder.value ≤ lo.invertRemainder.value := by
  let k := lo.whole
  have hLoFrac : (k : ℚ) < lo.value := interval_fraction_whole_lt_value lo hl hlR
  have hHiFrac : hi.value < (k : ℚ) + 1 := by
    rw [show k = hi.whole from hWhole]
    exact (interval_fraction_floor_bounds hi).2
  have hQFloor := interval_fraction_floor_eq_of_bounds q k (hLoFrac.le.trans hLo) (hHi.trans_lt hHiFrac)
  have hQPos : 0 < q.remainder := by
    by_contra! hz
    have hZero : q.remainder = 0 := by omega
    have he := interval_fraction_value_split q hq
    rw [hQFloor, hZero, Nat.cast_zero, zero_div, add_zero] at he
    exact (hLoFrac.trans_le hLo).ne' he
  have hPosLo : 0 < lo.value - (k : ℚ) := sub_pos.mpr hLoFrac
  have hPosQ : 0 < q.value - (k : ℚ) := sub_pos.mpr (hLoFrac.trans_le hLo)
  have hPosHi : 0 < hi.value - (k : ℚ) := sub_pos.mpr (hLoFrac.trans_le (hLo.trans hHi))
  refine ⟨hQFloor, hQPos, ?_, ?_⟩
  · rw [interval_fraction_invert_value hi hh k (show hi.whole = k from hWhole.symm),
      interval_fraction_invert_value q hq k hQFloor]
    exact (inv_le_inv₀ hPosHi hPosQ).mpr (sub_le_sub_right hHi _)
  · rw [interval_fraction_invert_value lo hl k rfl, interval_fraction_invert_value q hq k hQFloor]
    exact (inv_le_inv₀ hPosQ hPosLo).mpr (sub_le_sub_right hLo _)

private theorem interval_fraction_remainder_size_lt (a b : ℕ) (hb : 0 < b) (hba : b ≤ a) :
    (a % b).size < a.size := by
  have hQuot : 0 < a / b := Nat.div_pos hba hb
  have hMul : b ≤ b * (a / b) := Nat.le_mul_of_pos_right b hQuot
  have hRem := Nat.mod_lt a hb
  have ha : 2 * (a % b) < a := by have h := Nat.mod_add_div a b; omega
  have hSize := Nat.lt_size_self a
  cases he : a.size with
  | zero =>
    rw [he, pow_zero] at hSize
    omega
  | succ n =>
    rw [he, pow_succ] at hSize
    exact Nat.lt_succ_of_le (Nat.size_le.mpr (by omega : a % b < 2 ^ n))

private theorem interval_fraction_invert_budget_lt (q : IntervalFraction) (hd : 0 < q.den) :
    q.invertRemainder.descentBudget < q.descentBudget := by
  have hRem : q.remainder < q.den := Nat.mod_lt _ hd
  have hNew : ¬ q.invertRemainder.num < q.invertRemainder.den := not_lt_of_ge hRem.le
  rw [IntervalFraction.descentBudget, IntervalFraction.descentBudget, ite_eq_right hNew]
  change q.den.size + q.remainder.size + 0 < q.num.size + q.den.size + (if q.num < q.den then 1 else 0)
  by_cases hSmall : q.num < q.den
  · rw [ite_eq_left hSmall, show q.remainder = q.num from Nat.mod_eq_of_lt hSmall]
    omega
  · have hSize := interval_fraction_remainder_size_lt q.num q.den hd (Nat.le_of_not_lt hSmall)
    change q.remainder.size < q.num.size at hSize
    rw [ite_eq_right hSmall]
    omega

private structure IntervalFractionCorrect (lo hi result : IntervalFraction) : Prop where
  positive : 0 < result.den
  reduced : result.num.Coprime result.den
  lower : lo.value ≤ result.value
  upper : result.value ≤ hi.value
  minimal : ∀ q : IntervalFraction, 0 < q.den → lo.value ≤ q.value → q.value ≤ hi.value →
    result.num ≤ q.num ∧ result.den ≤ q.den

private theorem interval_integer_fraction_correct (lo hi : IntervalFraction) (k : ℕ)
    (hl : lo.value ≤ (k : ℚ)) (hh : (k : ℚ) ≤ hi.value)
    (hLower : ∀ q : IntervalFraction, 0 < q.den → lo.value ≤ q.value → k ≤ q.num) :
    IntervalFractionCorrect lo hi ⟨k, 1⟩ := by
  have hValue : (⟨k, 1⟩ : IntervalFraction).value = (k : ℚ) := by simp only [IntervalFraction.value, Nat.cast_one, div_one]
  exact ⟨Nat.zero_lt_one, Nat.coprime_one_right _, by rwa [hValue], by rwa [hValue],
    fun q hDen hLo _ => ⟨hLower q hDen hLo, hDen⟩⟩

private theorem interval_fraction_prepend_correct (lo hi q : IntervalFraction)
    (hl : 0 < lo.den) (hh : 0 < hi.den) (hlR : 0 < lo.remainder) (hhR : 0 < hi.remainder)
    (hWhole : lo.whole = hi.whole) (h : IntervalFractionCorrect hi.invertRemainder lo.invertRemainder q) :
    IntervalFractionCorrect lo hi (q.prepend lo.whole) := by
  let k := lo.whole
  have hL : 0 < lo.value - (k : ℚ) := sub_pos.mpr (interval_fraction_whole_lt_value lo hl hlR)
  have hH : 0 < hi.value - (k : ℚ) := by
    rw [show k = hi.whole from hWhole]
    exact sub_pos.mpr (interval_fraction_whole_lt_value hi hh hhR)
  have hLower : (hi.value - (k : ℚ))⁻¹ ≤ q.value := by
    simpa only [interval_fraction_invert_value hi hh k hWhole.symm] using h.lower
  have hUpper : q.value ≤ (lo.value - (k : ℚ))⁻¹ := by
    simpa only [interval_fraction_invert_value lo hl k rfl] using h.upper
  have hQ : 0 < q.value := (inv_pos.mpr hH).trans_le hLower
  have hNum : 0 < q.num := by
    have hNumQ := (div_pos_iff.mp hQ).resolve_right (by simp)
    exact_mod_cast hNumQ.1
  refine ⟨hNum, ?_, ?_, ?_, ?_⟩
  · change Nat.Coprime (k * q.num + q.den) q.num
    rw [Nat.add_comm]
    exact (Nat.coprime_add_mul_right_left _ _ _).mpr h.reduced.symm
  · rw [interval_fraction_prepend_value q k hNum]
    have he := (inv_le_inv₀ (inv_pos.mpr hL) hQ).mpr hUpper
    rw [inv_inv] at he
    linarith
  · rw [interval_fraction_prepend_value q k hNum]
    have he := (inv_le_inv₀ hQ (inv_pos.mpr hH)).mpr hLower
    rw [inv_inv] at he
    linarith
  · intro r hr hLo hHi
    obtain ⟨hFloor, hRem, hLow, hHigh⟩ := interval_fraction_inverted_bounds lo hi r hl hh hr hlR hWhole hLo hHi
    obtain ⟨hn, hd⟩ := h.minimal r.invertRemainder hRem hLow hHigh
    change k * q.num + q.den ≤ r.num ∧ q.num ≤ r.den
    refine ⟨(Nat.add_le_add (Nat.mul_le_mul_left k hn) hd).trans_eq ?_, hn⟩
    rw [interval_fraction_num_split r, hFloor]
    rfl

/-- Repeatedly strip the common integer part and invert the remaining
interval. The trace has length bounded by the bit lengths of the endpoints. -/
private theorem interval_fraction_recovery (lo hi : IntervalFraction) (hl : 0 < lo.den) (hh : 0 < hi.den)
    (hOrder : lo.value ≤ hi.value) :
    ∃ steps result, steps ≤ lo.descentBudget + hi.descentBudget + 1 ∧
      IntervalFractionTrace lo hi steps result ∧ IntervalFractionCorrect lo hi result := by
  let fuel := lo.descentBudget + hi.descentBudget
  have hAux (N : ℕ) (lo hi : IntervalFraction) (hl : 0 < lo.den) (hh : 0 < hi.den)
      (hOrder : lo.value ≤ hi.value) (hSize : lo.descentBudget + hi.descentBudget = N) :
      ∃ steps result, steps ≤ N + 1 ∧ IntervalFractionTrace lo hi steps result ∧ IntervalFractionCorrect lo hi result := by
    induction N using Nat.strong_induction_on generalizing lo hi with
    | ind N ih =>
      by_cases hZero : lo.remainder = 0
      · have hValue : lo.value = (lo.whole : ℚ) := by
          rw [interval_fraction_value_split lo hl, hZero, Nat.cast_zero, zero_div, add_zero]
        refine ⟨1, ⟨lo.whole, 1⟩, by omega, .leftInteger lo hi hZero, interval_integer_fraction_correct lo hi lo.whole
          hValue.le (hValue.symm.le.trans hOrder) ?_⟩
        intro q hq hLow
        have hDen : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast hq
        have hOne : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast hq
        rw [hValue, IntervalFraction.value, le_div_iff₀ hDen] at hLow
        exact_mod_cast (le_mul_of_one_le_right (Nat.cast_nonneg lo.whole) hOne).trans hLow
      · by_cases hNext : lo.whole < hi.whole
        · have hRight : (lo.whole : ℚ) + 1 ≤ (hi.whole : ℚ) := by exact_mod_cast hNext
          have hLo := (interval_fraction_floor_bounds lo).2
          have hHi := (interval_fraction_floor_bounds hi).1
          refine ⟨1, ⟨lo.whole + 1, 1⟩, by omega, .nextInteger lo hi hZero hNext, interval_integer_fraction_correct lo hi
            (lo.whole + 1) (by simpa only [Nat.cast_add, Nat.cast_one] using hLo.le)
            (by simpa only [Nat.cast_add, Nat.cast_one] using hRight.trans hHi) ?_⟩
          intro q hq hLow
          have hStrict := (interval_fraction_whole_lt_value lo hl (Nat.pos_of_ne_zero hZero)).trans_le hLow
          have hDen : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast hq
          have hOne : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast hq
          rw [IntervalFraction.value, lt_div_iff₀ hDen] at hStrict
          have hInt : lo.whole < q.num := by
            exact_mod_cast (le_mul_of_one_le_right (Nat.cast_nonneg lo.whole) hOne).trans_lt hStrict
          omega
        · have hWhole := (interval_fraction_floor_mono lo hi hOrder).antisymm (Nat.le_of_not_lt hNext)
          have hlR : 0 < lo.remainder := Nat.pos_of_ne_zero hZero
          obtain ⟨_, hhR, _, hInverted⟩ := interval_fraction_inverted_bounds lo hi hi hl hh hh hlR hWhole hOrder le_rfl
          have hDecreaseLo := interval_fraction_invert_budget_lt lo hl
          have hDecreaseHi := interval_fraction_invert_budget_lt hi hh
          obtain ⟨steps, q, hSteps, hTrace, hCorrect⟩ := ih
            (hi.invertRemainder.descentBudget + lo.invertRemainder.descentBudget) (by omega)
            hi.invertRemainder lo.invertRemainder hhR hlR hInverted rfl
          exact ⟨steps + 1, q.prepend lo.whole, by omega, .invert hZero hWhole hTrace,
            interval_fraction_prepend_correct lo hi q hl hh hlR hhR hWhole hCorrect⟩
  exact hAux fuel lo hi hl hh hOrder rfl

end BoundedWeights.ExactLP
