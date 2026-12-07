module

public import Solution.Optimization.ExactLP.Slack.RationalIntervalRecovery
import all Solution.Optimization.ExactLP.Slack.RationalIntervalRecovery
import Solution.Optimization.ExactLP.Imports

/-! # Bounds for the accumulated continued-fraction transformation -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private theorem interval_fraction_trace_unique {lo hi : IntervalFraction} {steps otherSteps : ℕ}
    {result other : IntervalFraction} (h : IntervalFractionTrace lo hi steps result)
    (hOther : IntervalFractionTrace lo hi otherSteps other) : result = other := by
  induction h generalizing otherSteps other with
  | leftInteger lo hi hz =>
    cases hOther with
    | leftInteger => rfl
    | nextInteger _ _ hn _ => exact (hn hz).elim
    | invert hn _ _ => exact (hn hz).elim
  | nextInteger lo hi hn hNext =>
    cases hOther with
    | leftInteger _ _ hz => exact (hn hz).elim
    | nextInteger => rfl
    | invert _ he _ => exact (hNext.ne he).elim
  | invert hn he tail ih =>
    cases hOther with
    | leftInteger _ _ hz => exact (hn hz).elim
    | nextInteger _ _ _ hNext => exact (hNext.ne he).elim
    | invert _ _ otherTail => rw [ih otherTail]

private theorem interval_fraction_trace_correct {lo hi result : IntervalFraction} {steps : ℕ}
    (h : IntervalFractionTrace lo hi steps result) (hl : 0 < lo.den) (hh : 0 < hi.den)
    (hOrder : lo.value ≤ hi.value) : IntervalFractionCorrect lo hi result := by
  obtain ⟨_, other, _, hOther, hCorrect⟩ := interval_fraction_recovery lo hi hl hh hOrder
  rwa [interval_fraction_trace_unique h hOther]

private theorem interval_fraction_value_pos_num (q : IntervalFraction) (h : 0 < q.value) : 0 < q.num := by
  by_contra! hn
  have hZero : q.num = 0 := Nat.eq_zero_of_le_zero hn
  simp only [IntervalFraction.value, hZero, Nat.cast_zero, zero_div, lt_irrefl] at h

private theorem interval_fraction_inverted_order (lo hi : IntervalFraction)
    (hl : 0 < lo.den) (hh : 0 < hi.den) (hlR : 0 < lo.remainder)
    (hWhole : lo.whole = hi.whole) (hOrder : lo.value ≤ hi.value) :
    0 < hi.remainder ∧ hi.invertRemainder.value ≤ lo.invertRemainder.value := by
  obtain ⟨_, hhR, _, hOrder'⟩ := interval_fraction_inverted_bounds lo hi hi hl hh hh hlR hWhole hOrder le_rfl
  exact ⟨hhR, hOrder'⟩

private def IntervalFraction.fits (q : IntervalFraction) (width : ℕ) : Prop :=
  q.num < 2 ^ width ∧ q.den < 2 ^ width

private theorem interval_fraction_inverted_fits (q : IntervalFraction) (width : ℕ) (hDen : 0 < q.den) (hFit : q.fits width) :
    q.invertRemainder.fits width :=
  ⟨hFit.2, (Nat.mod_lt q.num hDen).trans hFit.2⟩

private structure IntervalTransform where
  top : IntervalFraction
  bottom : IntervalFraction

private def IntervalTransform.identity : IntervalTransform := ⟨⟨1, 0⟩, ⟨0, 1⟩⟩

private def IntervalTransform.column (m : IntervalTransform) : IntervalFraction := ⟨m.top.num, m.bottom.num⟩

private def IntervalTransform.act (m : IntervalTransform) (q : IntervalFraction) : IntervalFraction :=
  ⟨m.top.num * q.num + m.top.den * q.den, m.bottom.num * q.num + m.bottom.den * q.den⟩

private def IntervalTransform.extend (m : IntervalTransform) (k : ℕ) : IntervalTransform :=
  ⟨m.top.prepend k, m.bottom.prepend k⟩

private def IntervalTransform.fits (m : IntervalTransform) (width : ℕ) : Prop :=
  m.top.fits width ∧ m.bottom.fits width

private theorem interval_transform_identity_act (q : IntervalFraction) :
    IntervalTransform.identity.act q = q := by
  cases q
  simp only [IntervalTransform.identity, IntervalTransform.act, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]

private theorem interval_transform_act_prepend (m : IntervalTransform) (q : IntervalFraction) (k : ℕ) :
    m.act (q.prepend k) = (m.extend k).act q := by
  simp only [IntervalTransform.act, IntervalFraction.prepend, IntervalTransform.extend]
  congr 1 <;> ring

private theorem interval_transform_act_integer (m : IntervalTransform) (k : ℕ) :
    m.act ⟨k, 1⟩ = (m.extend k).column := by
  simp only [IntervalTransform.act, IntervalTransform.column, IntervalTransform.extend, IntervalFraction.prepend, Nat.mul_one,
    Nat.mul_comm]

/-- A positive remaining pair bounds every coefficient of its accumulated
nonnegative transformation by the final pair. -/
private theorem interval_transform_fits_of_act (m : IntervalTransform) (q : IntervalFraction) (width : ℕ)
    (hn : 0 < q.num) (hd : 0 < q.den) (h : (m.act q).fits width) : m.fits width := by
  have hRow (r : IntervalFraction) (hr : r.num * q.num + r.den * q.den < 2 ^ width) : r.fits width := by
    constructor
    · exact (Nat.le_mul_of_pos_right r.num hn).trans_lt ((Nat.le_add_right _ _).trans_lt hr)
    · exact (Nat.le_mul_of_pos_right r.den hd).trans_lt ((Nat.le_add_left _ _).trans_lt hr)
  exact ⟨hRow m.top h.1, hRow m.bottom h.2⟩

private theorem interval_transform_fits_extend_integer (m : IntervalTransform) (k width : ℕ) (h : m.fits width)
    (hResult : (m.act ⟨k, 1⟩).fits width) : (m.extend k).fits width := by
  rw [interval_transform_act_integer] at hResult
  exact ⟨⟨hResult.1, h.1.1⟩, ⟨hResult.2, h.2.1⟩⟩

end BoundedWeights.ExactLP
