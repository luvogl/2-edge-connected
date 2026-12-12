module

public import Solution.Optimization.ExactLP.Slack.RationalIntervalRecovery
import all Solution.Optimization.ExactLP.Slack.RationalIntervalRecovery
import Solution.Optimization.ExactLP.Imports

/-! # Exact rational reconstruction for the objective bracket -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def IntervalFraction.ofRat (q : ℚ) : IntervalFraction := ⟨q.num.natAbs, q.den⟩

private theorem interval_fraction_of_rat_value (q : ℚ) (hq : 0 ≤ q) :
    (IntervalFraction.ofRat q).value = q := by
  have hNum : ((q.num.natAbs : ℕ) : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)
  have hCast : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) hNum
  change (q.num.natAbs : ℚ) / (q.den : ℚ) = q
  rw [hCast, Rat.num_div_den]

private theorem interval_fraction_reduced_components (q : IntervalFraction) (hq : 0 < q.den)
    (hReduced : q.num.Coprime q.den) : q.value.num.natAbs = q.num ∧ q.value.den = q.den := by
  have hPos : 0 < (q.den : ℤ) := by exact_mod_cast hq
  have hGcd : Nat.Coprime (q.num : ℤ).natAbs (q.den : ℤ).natAbs := by simpa only [Int.natAbs_natCast] using hReduced
  have hValue : q.value = ((q.num : ℤ) : ℚ) / ((q.den : ℤ) : ℚ) := by
    simp only [IntervalFraction.value, Int.cast_natCast]
  constructor
  · rw [hValue, Rat.num_div_eq_of_coprime hPos hGcd, Int.natAbs_natCast]
  · have hd := Rat.den_div_eq_of_coprime hPos hGcd
    rw [← hValue] at hd
    exact_mod_cast hd

private theorem nonnegative_interval_recovery_exact (lo hi t : ℚ) (bound : ℕ)
    (hNonnegative : 0 ≤ lo) (hLo : lo ≤ t) (hHi : t ≤ hi) (hBound : t.den ≤ bound)
    (hUnique : ∀ q : ℚ, q.den ≤ bound → lo ≤ q → q ≤ hi → q = t) :
    ∃ steps result, steps ≤ (IntervalFraction.ofRat lo).descentBudget + (IntervalFraction.ofRat hi).descentBudget + 1 ∧
      IntervalFractionTrace (.ofRat lo) (.ofRat hi) steps result ∧
      result.num = t.num.natAbs ∧ result.den = t.den := by
  let a := IntervalFraction.ofRat lo
  let b := IntervalFraction.ofRat hi
  let x := IntervalFraction.ofRat t
  have hA : a.value = lo := interval_fraction_of_rat_value lo hNonnegative
  have hX : x.value = t := interval_fraction_of_rat_value t (hNonnegative.trans hLo)
  have hB : b.value = hi := interval_fraction_of_rat_value hi (hNonnegative.trans (hLo.trans hHi))
  have hOrder : a.value ≤ b.value := by rw [hA, hB]; exact hLo.trans hHi
  obtain ⟨steps, result, hLength, hTrace, hCorrect⟩ := interval_fraction_recovery a b lo.pos hi.pos hOrder
  have hLower : a.value ≤ x.value := by rwa [hA, hX]
  have hUpper : x.value ≤ b.value := by rwa [hX, hB]
  obtain ⟨_, hDen⟩ := hCorrect.minimal x t.pos hLower hUpper
  obtain ⟨hNumEq, hDenEq⟩ := interval_fraction_reduced_components result hCorrect.positive hCorrect.reduced
  have hLoResult : lo ≤ result.value := hA ▸ hCorrect.lower
  have hHiResult : result.value ≤ hi := hB ▸ hCorrect.upper
  have hDenResult : result.value.den ≤ bound := by rw [hDenEq]; exact hDen.trans hBound
  have hExact := hUnique result.value hDenResult hLoResult hHiResult
  rw [hExact] at hNumEq hDenEq
  exact ⟨steps, result, hLength, hTrace, hNumEq.symm, hDenEq.symm⟩

private inductive SignedIntervalFractionTrace (lo hi : ℚ) : Bool → ℕ → IntervalFraction → Prop
  | nonnegative {steps : ℕ} {result : IntervalFraction} (hLo : 0 ≤ lo)
      (trace : IntervalFractionTrace (.ofRat lo) (.ofRat hi) steps result) :
      SignedIntervalFractionTrace lo hi false steps result
  | negative {steps : ℕ} {result : IntervalFraction} (hHi : hi < 0)
      (trace : IntervalFractionTrace (.ofRat (-hi)) (.ofRat (-lo)) steps result) :
      SignedIntervalFractionTrace lo hi true steps result
  | zero (hLo : lo < 0) (hHi : 0 ≤ hi) : SignedIntervalFractionTrace lo hi false 0 ⟨0, 1⟩

private def intervalTraceBudget (lo hi : ℚ) : ℕ :=
  lo.num.natAbs.size + lo.den.size + hi.num.natAbs.size + hi.den.size + 3

private theorem interval_fraction_descent_budget_le (q : ℚ) :
    (IntervalFraction.ofRat q).descentBudget ≤ q.num.natAbs.size + q.den.size + 1 := by
  change q.num.natAbs.size + q.den.size + (if q.num.natAbs < q.den then 1 else 0) ≤ _
  split <;> omega

/-- A short rational in the bracket is recovered with its canonical sign,
numerator magnitude, and denominator, including at zero. -/
private theorem signed_interval_recovery_exact (lo hi t : ℚ) (bound : ℕ)
    (hLo : lo ≤ t) (hHi : t ≤ hi) (hBound : t.den ≤ bound)
    (hUnique : ∀ q : ℚ, q.den ≤ bound → lo ≤ q → q ≤ hi → q = t) :
    ∃ sign steps result, steps ≤ intervalTraceBudget lo hi ∧
      SignedIntervalFractionTrace lo hi sign steps result ∧
      sign = decide (t < 0) ∧ result.num = t.num.natAbs ∧ result.den = t.den := by
  by_cases hA : 0 ≤ lo
  · obtain ⟨steps, result, hSteps, hTrace, hNum, hDen⟩ :=
      nonnegative_interval_recovery_exact lo hi t bound hA hLo hHi hBound hUnique
    have hSizeLo := interval_fraction_descent_budget_le lo
    have hSizeHi := interval_fraction_descent_budget_le hi
    exact ⟨false, steps, result, by unfold intervalTraceBudget; omega, .nonnegative hA hTrace,
      (decide_eq_false (not_lt_of_ge (hA.trans hLo))).symm, hNum, hDen⟩
  · by_cases hB : hi < 0
    · have hReflected (q : ℚ) (hDen : q.den ≤ bound) (hA' : -hi ≤ q) (hB' : q ≤ -lo) : q = -t := by
        have hNeg := hUnique (-q) (by rwa [Rat.den_neg_eq_den])
          (by simpa only [neg_neg] using neg_le_neg hB')
          (by simpa only [neg_neg] using neg_le_neg hA')
        exact neg_eq_iff_eq_neg.mp hNeg
      obtain ⟨steps, result, hSteps, hTrace, hNum, hDen⟩ :=
        nonnegative_interval_recovery_exact (-hi) (-lo) (-t) bound (neg_nonneg.mpr hB.le) (neg_le_neg hHi) (neg_le_neg hLo)
          (by rwa [Rat.den_neg_eq_den]) hReflected
      have hSizeLo := interval_fraction_descent_budget_le (-lo)
      have hSizeHi := interval_fraction_descent_budget_le (-hi)
      simp only [Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den, Int.natAbs_neg] at hNum hDen hSizeLo hSizeHi
      exact ⟨true, steps, result, by unfold intervalTraceBudget; omega, .negative hB hTrace,
        (decide_eq_true (hHi.trans_lt hB)).symm, hNum, hDen⟩
    · have hZero : (0 : ℚ) = t := hUnique 0 (show (0 : ℚ).den ≤ bound from t.pos.trans_le hBound)
        (le_of_lt (lt_of_not_ge hA)) (le_of_not_gt hB)
      rw [← hZero]
      exact ⟨false, 0, ⟨0, 1⟩, Nat.zero_le _, .zero (lt_of_not_ge hA) (le_of_not_gt hB), rfl, rfl, rfl⟩

/-- The interval produced by the encoded objective search supplies the
hypotheses for exact reconstruction of its optimal value. -/
private theorem lp_objective_bracket_reconstruction (lp : ListedRationalLP)
    (hr : ListedLPRectangular lp) (hb : ListedLPBounded lp) (hf : ∃ values, ListedLPFeasible lp values) :
    ∃ (optimum : List ℚ) (lo hi : ℚ) (sign : Bool) (steps : ℕ) (result : IntervalFraction),
      ListedLPOptimal lp optimum ∧ lpObjectiveBracketMachine.computes (listedLPWord lp) (slackContextWord (ratWord lo) (ratWord hi)) ∧
      steps ≤ intervalTraceBudget lo hi ∧ SignedIntervalFractionTrace lo hi sign steps result ∧
      let t := listedDot lp.1 optimum
      sign = decide (t < 0) ∧ result.num = t.num.natAbs ∧ result.den = t.den := by
  obtain ⟨optimum, lo, hi, hOpt, hBracket, hBound, hLo, hHi, _, hUnique⟩ :=
    lp_objective_bracket_machine_computes lp hr hb hf
  obtain ⟨sign, steps, result, hSteps, hTrace, hSign, hNum, hDen⟩ :=
    signed_interval_recovery_exact lo hi (listedDot lp.1 optimum) (2 ^ objectivePrecision lp) hLo hHi.le hBound hUnique
  exact ⟨optimum, lo, hi, sign, steps, result, hOpt, hBracket, hSteps, hTrace, hSign, hNum, hDen⟩

end BoundedWeights.ExactLP
