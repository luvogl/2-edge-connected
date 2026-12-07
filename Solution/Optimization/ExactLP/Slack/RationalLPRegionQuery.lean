module

public import Solution.Optimization.ExactLP.Slack.BoundedLPRobustFeasibility
import all Solution.Optimization.ExactLP.Slack.BoundedLPRobustFeasibility
import Solution.Optimization.ExactLP.Imports

/-! # Rational center queries for the relaxed feasibility region -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open scoped Matrix

private inductive LPRegionQuery (n : ℕ) where
  | inside
  | empty
  | cut (normal : Fin n → ℚ)

private def rationalLPRegionQuery {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (L : ℕ) (x : Fin n → ℚ) : LPRegionQuery n :=
  match (List.finRange n).find? (fun j => decide ((feasibilityBoxRadius L : ℚ) + 1 < |x j|)) with
  | some j => .cut (Pi.single j (if 0 ≤ x j then 1 else -1))
  | none =>
    match (List.finRange m).find? (fun i => decide (feasibilityTolerance L + A i ⬝ᵥ x < b i)) with
    | none => .inside
    | some i => if A i = 0 then .empty else .cut (-A i)

private theorem rational_lp_region_query_correct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (L : ℕ) (x : Fin n → ℚ) :
    let region := robustLPRegion A b L
    let xr := fun j => (x j : ℝ)
    match rationalLPRegionQuery A b L x with
    | .inside => xr ∈ region
    | .empty => region = ∅
    | .cut g => g ≠ 0 ∧ ∀ y ∈ region, realRowDot g y ≤ realRowDot g xr := by
  dsimp only
  unfold rationalLPRegionQuery
  cases hBox : (List.finRange n).find? (fun j => decide ((feasibilityBoxRadius L : ℚ) + 1 < |x j|)) with
  | some j =>
    have hOut : (feasibilityBoxRadius L : ℚ) + 1 < |x j| :=
      of_decide_eq_true (List.find?_some
        (p := fun j => decide ((feasibilityBoxRadius L : ℚ) + 1 < |x j|)) hBox)
    have hOutR : (feasibilityBoxRadius L : ℝ) + 1 < |(x j : ℝ)| := by exact_mod_cast hOut
    have hSingle (s : ℚ) (hs : s ≠ 0) : (Pi.single j s : Fin n → ℚ) ≠ 0 := by
      intro h
      apply hs
      simpa only [Pi.single_eq_same, Pi.zero_apply] using congrFun h j
    by_cases hSign : 0 ≤ x j
    · simp only [ite_eq_left hSign]
      refine ⟨hSingle 1 one_ne_zero, fun y hy => ?_⟩
      have hSignR : 0 ≤ (x j : ℝ) := by exact_mod_cast hSign
      rw [abs_of_nonneg hSignR] at hOutR
      simp only [real_row_dot_single, Rat.cast_one, one_mul]
      exact ((le_abs_self (y j)).trans (hy.1 j)).trans hOutR.le
    · simp only [ite_eq_right hSign]
      refine ⟨hSingle (-1) (neg_ne_zero.mpr one_ne_zero), fun y hy => ?_⟩
      have hSignR : (x j : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hSign
      rw [abs_of_neg hSignR] at hOutR
      simp only [real_row_dot_single, Rat.cast_neg, Rat.cast_one, neg_one_mul]
      exact ((neg_le_abs (y j)).trans (hy.1 j)).trans hOutR.le
  | none =>
    cases hRows : (List.finRange m).find? (fun i => decide (feasibilityTolerance L + A i ⬝ᵥ x < b i)) with
    | none =>
      constructor
      · intro j
        have h := List.find?_eq_none.mp hBox j (List.mem_finRange j)
        have hLe := le_of_not_gt (fun hOut => h (decide_eq_true hOut))
        change |(x j : ℝ)| ≤ (feasibilityBoxRadius L : ℝ) + 1
        exact_mod_cast hLe
      · intro i
        have h := List.find?_eq_none.mp hRows i (List.mem_finRange i)
        have hLe := le_of_not_gt (fun hOut => h (decide_eq_true hOut))
        rw [cast_dotProduct_real]
        exact_mod_cast hLe
    | some i =>
      have hOut : feasibilityTolerance L + A i ⬝ᵥ x < b i :=
        of_decide_eq_true (List.find?_some (p := fun i => decide (feasibilityTolerance L + A i ⬝ᵥ x < b i)) hRows)
      have hOutR : (feasibilityTolerance L : ℝ) + realRowDot (A i) (fun j => (x j : ℝ)) < (b i : ℝ) := by
        rw [cast_dotProduct_real]
        exact_mod_cast hOut
      by_cases hZero : A i = 0
      · simp only [ite_eq_left hZero]
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro y hy
        have hRow := hy.2 i
        simp only [hZero, realRowDot, Pi.zero_apply, Rat.cast_zero,
          show (fun _ : Fin n => (0 : ℝ)) = 0 from rfl, zero_dotProduct, add_zero] at hOutR hRow
        exact hOutR.not_ge hRow
      · simp only [ite_eq_right hZero]
        refine ⟨neg_ne_zero.mpr hZero, fun y hy => ?_⟩
        rw [real_row_dot_negated, real_row_dot_negated]
        linarith [hy.2 i]

end BoundedWeights.ExactLP
