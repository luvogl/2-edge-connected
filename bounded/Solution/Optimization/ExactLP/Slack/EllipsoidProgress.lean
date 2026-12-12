module

public import Solution.Optimization.ExactLP.Slack.BoundedLPRobustFeasibility
public import Solution.Optimization.ExactLP.Slack.EllipsoidRoundedCut
import all Solution.Optimization.ExactLP.Slack.BoundedLPBitBounds
import all Solution.Optimization.ExactLP.Slack.BoundedLPFeasibilityGap
import all Solution.Optimization.ExactLP.Slack.BoundedLPRobustFeasibility
import all Solution.Optimization.ExactLP.Slack.EllipsoidRoundedCut
import Solution.Optimization.ExactLP.Imports
import Mathlib.Analysis.Matrix.Spectrum

/-! # A finite cut budget for robust LP feasibility -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset
open scoped Matrix

private def squaredEuclideanBall {n : ℕ} (c : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  {x | (x - c) ⬝ᵥ (x - c) ≤ r ^ 2}

private theorem containing_ball_direction_lower {n : ℕ} (c x v : Fin n → ℝ) (r : ℝ) (hr : 0 < r)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hDet : Q.det ≠ 0) (hSym : Qᵀ = Q)
    (hNonneg : ∀ u : Fin n → ℝ, 0 ≤ u ⬝ᵥ (Q *ᵥ u))
    (hContain : squaredEuclideanBall x r ⊆ shapeEllipsoid c Q)
    (hv : v ⬝ᵥ v = 1) : r ^ 2 ≤ v ⬝ᵥ (Q *ᵥ v) := by
  have hTest (s : ℝ) (hs : s ^ 2 = 1) :
      2 * ((s / r) * ((x - c) ⬝ᵥ v) + 1) - (v ⬝ᵥ (Q *ᵥ v)) / r ^ 2 ≤ 1 := by
    let x' := x + (s * r) • v
    have hOffset : x' - x = (s * r) • v := by
      dsimp only [x']; abel
    have hOffset' : x' - c = x - c + (s * r) • v := by
      dsimp only [x']; abel
    have hBall : x' ∈ squaredEuclideanBall x r := by
      change (x' - x) ⬝ᵥ (x' - x) ≤ r ^ 2
      rw [hOffset, smul_dotProduct, dotProduct_smul, hv, smul_eq_mul, smul_eq_mul,
        mul_one, ← pow_two, mul_pow, hs, one_mul]
    have hEllipsoid : (x' - c) ⬝ᵥ (Q⁻¹ *ᵥ (x' - c)) ≤ 1 := hContain hBall
    have hBound := (quadratic_inverse_dominates_linear_test Q hDet hSym hNonneg
      (x' - c) ((s / r) • v)).trans hEllipsoid
    simp only [hOffset', dotProduct_smul, add_dotProduct, smul_dotProduct, Matrix.mulVec_smul,
      smul_eq_mul, hv, mul_one] at hBound
    convert hBound using 1
    field_simp [hr.ne']
    linear_combination -2 * r ^ 2 * hs + (v ⬝ᵥ (Q *ᵥ v)) * hs
  have hp := hTest 1 (by norm_num)
  have hm := hTest (-1) (by norm_num)
  have hq : 1 ≤ (v ⬝ᵥ (Q *ᵥ v)) / r ^ 2 := by
    rw [neg_div] at hm
    linarith
  simpa only [one_mul] using (le_div_iff₀ (pow_pos hr 2)).mp hq

/-- A containing ellipsoid has determinant at least that of the contained ball,
even when their centers differ. -/
private theorem det_lower_of_containing_ball {n : ℕ} (c x : Fin n → ℝ) (r : ℝ) (hr : 0 < r)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hDet : Q.det ≠ 0) (hSym : Qᵀ = Q)
    (hNonneg : ∀ u : Fin n → ℝ, 0 ≤ u ⬝ᵥ (Q *ᵥ u))
    (hContain : squaredEuclideanBall x r ⊆ shapeEllipsoid c Q) :
    r ^ (2 * n) ≤ Q.det := by
  have hHermitian : Q.IsHermitian := by
    change Qᴴ = Q
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hSym]
  have hEigen (i : Fin n) : r ^ 2 ≤ hHermitian.eigenvalues i := by
    let e := hHermitian.eigenvectorBasis i
    let v : Fin n → ℝ := ⇑e
    have hv : v ⬝ᵥ v = 1 := by
      change e.ofLp ⬝ᵥ star e.ofLp = 1
      rw [← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
      change ‖e‖ ^ 2 = 1
      rw [hHermitian.eigenvectorBasis.norm_eq_one, one_pow]
    have hVal : hHermitian.eigenvalues i = v ⬝ᵥ (Q *ᵥ v) := by
      have h := hHermitian.eigenvalues_eq i
      simpa only [RCLike.re_to_real, star_trivial, v, e] using h
    rw [hVal]
    exact containing_ball_direction_lower c x v r hr Q hDet hSym hNonneg hContain hv
  rw [hHermitian.det_eq_prod_eigenvalues, pow_mul]
  calc
    _ = ∏ _ : Fin n, r ^ 2 := by rw [prod_const, card_univ, Fintype.card_fin]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun i _ => hEigen i)

/-- The per-step contraction of a rounded cut, expressed as a function of the count. -/
private theorem determinant_after_cuts (n k : ℕ) (D : ℕ → ℝ)
    (hStep : ∀ j < k, D (j + 1) ≤ Real.exp (-(1 : ℝ) / (2 * ((n : ℝ) + 1))) * D j) :
    D k ≤ Real.exp (-(k : ℝ) / (2 * ((n : ℝ) + 1))) * D 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      let a : ℝ := 2 * ((n : ℝ) + 1)
      calc
        D (k + 1) ≤ Real.exp (-1 / a) * D k := hStep k k.lt_succ_self
        _ ≤ Real.exp (-1 / a) * (Real.exp (-(k : ℝ) / a) * D 0) :=
          mul_le_mul_of_nonneg_left (ih (fun j hj => hStep j (hj.trans k.lt_succ_self))) (Real.exp_nonneg _)
        _ = _ := by
          rw [← mul_assoc, ← Real.exp_add, ← add_div, Nat.cast_succ, neg_add_rev]

private def ellipsoidCutCount (n outerExponent innerExponent : ℕ) : ℕ :=
  4 * n * (n + 1) * (outerExponent + innerExponent + 1)

private theorem det_lt_inner_ball_after_cut_count (n outerExponent innerExponent : ℕ) (hn : 0 < n)
    (D : ℕ → ℝ) (hStart : D 0 ≤ ((2 : ℝ) ^ outerExponent) ^ (2 * n))
    (hStep : ∀ j < ellipsoidCutCount n outerExponent innerExponent,
      D (j + 1) ≤ Real.exp (-(1 : ℝ) / (2 * ((n : ℝ) + 1))) * D j) :
    D (ellipsoidCutCount n outerExponent innerExponent) <
      (((2 : ℝ) ^ innerExponent)⁻¹) ^ (2 * n) := by
  let k := ellipsoidCutCount n outerExponent innerExponent
  let a : ℝ := 2 * ((n : ℝ) + 1)
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hBudget : (k : ℝ) / a = 2 * (n : ℝ) * ((outerExponent : ℝ) + innerExponent + 1) := by
    simp only [k, ellipsoidCutCount, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, a]
    field_simp
    ring
  have hPower (d : ℕ) : ((2 : ℝ) ^ d) ^ (2 * n) =
      Real.exp (2 * (n : ℝ) * d * Real.log 2) := by
    calc
      _ = (Real.exp (Real.log 2)) ^ (d * (2 * n)) := by
        rw [Real.exp_log (by norm_num : 0 < (2 : ℝ)), ← pow_mul]
      _ = _ := by
        rw [← Real.exp_nat_mul]
        push_cast
        congr 1
        ring
  have hInner :
      (((2 : ℝ) ^ innerExponent)⁻¹) ^ (2 * n) =
        Real.exp (-(2 * (n : ℝ) * innerExponent * Real.log 2)) := by
    rw [inv_pow, hPower, ← Real.exp_neg]
  have hLog : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
  have hSum := mul_le_mul_of_nonneg_left hLog
      (show 0 ≤ 2 * (n : ℝ) * ((outerExponent : ℝ) + innerExponent) by positivity)
  calc
    D k ≤ Real.exp (-(k : ℝ) / a) * D 0 := determinant_after_cuts n k D hStep
    _ ≤ Real.exp (-(k : ℝ) / a) * (((2 : ℝ) ^ outerExponent) ^ (2 * n)) :=
      mul_le_mul_of_nonneg_left hStart (Real.exp_nonneg _)
    _ < _ := by
      rw [hPower, hInner, ← Real.exp_add, Real.exp_lt_exp, neg_div, hBudget]
      nlinarith only [hSum, hN]

private def lpEllipsoidOuterExponent (L n : ℕ) : ℕ := listedLPPrecision L + n + 1

private def lpEllipsoidInnerExponent (L n : ℕ) : ℕ := feasibilityGapExponent L + 2 + L + n

private def lpEllipsoidCutCount (L n : ℕ) : ℕ :=
  ellipsoidCutCount n (lpEllipsoidOuterExponent L n) (lpEllipsoidInnerExponent L n)

private def initialLPEllipsoidShape {K : Type*} [Field K] (L n : ℕ) : Matrix (Fin n) (Fin n) K :=
  ((2 : K) ^ lpEllipsoidOuterExponent L n) ^ 2 • 1

private theorem initial_lp_shape_det (L n : ℕ) :
    (initialLPEllipsoidShape (K := ℝ) L n).det = ((2 : ℝ) ^ lpEllipsoidOuterExponent L n) ^ (2 * n) := by
  rw [initialLPEllipsoidShape, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← pow_mul]

private theorem real_inner_radius_eq_inverse_power (L n : ℕ) :
    (feasibilityInnerRadius L n : ℝ) = ((2 : ℝ) ^ lpEllipsoidInnerExponent L n)⁻¹ := by
  simp only [feasibilityInnerRadius, lpEllipsoidInnerExponent, one_div, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat]

private theorem robust_lp_initial_ellipsoid_contains {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (L : ℕ) :
    robustLPRegion A b L ⊆ shapeEllipsoid 0 (initialLPEllipsoidShape L n) := by
  let R := (2 : ℝ) ^ lpEllipsoidOuterExponent L n
  let B : Matrix (Fin n) (Fin n) ℝ := R • 1
  have hR : 0 < R := by dsimp only [R]; positivity
  have hDet : B.det ≠ 0 := by
    dsimp only [B]
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ hR.ne'
  have hShape : ellipsoidShape B = initialLPEllipsoidShape L n := by
    dsimp only [ellipsoidShape, B]
    rw [Matrix.transpose_smul, Matrix.transpose_one]
    change (R • (1 : Matrix (Fin n) (Fin n) ℝ)) * (R • 1) = R ^ 2 • 1
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, pow_two]
  rw [← hShape, ← factor_ellipsoid_eq_shape_ellipsoid 0 B hDet]
  intro y hy
  have hBox : (feasibilityBoxRadius L : ℝ) + 1 ≤ (2 : ℝ) ^ (listedLPPrecision L + 1) := by
    rw [feasibilityBoxRadius, Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_two]
    have hP : 1 ≤ (2 : ℝ) ^ listedLPPrecision L := one_le_pow₀ (by norm_num)
    exact add_le_add_right hP _
  have hN : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hN' : (n : ℝ) ≤ ((2 : ℝ) ^ n) ^ 2 := by
    have hP : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    exact hN.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hP) (show 0 ≤ (2 : ℝ) ^ n by positivity)])
  have hNorm : y ⬝ᵥ y ≤ R ^ 2 := by
    calc
      _ ≤ (n : ℝ) * ((feasibilityBoxRadius L : ℝ) + 1) ^ 2 := by
        simpa only [dotProduct, pow_two] using robust_lp_region_norm_sq_le A b L y hy
      _ ≤ ((2 : ℝ) ^ n) ^ 2 * ((2 : ℝ) ^ (listedLPPrecision L + 1)) ^ 2 :=
        mul_le_mul hN' (pow_le_pow_left₀ (by positivity) hBox 2) (sq_nonneg _) (by positivity)
      _ = R ^ 2 := by
        rw [← mul_pow, ← pow_add, show n + (listedLPPrecision L + 1) = lpEllipsoidOuterExponent L n by
          unfold lpEllipsoidOuterExponent
          omega]
  refine ⟨R⁻¹ • y, ?_, ?_⟩
  · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc, ← pow_two, inv_pow]
    rw [← div_eq_inv_mul, div_le_one (pow_pos hR 2)]
    exact hNorm
  · rw [zero_add]
    simp only [B, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

/-- If all cuts through the budget retained the relaxed feasible set, the
final determinant is too small for a feasible input. -/
private theorem robust_lp_infeasible_after_cut_count (lp : ListedRationalLP)
    (hRect : ListedLPRectangular lp) (hBounded : ListedLPBounded lp) (hn : 0 < lp.1.length)
    (center : ℕ → Fin lp.1.length → ℝ) (shape : ℕ → Matrix (Fin lp.1.length) (Fin lp.1.length) ℝ)
    (hCenter : center 0 = 0) (hShape : shape 0 = initialLPEllipsoidShape (listedLPWord lp).length lp.1.length)
    (hStep : ∀ k < lpEllipsoidCutCount (listedLPWord lp).length lp.1.length,
      robustLPRegion (listedLPCoefficients lp hRect) (listedLPRhs lp) (listedLPWord lp).length ∩
        shapeEllipsoid (center k) (shape k) ⊆ shapeEllipsoid (center (k + 1)) (shape (k + 1)) ∧
      (shape (k + 1)).det ≤ Real.exp (-(1 : ℝ) / (2 * ((lp.1.length : ℝ) + 1))) * (shape k).det)
    (hFinalDet : (shape (lpEllipsoidCutCount (listedLPWord lp).length lp.1.length)).det ≠ 0)
    (hFinalSym : (shape (lpEllipsoidCutCount (listedLPWord lp).length lp.1.length))ᵀ =
      shape (lpEllipsoidCutCount (listedLPWord lp).length lp.1.length))
    (hFinalNonneg : ∀ u : Fin lp.1.length → ℝ, 0 ≤ u ⬝ᵥ
      (shape (lpEllipsoidCutCount (listedLPWord lp).length lp.1.length) *ᵥ u)) :
    ¬ ∃ values, ListedLPFeasible lp values := by
  let L := (listedLPWord lp).length
  let n := lp.1.length
  let K := lpEllipsoidCutCount L n
  let region := robustLPRegion (listedLPCoefficients lp hRect) (listedLPRhs lp) L
  let E := fun k => shapeEllipsoid (center k) (shape k)
  have hContains (k : ℕ) (hk : k ≤ K) : region ⊆ E k := by
    induction k with
    | zero =>
        change region ⊆ shapeEllipsoid (center 0) (shape 0)
        rw [hCenter, hShape]
        exact robust_lp_initial_ellipsoid_contains _ _ _
    | succ k ih =>
        have hK : k < K := Nat.lt_of_succ_le hk
        exact fun y hy => (hStep k hK).1 ⟨hy, ih hK.le hy⟩
  intro hFeasible
  obtain ⟨x, hx⟩ := robust_listed_lp_region_has_ball lp hRect hBounded hFeasible
  let r : ℝ := (feasibilityInnerRadius L n : ℝ)
  have hr : 0 < r := by
    dsimp only [r]
    exact_mod_cast feasibility_inner_radius_pos L n
  have hBall : squaredEuclideanBall (fun j => (x j : ℝ)) r ⊆ region := by
    intro y hy
    apply hx
    change (y - fun j => (x j : ℝ)) ⬝ᵥ (y - fun j => (x j : ℝ)) ≤ r ^ 2 at hy
    simpa only [dotProduct, Pi.sub_apply, pow_two] using hy
  have hLower := det_lower_of_containing_ball (center K) (fun j => (x j : ℝ)) r hr (shape K)
    hFinalDet hFinalSym hFinalNonneg (hBall.trans (hContains K le_rfl))
  have hUpper := det_lt_inner_ball_after_cut_count n (lpEllipsoidOuterExponent L n)
    (lpEllipsoidInnerExponent L n) hn (fun k => (shape k).det) (by
      rw [hShape]
      exact (initial_lp_shape_det L n).le) (fun k hk => (hStep k hk).2)
  have hLimit : r = ((2 : ℝ) ^ lpEllipsoidInnerExponent L n)⁻¹ := real_inner_radius_eq_inverse_power L n
  rw [← hLimit] at hUpper
  exact hUpper.not_ge hLower

end BoundedWeights.ExactLP
