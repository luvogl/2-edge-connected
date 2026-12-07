module

public import Solution.Optimization.ExactLP.Slack.EllipsoidMatrixCut
import all Solution.Optimization.ExactLP.Slack.EllipsoidMatrixCut
import Solution.Optimization.ExactLP.Imports
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Outward rounding of an ellipsoid's shape matrix -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset
open scoped Matrix

private theorem abs_sum_squared_le_dotProduct {n : ℕ} (x : Fin n → ℝ) :
    (∑ i, |x i|) ^ 2 ≤ (n : ℝ) * (x ⬝ᵥ x) := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) (fun _ => (1 : ℝ)) (fun i => |x i|)
  calc
    _ ≤ (n : ℝ) * ∑ i, (x i) ^ 2 := by
      simpa only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_one, sq_abs] using h
    _ = _ := by simp only [dotProduct, pow_two]

private theorem entry_bound_controls_quadratic_form {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (hEntry : ∀ i j, |A i j| ≤ ε) (x : Fin n → ℝ) :
    |x ⬝ᵥ (A *ᵥ x)| ≤ ((n : ℝ) * ε) * (x ⬝ᵥ x) := by
  let total := ∑ i, |x i|
  have hInner (j : Fin n) : (∑ i, |x i| * ε * |x j|) = (ε * total) * |x j| := by
    calc
      _ = (∑ i, |x i|) * (ε * |x j|) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by
        change total * (ε * |x j|) = _
        ring
  have hOuter : (∑ j, ∑ i, |x i| * ε * |x j|) = ε * total ^ 2 := by
    simp only [hInner, ← mul_sum]
    change (ε * total) * total = _
    ring
  rw [Matrix.dot_mulVec_eq_sum_sum]
  calc
    _ ≤ ∑ j, |∑ i, x i * A i j * x j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ∑ i, |x i * A i j * x j| := sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ∑ i, |x i| * ε * |x j| := by
      refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hEntry i j) (abs_nonneg _)) (abs_nonneg _)
    _ = ε * total ^ 2 := hOuter
    _ ≤ ε * ((n : ℝ) * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left (abs_sum_squared_le_dotProduct x) hε
    _ = _ := by ring

private theorem entrywise_rounding_error {n : ℕ} (Q S : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (hError : ∀ i j, |S i j - Q i j| ≤ ε) (x : Fin n → ℝ) :
    |x ⬝ᵥ (S *ᵥ x) - x ⬝ᵥ (Q *ᵥ x)| ≤ ((n : ℝ) * ε) * (x ⬝ᵥ x) := by
  rw [← dotProduct_sub, ← Matrix.sub_mulVec]
  exact entry_bound_controls_quadratic_form (S - Q) ε hε hError x

private def outwardRoundedShape {K : Type*} [Field K] {n : ℕ} (S : Matrix (Fin n) (Fin n) K) (ε : K) :
    Matrix (Fin n) (Fin n) K :=
  S + ((n : K) * ε) • (1 : Matrix (Fin n) (Fin n) K)

private theorem outward_rounded_shape_transpose {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (hSym : Sᵀ = S) : (outwardRoundedShape S ε)ᵀ = outwardRoundedShape S ε := by
  simp only [outwardRoundedShape, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hSym]

/-- Adding `n ε` to every diagonal compensates for entry error at most `ε`. -/
private theorem outward_rounded_shape_quadratic_bounds {n : ℕ} (Q S : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (hError : ∀ i j, |S i j - Q i j| ≤ ε) (x : Fin n → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) ≤ x ⬝ᵥ (outwardRoundedShape S ε *ᵥ x) ∧
      x ⬝ᵥ (outwardRoundedShape S ε *ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x) + (2 * (n : ℝ) * ε) * (x ⬝ᵥ x) := by
  have h := abs_le.mp (entrywise_rounding_error Q S ε hε hError x)
  simp only [outwardRoundedShape, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  constructor
  · linarith [h.1]
  · linarith [h.2]

private theorem det_ne_zero_of_uniform_quadratic_lower {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (hσ : 0 < σ) (hLower : ∀ x : Fin n → ℝ, σ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x)) :
    Q.det ≠ 0 := by
  have hInj : Function.Injective Q.mulVec := by
    intro x y h
    have hZero : Q *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub, h, sub_self]
    have hBound := hLower (x - y)
    rw [hZero, dotProduct_zero] at hBound
    have hNorm : 0 ≤ (x - y) ⬝ᵥ (x - y) := by
      unfold dotProduct
      exact sum_nonneg fun j _ => mul_self_nonneg _
    have hNormZero : (x - y) ⬝ᵥ (x - y) = 0 := hNorm.antisymm' (nonpos_of_mul_nonpos_right hBound hσ)
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hNormZero)
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det Q).mp (Matrix.mulVec_injective_iff_isUnit.mp hInj))

private theorem quadratic_inverse_dominates_linear_test {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hDet : Q.det ≠ 0) (hSym : Qᵀ = Q) (hNonneg : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (Q *ᵥ x))
    (w v : Fin n → ℝ) :
    2 * (w ⬝ᵥ v) - v ⬝ᵥ (Q *ᵥ v) ≤ w ⬝ᵥ (Q⁻¹ *ᵥ w) := by
  let u := Q⁻¹ *ᵥ w
  have hSolve : Q *ᵥ u = w := by
    rw [show u = Q⁻¹ *ᵥ w from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hDet),
      Matrix.one_mulVec]
  have hMixed : u ⬝ᵥ (Q *ᵥ v) = w ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSym, hSolve]
  have hSquare := hNonneg (v - u)
  rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hMixed, hSolve,
    dotProduct_comm v w, dotProduct_comm u w] at hSquare
  change 2 * (w ⬝ᵥ v) - v ⬝ᵥ (Q *ᵥ v) ≤ w ⬝ᵥ u
  linarith

private theorem inverse_quadratic_antitone {n : ℕ} (Q S : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.det ≠ 0) (hS : S.det ≠ 0) (hSym : Qᵀ = Q)
    (hNonneg : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (Q *ᵥ x))
    (hDom : ∀ x : Fin n → ℝ, x ⬝ᵥ (Q *ᵥ x) ≤ x ⬝ᵥ (S *ᵥ x)) (w : Fin n → ℝ) :
    w ⬝ᵥ (S⁻¹ *ᵥ w) ≤ w ⬝ᵥ (Q⁻¹ *ᵥ w) := by
  let v := S⁻¹ *ᵥ w
  have hSolve : S *ᵥ v = w := by
    rw [show v = S⁻¹ *ᵥ w from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS),
      Matrix.one_mulVec]
  calc
    _ = 2 * (w ⬝ᵥ v) - v ⬝ᵥ (S *ᵥ v) := by
      change w ⬝ᵥ v = _
      rw [hSolve, dotProduct_comm v w]
      ring
    _ ≤ 2 * (w ⬝ᵥ v) - v ⬝ᵥ (Q *ᵥ v) := sub_le_sub_left (hDom v) _
    _ ≤ _ := quadratic_inverse_dominates_linear_test Q hQ hSym hNonneg w v

/-- Outward shape rounding preserves containment at the same center, and
bounds the relative inflation by `1 + 2 n ε / σ`. -/
private theorem outward_rounded_shape_contains {n : ℕ} (c : Fin n → ℝ) (Q S : Matrix (Fin n) (Fin n) ℝ)
    (ε σ : ℝ) (hε : 0 ≤ ε) (hσ : 0 < σ) (hError : ∀ i j, |S i j - Q i j| ≤ ε)
    (hQ : Qᵀ = Q) (hS : Sᵀ = S) (hLower : ∀ x : Fin n → ℝ, σ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x)) :
    let rounded := outwardRoundedShape S ε
    roundedᵀ = rounded ∧ rounded.det ≠ 0 ∧
      shapeEllipsoid c Q ⊆ shapeEllipsoid c rounded ∧
      ∀ x, x ⬝ᵥ (rounded *ᵥ x) ≤ (1 + 2 * (n : ℝ) * ε / σ) * (x ⬝ᵥ (Q *ᵥ x)) := by
  let rounded := outwardRoundedShape S ε
  have hBounds (x : Fin n → ℝ) := outward_rounded_shape_quadratic_bounds Q S ε hε hError x
  have hLower' (x : Fin n → ℝ) : σ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (rounded *ᵥ x) := (hLower x).trans (hBounds x).1
  have hDet := det_ne_zero_of_uniform_quadratic_lower Q σ hσ hLower
  have hDet' := det_ne_zero_of_uniform_quadratic_lower rounded σ hσ hLower'
  have hNonneg (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ (Q *ᵥ x) := by
    have hNorm : 0 ≤ x ⬝ᵥ x := by unfold dotProduct; exact sum_nonneg fun _ _ => mul_self_nonneg _
    exact (mul_nonneg hσ.le hNorm).trans (hLower x)
  refine ⟨outward_rounded_shape_transpose S ε hS, hDet', ?_, ?_⟩
  · intro x hx
    exact (inverse_quadratic_antitone Q rounded hDet hDet' hQ hNonneg (fun y => (hBounds y).1) (x - c)).trans hx
  · intro x
    let k := 2 * (n : ℝ) * ε
    have hk : 0 ≤ k := by dsimp only [k]; positivity
    have hComp := mul_le_mul_of_nonneg_left (hLower x) (div_nonneg hk hσ.le)
    have hCancel : (k / σ) * σ = k := div_mul_cancel₀ _ hσ.ne'
    rw [← mul_assoc, hCancel] at hComp
    calc
      _ ≤ x ⬝ᵥ (Q *ᵥ x) + k * (x ⬝ᵥ x) := (hBounds x).2
      _ ≤ x ⬝ᵥ (Q *ᵥ x) + k / σ * (x ⬝ᵥ (Q *ᵥ x)) := add_le_add le_rfl hComp
      _ = _ := by
        change _ = (1 + k / σ) * (x ⬝ᵥ (Q *ᵥ x))
        ring

private theorem dotProduct_cauchy_sq {n : ℕ} (x y : Fin n → ℝ) :
    (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  simpa only [dotProduct, pow_two] using sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) x y

private theorem lower_shape_bounds_normalized_offset {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0)
    (σ η : ℝ)
    (hLower : ∀ x : Fin n → ℝ, σ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (ellipsoidShape B *ᵥ x))
    (d : Fin n → ℝ) (hDist : d ⬝ᵥ d ≤ σ * η ^ 2) :
    let e := B⁻¹ *ᵥ d
    e ⬝ᵥ e ≤ η ^ 2 := by
  let e := B⁻¹ *ᵥ d
  let z := (Bᵀ)⁻¹ *ᵥ e
  have hFactor : B *ᵥ e = d := by
    dsimp only [e]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB), Matrix.one_mulVec]
  have hUnitT : IsUnit (Bᵀ).det := by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hB
  have hLift : Bᵀ *ᵥ z = e := by
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Bᵀ hUnitT, Matrix.one_mulVec]
  have hDot : z ⬝ᵥ d = e ⬝ᵥ e := by
    rw [← hFactor, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hLift]
  have hZ := hLower z
  rw [ellipsoid_shape_quadratic, hLift] at hZ
  have hZNorm : 0 ≤ z ⬝ᵥ z := by unfold dotProduct; exact sum_nonneg fun _ _ => mul_self_nonneg _
  have hENorm : 0 ≤ e ⬝ᵥ e := by unfold dotProduct; exact sum_nonneg fun _ _ => mul_self_nonneg _
  have hSq : (e ⬝ᵥ e) ^ 2 ≤ (e ⬝ᵥ e) * η ^ 2 := by
    calc
      _ = (z ⬝ᵥ d) ^ 2 := by rw [hDot]
      _ ≤ (z ⬝ᵥ z) * (d ⬝ᵥ d) := dotProduct_cauchy_sq z d
      _ ≤ (z ⬝ᵥ z) * (σ * η ^ 2) := mul_le_mul_of_nonneg_left hDist hZNorm
      _ = (σ * (z ⬝ᵥ z)) * η ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hZ (sq_nonneg _)
  change e ⬝ᵥ e ≤ η ^ 2
  rcases hENorm.eq_or_lt with hZero | hPos
  · rw [← hZero]
    exact sq_nonneg _
  · rw [pow_two] at hSq
    exact le_of_mul_le_mul_left hSq hPos

private theorem squared_length_add_offset_le {n : ℕ} (u e : Fin n → ℝ) (η : ℝ)
    (hη : 0 ≤ η) (hu : u ⬝ᵥ u ≤ 1) (he : e ⬝ᵥ e ≤ η ^ 2) :
    (u + e) ⬝ᵥ (u + e) ≤ (1 + η) ^ 2 := by
  have hNonnegE : 0 ≤ e ⬝ᵥ e := by unfold dotProduct; exact sum_nonneg fun _ _ => mul_self_nonneg _
  have hSq : (u ⬝ᵥ e) ^ 2 ≤ η ^ 2 := by
    calc
      _ ≤ (u ⬝ᵥ u) * (e ⬝ᵥ e) := dotProduct_cauchy_sq u e
      _ ≤ 1 * (e ⬝ᵥ e) := mul_le_mul_of_nonneg_right hu hNonnegE
      _ ≤ _ := by simpa only [one_mul] using he
  have hCross : u ⬝ᵥ e ≤ η := by
    by_contra! h
    exact (pow_lt_pow_left₀ h hη (show 2 ≠ 0 by decide)).not_ge hSq
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm e u]
  nlinarith [hu, he, hCross]

/-- Moving the center by a small Euclidean offset is safe after increasing
the semiaxes by `1 + η`. The lower quadratic bound translates that offset
into a bound in the ellipsoid's own coordinates. -/
private theorem shifted_center_ellipsoid_contains {n : ℕ} (c c' : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.det ≠ 0) (σ η : ℝ) (hη : 0 ≤ η)
    (hLower : ∀ x : Fin n → ℝ, σ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (ellipsoidShape B *ᵥ x))
    (hOffset : (c - c') ⬝ᵥ (c - c') ≤ σ * η ^ 2) :
    shapeEllipsoid c (ellipsoidShape B) ⊆ shapeEllipsoid c' ((1 + η) ^ 2 • ellipsoidShape B) := by
  let scale := 1 + η
  let e := B⁻¹ *ᵥ (c - c')
  have hScale : 0 < scale := by dsimp only [scale]; linarith
  have hFactor : B *ᵥ e = c - c' := by
    dsimp only [e]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB), Matrix.one_mulVec]
  have hShape : ellipsoidShape (scale • B) = scale ^ 2 • ellipsoidShape B := by
    rw [ellipsoidShape, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, ellipsoidShape]
  have hScaledDet : (scale • B).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hScale.ne') hB
  have hENorm : e ⬝ᵥ e ≤ η ^ 2 := lower_shape_bounds_normalized_offset B hB σ η hLower (c - c') hOffset
  rw [← factor_ellipsoid_eq_shape_ellipsoid c B hB,
    ← show ellipsoidShape (scale • B) = (1 + η) ^ 2 • ellipsoidShape B from hShape,
    ← factor_ellipsoid_eq_shape_ellipsoid c' (scale • B) hScaledDet]
  intro x hx
  obtain ⟨u, hu, hx⟩ := hx
  let y := scale⁻¹ • (u + e)
  have hNorm := squared_length_add_offset_le u e η hη hu hENorm
  refine ⟨y, ?_, ?_⟩
  · dsimp only [y]
    rw [smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    rw [← mul_assoc, ← pow_two, inv_pow, ← div_eq_inv_mul]
    exact div_le_one_of_le₀ hNorm (pow_nonneg hScale.le _)
  · dsimp only [y]
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hScale.ne', one_smul,
      Matrix.mulVec_add, hFactor, hx]
    abel

end BoundedWeights.ExactLP
