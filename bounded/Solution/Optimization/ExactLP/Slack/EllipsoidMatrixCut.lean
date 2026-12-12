module

public import Solution.Optimization.ExactLP.Slack.EllipsoidCentralCut
import all Solution.Optimization.ExactLP.Slack.EllipsoidCentralCut
import Solution.Optimization.ExactLP.Imports
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Real.Sqrt

/-! # The affine central cut and its matrix update -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open scoped Matrix

private def axisScaleMatrix {n : ℕ} (a : Fin n → ℝ) (axial transverse : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  transverse • (1 : Matrix (Fin n) (Fin n) ℝ) + (axial - transverse) • Matrix.vecMulVec a a

private theorem axis_scale_mulVec {n : ℕ} (a : Fin n → ℝ) (axial transverse : ℝ) (v : Fin n → ℝ) :
    axisScaleMatrix a axial transverse *ᵥ v =
      transverse • v + ((axial - transverse) * (a ⬝ᵥ v)) • a := by
  simp only [axisScaleMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, smul_smul]

private theorem axis_scale_parallel {n : ℕ} (a : Fin n → ℝ) (hUnit : a ⬝ᵥ a = 1)
    (axial transverse : ℝ) (v : Fin n → ℝ) :
    a ⬝ᵥ (axisScaleMatrix a axial transverse *ᵥ v) = axial * (a ⬝ᵥ v) := by
  rw [axis_scale_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, hUnit]
  simp only [smul_eq_mul, mul_one]
  ring

private theorem axis_scale_matrix_mul {n : ℕ} (a : Fin n → ℝ) (hUnit : a ⬝ᵥ a = 1)
    (p q r s : ℝ) :
    axisScaleMatrix a p q * axisScaleMatrix a r s = axisScaleMatrix a (p * r) (q * s) := by
  apply Matrix.mulVec_injective
  funext v
  rw [← Matrix.mulVec_mulVec, axis_scale_mulVec a p q, axis_scale_parallel a hUnit,
    axis_scale_mulVec a r s, axis_scale_mulVec a (p * r) (q * s)]
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem axis_scale_matrix_transpose {n : ℕ} (a : Fin n → ℝ) (p q : ℝ) :
    (axisScaleMatrix a p q)ᵀ = axisScaleMatrix a p q := by
  simp only [axisScaleMatrix, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_vecMulVec]

private theorem axis_scale_matrix_one {n : ℕ} (a : Fin n → ℝ) : axisScaleMatrix a 1 1 = 1 := by
  simp only [axisScaleMatrix, sub_self, zero_smul, add_zero, one_smul]

private theorem axis_scale_perpendicular_norm {n : ℕ} (a : Fin n → ℝ) (hUnit : a ⬝ᵥ a = 1)
    (p q : ℝ) (v : Fin n → ℝ) :
    let t := a ⬝ᵥ v
    let z := v - t • a
    let w := axisScaleMatrix a p q *ᵥ v
    w ⬝ᵥ w = p ^ 2 * t ^ 2 + q ^ 2 * (z ⬝ᵥ z) := by
  let t := a ⬝ᵥ v
  let z := v - t • a
  have hOrthogonal : a ⬝ᵥ z = 0 := by simp only [z, dotProduct_sub, dotProduct_smul, hUnit, smul_eq_mul, mul_one, t, sub_self]
  have hOther : z ⬝ᵥ a = 0 := (dotProduct_comm _ _).trans hOrthogonal
  have hSplit : axisScaleMatrix a p q *ᵥ v = (p * t) • a + q • z := by
    rw [axis_scale_mulVec]
    funext j
    simp only [z, t, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change (axisScaleMatrix a p q *ᵥ v) ⬝ᵥ (axisScaleMatrix a p q *ᵥ v) = _
  rw [hSplit, add_dotProduct, dotProduct_add, dotProduct_add]
  simp only [dotProduct_smul, smul_dotProduct, hUnit, hOrthogonal, hOther, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add]
  ring

private theorem axis_scale_matrix_det {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) (hUnit : a ⬝ᵥ a = 1)
    (p q : ℝ) (hq : q ≠ 0) :
    (axisScaleMatrix a p q).det = p * q ^ (n - 1) := by
  let coeff := (p - q) / q
  have hScale : q * coeff = p - q := by
    rw [mul_comm, div_mul_cancel₀ _ hq]
  have hFactored : axisScaleMatrix a p q = q • (1 + Matrix.vecMulVec (coeff • a) a) := by
    rw [axisScaleMatrix, smul_add, Matrix.smul_vecMulVec, smul_smul, hScale]
  rw [hFactored, Matrix.det_smul, Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow, Fintype.card_fin, dotProduct_smul, hUnit, smul_eq_mul, mul_one]
  have hCoeff : q * (1 + coeff) = p := by
    rw [mul_add, mul_one, hScale]
    ring
  nth_rewrite 1 [← Nat.sub_add_cancel hn]
  rw [pow_succ, mul_assoc, hCoeff, mul_comm]

private noncomputable def cutAxisRatio (n : ℕ) : ℝ := (n : ℝ) / ((n : ℝ) + 1)

private noncomputable def cutTransverseSquared (n : ℕ) : ℝ := (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)

private theorem cut_axis_ratio_pos (n : ℕ) (hn : 2 ≤ n) : 0 < cutAxisRatio n := by
  unfold cutAxisRatio
  have h : 0 < n := by omega
  positivity

private theorem cut_transverse_squared_pos (n : ℕ) (hn : 2 ≤ n) : 0 < cutTransverseSquared n := by
  have hd : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold cutTransverseSquared
  exact div_pos (by nlinarith [sq_nonneg ((n : ℝ) - 2)]) (by nlinarith [sq_nonneg ((n : ℝ) - 2)])

private noncomputable def normalizedCutFactor {n : ℕ} (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  axisScaleMatrix a (cutAxisRatio n) (Real.sqrt (cutTransverseSquared n))

private theorem normalized_cut_factor_det_pos {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (hUnit : a ⬝ᵥ a = 1) :
    0 < (normalizedCutFactor a).det := by
  have hp := cut_axis_ratio_pos n hn
  have hq := Real.sqrt_pos.2 (cut_transverse_squared_pos n hn)
  rw [normalizedCutFactor, axis_scale_matrix_det (by omega) a hUnit _ _ hq.ne']
  positivity

private theorem normalized_cut_factor_det_sq {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (hUnit : a ⬝ᵥ a = 1) :
    (normalizedCutFactor a).det ^ 2 = cutAxisRatio n ^ 2 * cutTransverseSquared n ^ (n - 1) := by
  have hq := Real.sqrt_pos.2 (cut_transverse_squared_pos n hn)
  rw [normalizedCutFactor, axis_scale_matrix_det (by omega) a hUnit _ _ hq.ne', mul_pow, pow_right_comm
    (Real.sqrt (cutTransverseSquared n)) (n - 1) 2, Real.sq_sqrt (cut_transverse_squared_pos n hn).le]

/-- The offset vector is the image of a unit-ball vector under the new factor. -/
private theorem normalized_cut_contains_half_ball {n : ℕ} (hn : 2 ≤ n) (a x : Fin n → ℝ)
    (hUnit : a ⬝ᵥ a = 1) (hBall : x ⬝ᵥ x ≤ 1) (hCut : a ⬝ᵥ x ≤ 0) :
    ∃ y : Fin n → ℝ, y ⬝ᵥ y ≤ 1 ∧
      normalizedCutFactor a *ᵥ y = x + (1 / ((n : ℝ) + 1)) • a := by
  let d := (n : ℝ)
  let p := cutAxisRatio n
  let q := Real.sqrt (cutTransverseSquared n)
  let w := x + (1 / (d + 1)) • a
  let y := axisScaleMatrix a p⁻¹ q⁻¹ *ᵥ w
  have hp : 0 < p := cut_axis_ratio_pos n hn
  have hq : 0 < q := Real.sqrt_pos.2 (cut_transverse_squared_pos n hn)
  have hd : 0 < d := by dsimp only [d]; exact_mod_cast (show 0 < n by omega)
  have hd1 : d + 1 ≠ 0 := (by linarith : 0 < d + 1).ne'
  have hSq : 0 < d ^ 2 - 1 := by
    have hd2 : (2 : ℝ) ≤ d := by dsimp only [d]; exact_mod_cast hn
    nlinarith [sq_nonneg (d - 2)]
  refine ⟨y, ?_, ?_⟩
  · have hQuad := normalized_central_cut_quadratic_bound n hn a x hUnit hBall hCut
    change ((((d + 1) * (a ⬝ᵥ w)) ^ 2 + (d ^ 2 - 1) * ((w - (a ⬝ᵥ w) • a) ⬝ᵥ (w - (a ⬝ᵥ w) • a)))) /
      d ^ 2 ≤ 1 at hQuad
    have hEval := axis_scale_perpendicular_norm a hUnit p⁻¹ q⁻¹ w
    change y ⬝ᵥ y = p⁻¹ ^ 2 * (a ⬝ᵥ w) ^ 2 + q⁻¹ ^ 2 * ((w - (a ⬝ᵥ w) • a) ⬝ᵥ (w - (a ⬝ᵥ w) • a)) at hEval
    have hpInv : p⁻¹ ^ 2 = (d + 1) ^ 2 / d ^ 2 := by
      change (d / (d + 1))⁻¹ ^ 2 = _
      rw [inv_div, div_pow]
    have hqInv : q⁻¹ ^ 2 = (d ^ 2 - 1) / d ^ 2 := by
      rw [inv_pow]
      change (Real.sqrt (cutTransverseSquared n) ^ 2)⁻¹ = _
      rw [Real.sq_sqrt (cut_transverse_squared_pos n hn).le]
      change (d ^ 2 / (d ^ 2 - 1))⁻¹ = _
      rw [inv_div]
    rw [hEval, hpInv, hqInv, ← mul_div_right_comm, ← mul_div_right_comm, ← add_div, ← mul_pow]
    exact hQuad
  · change axisScaleMatrix a p q *ᵥ (axisScaleMatrix a p⁻¹ q⁻¹ *ᵥ w) = w
    rw [Matrix.mulVec_mulVec, axis_scale_matrix_mul a hUnit, mul_inv_cancel₀ hp.ne', mul_inv_cancel₀ hq.ne',
      axis_scale_matrix_one, Matrix.one_mulVec]

private def ellipsoidShape {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  B * Bᵀ

private def factorEllipsoid {n : ℕ} (c : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n → ℝ) :=
  {x | ∃ u : Fin n → ℝ, u ⬝ᵥ u ≤ 1 ∧ x = c + B *ᵥ u}

private theorem ellipsoid_shape_quadratic {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) :
    g ⬝ᵥ (ellipsoidShape B *ᵥ g) = (Bᵀ *ᵥ g) ⬝ᵥ (Bᵀ *ᵥ g) := by
  rw [ellipsoidShape, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private theorem ellipsoid_shape_quadratic_pos {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0)
    (g : Fin n → ℝ) (hg : g ≠ 0) :
    0 < g ⬝ᵥ (ellipsoidShape B *ᵥ g) := by
  rw [ellipsoid_shape_quadratic]
  have hDot : 0 ≤ (Bᵀ *ᵥ g) ⬝ᵥ (Bᵀ *ᵥ g) := by
    unfold dotProduct
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  refine lt_of_le_of_ne hDot (fun h => ?_)
  have hZero := dotProduct_self_eq_zero.mp h.symm
  have hInvertible : IsUnit (Bᵀ).det := isUnit_iff_ne_zero.mpr (by simpa only [Matrix.det_transpose] using hB)
  apply hg
  apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det Bᵀ).mpr hInvertible)
  simpa only [Matrix.mulVec_zero] using hZero

private def ellipsoidCutShape {K : Type*} [Field K] {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) K) (g : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  let d := (n : K)
  let v := Q *ᵥ g
  (d ^ 2 / (d ^ 2 - 1)) • (Q - ((2 / (d + 1)) / (g ⬝ᵥ v)) • Matrix.vecMulVec v v)

private noncomputable def ellipsoidCutCenter {n : ℕ} (c : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) : Fin n → ℝ :=
  c - ((1 / ((n : ℝ) + 1)) * (Real.sqrt (g ⬝ᵥ (Q *ᵥ g)))⁻¹) • (Q *ᵥ g)

private noncomputable def ellipsoidCutNormal {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) : Fin n → ℝ :=
  (Real.sqrt (g ⬝ᵥ (ellipsoidShape B *ᵥ g)))⁻¹ • (Bᵀ *ᵥ g)

private theorem ellipsoid_cut_normal_unit {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0)
    (g : Fin n → ℝ) (hg : g ≠ 0) :
    ellipsoidCutNormal B g ⬝ᵥ ellipsoidCutNormal B g = 1 := by
  let lam := g ⬝ᵥ (ellipsoidShape B *ᵥ g)
  have hPos : 0 < lam := ellipsoid_shape_quadratic_pos B hB g hg
  have hSq : (Real.sqrt lam) ^ 2 = lam := Real.sq_sqrt hPos.le
  change ((Real.sqrt lam)⁻¹ • (Bᵀ *ᵥ g)) ⬝ᵥ ((Real.sqrt lam)⁻¹ • (Bᵀ *ᵥ g)) = 1
  rw [smul_dotProduct, dotProduct_smul, ← ellipsoid_shape_quadratic]
  simp only [smul_eq_mul]
  change (Real.sqrt lam)⁻¹ * ((Real.sqrt lam)⁻¹ * lam) = 1
  rw [← mul_assoc, ← pow_two, inv_pow, hSq, inv_mul_cancel₀ hPos.ne']

private theorem ellipsoid_cut_normal_mulVec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) :
    B *ᵥ ellipsoidCutNormal B g =
      (Real.sqrt (g ⬝ᵥ (ellipsoidShape B *ᵥ g)))⁻¹ • (ellipsoidShape B *ᵥ g) := by
  rw [ellipsoidCutNormal, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ellipsoidShape]

private theorem ellipsoid_cut_normal_dot {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (g u : Fin n → ℝ) :
    ellipsoidCutNormal B g ⬝ᵥ u = (Real.sqrt (g ⬝ᵥ (ellipsoidShape B *ᵥ g)))⁻¹ * (g ⬝ᵥ (B *ᵥ u)) := by
  rw [ellipsoidCutNormal, smul_dotProduct, Matrix.dotProduct_mulVec g B u, Matrix.mulVec_transpose, smul_eq_mul]

private noncomputable def ellipsoidCutFactor {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  B * normalizedCutFactor (ellipsoidCutNormal B g)

private theorem ellipsoid_cut_factor_det_ne_zero {n : ℕ} (hn : 2 ≤ n)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0) (g : Fin n → ℝ) (hg : g ≠ 0) :
    (ellipsoidCutFactor B g).det ≠ 0 := by
  rw [ellipsoidCutFactor, Matrix.det_mul]
  exact mul_ne_zero hB (normalized_cut_factor_det_pos hn _ (ellipsoid_cut_normal_unit B hB g hg)).ne'

/-- The shifted ellipse covers the entire retained half of the current ellipse. -/
private theorem ellipsoid_central_cut_contains {n : ℕ} (hn : 2 ≤ n) (c : Fin n → ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0) (g : Fin n → ℝ) (hg : g ≠ 0) :
    factorEllipsoid c B ∩ {x | g ⬝ᵥ x ≤ g ⬝ᵥ c} ⊆
      factorEllipsoid (ellipsoidCutCenter c (ellipsoidShape B) g) (ellipsoidCutFactor B g) := by
  intro x hx
  obtain ⟨u, hu, hxEq⟩ := hx.1
  let a := ellipsoidCutNormal B g
  let d := (n : ℝ)
  have hCut : a ⬝ᵥ u ≤ 0 := by
    have hKeep : g ⬝ᵥ x ≤ g ⬝ᵥ c := hx.2
    rw [hxEq, dotProduct_add] at hKeep
    have hNonpos : g ⬝ᵥ (B *ᵥ u) ≤ 0 := by linarith
    rw [show a = ellipsoidCutNormal B g from rfl, ellipsoid_cut_normal_dot]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Real.sqrt_nonneg _)) hNonpos
  obtain ⟨v, hv, hMap⟩ := normalized_cut_contains_half_ball hn a u (ellipsoid_cut_normal_unit B hB g hg) hu hCut
  have hCenter : ellipsoidCutCenter c (ellipsoidShape B) g = c - (1 / (d + 1)) • (B *ᵥ a) := by
    rw [ellipsoidCutCenter, show a = ellipsoidCutNormal B g from rfl, ellipsoid_cut_normal_mulVec, smul_smul]
  refine ⟨v, hv, ?_⟩
  rw [hCenter, ellipsoidCutFactor, ← Matrix.mulVec_mulVec]
  change x = c - (1 / (d + 1)) • (B *ᵥ a) + B *ᵥ (normalizedCutFactor a *ᵥ v)
  rw [hMap, Matrix.mulVec_add, Matrix.mulVec_smul, hxEq]
  abel

private theorem unit_cut_shape {n : ℕ} (a : Fin n → ℝ) (hn : 2 ≤ n) (hUnit : a ⬝ᵥ a = 1) :
    ellipsoidShape (normalizedCutFactor a) = axisScaleMatrix a (cutAxisRatio n ^ 2) (cutTransverseSquared n) := by
  rw [ellipsoidShape, normalizedCutFactor, axis_scale_matrix_transpose, axis_scale_matrix_mul a hUnit,
    ← pow_two, ← pow_two, Real.sq_sqrt (cut_transverse_squared_pos n hn).le]

private theorem cut_squared_axis_difference (n : ℕ) (hn : 2 ≤ n) :
    cutAxisRatio n ^ 2 - cutTransverseSquared n = -(cutTransverseSquared n * (2 / ((n : ℝ) + 1))) := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (n : ℝ) + 1 ≠ 0 := (show 0 < (n : ℝ) + 1 by linarith).ne'
  have h₂ : (n : ℝ) ^ 2 - 1 ≠ 0 := (show 0 < (n : ℝ) ^ 2 - 1 by nlinarith [sq_nonneg ((n : ℝ) - 2)]).ne'
  unfold cutAxisRatio cutTransverseSquared
  field_simp [h₁, h₂]
  ring

/-- The affine factor realizes the usual rank-one shape update. Its entries
use only field operations on the old shape and the separating normal. -/
private theorem ellipsoid_cut_shape_eq {n : ℕ} (hn : 2 ≤ n) (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.det ≠ 0) (g : Fin n → ℝ) (hg : g ≠ 0) :
    ellipsoidShape (ellipsoidCutFactor B g) = ellipsoidCutShape (ellipsoidShape B) g := by
  let a := ellipsoidCutNormal B g
  let Q := ellipsoidShape B
  let T := normalizedCutFactor a
  let lam := g ⬝ᵥ (Q *ᵥ g)
  have hLam : 0 < lam := ellipsoid_shape_quadratic_pos B hB g hg
  have hUnit : a ⬝ᵥ a = 1 := ellipsoid_cut_normal_unit B hB g hg
  have hLeft : ellipsoidShape (ellipsoidCutFactor B g) = B * ellipsoidShape T * Bᵀ := by
    change (B * T) * (B * T)ᵀ = B * (T * Tᵀ) * Bᵀ
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hCore : B * axisScaleMatrix a (cutAxisRatio n ^ 2) (cutTransverseSquared n) * Bᵀ =
      cutTransverseSquared n • Q + (cutAxisRatio n ^ 2 - cutTransverseSquared n) •
        Matrix.vecMulVec (B *ᵥ a) (B *ᵥ a) := by
    rw [axisScaleMatrix, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
    rfl
  have hProjected : B *ᵥ a = (Real.sqrt lam)⁻¹ • (Q *ᵥ g) := ellipsoid_cut_normal_mulVec B g
  have hInvSq : (Real.sqrt lam)⁻¹ * (Real.sqrt lam)⁻¹ = lam⁻¹ := by
    rw [← pow_two, inv_pow, Real.sq_sqrt hLam.le]
  have hRankOne : Matrix.vecMulVec (B *ᵥ a) (B *ᵥ a) = lam⁻¹ • Matrix.vecMulVec (Q *ᵥ g) (Q *ᵥ g) := by
    rw [hProjected, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul, hInvSq]
  have hCoefficient : (cutAxisRatio n ^ 2 - cutTransverseSquared n) * lam⁻¹ =
      -(cutTransverseSquared n * (2 / ((n : ℝ) + 1) / lam)) := by
    rw [cut_squared_axis_difference n hn, div_eq_mul_inv (2 / ((n : ℝ) + 1)) lam]
    ring
  rw [hLeft, show ellipsoidShape T = axisScaleMatrix a (cutAxisRatio n ^ 2) (cutTransverseSquared n)
    from unit_cut_shape a hn hUnit, hCore, hRankOne, smul_smul, hCoefficient]
  change _ = cutTransverseSquared n • (Q - (2 / ((n : ℝ) + 1) / lam) • _)
  rw [smul_sub, smul_smul, neg_smul, ← sub_eq_add_neg]

private theorem ellipsoid_shape_det {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (ellipsoidShape B).det = B.det ^ 2 := by
  rw [ellipsoidShape, Matrix.det_mul, Matrix.det_transpose, pow_two]

/-- The actual updated shape contracts its determinant by the normalized factor. -/
private theorem ellipsoid_cut_shape_det_le {n : ℕ} (hn : 2 ≤ n) (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.det ≠ 0) (g : Fin n → ℝ) (hg : g ≠ 0) :
    (ellipsoidCutShape (ellipsoidShape B) g).det ≤
      Real.exp (-(1 : ℝ) / ((n : ℝ) + 1)) * (ellipsoidShape B).det := by
  rw [← ellipsoid_cut_shape_eq hn B hB g hg, ellipsoid_shape_det, ellipsoidCutFactor, Matrix.det_mul, mul_pow,
    normalized_cut_factor_det_sq hn _ (ellipsoid_cut_normal_unit B hB g hg), ellipsoid_shape_det]
  calc
    _ ≤ B.det ^ 2 * Real.exp (-(1 : ℝ) / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (central_cut_determinant_contraction n hn) (sq_nonneg _)
    _ = _ := mul_comm _ _

private theorem rational_dot_mulVec_cast {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) (g : Fin n → ℚ) :
    ((g ⬝ᵥ (Q *ᵥ g) : ℚ) : ℝ) =
      (fun i => (g i : ℝ)) ⬝ᵥ (Q.map (Rat.cast : ℚ → ℝ) *ᵥ fun i => (g i : ℝ)) := by
  change (Rat.castHom ℝ) (g ⬝ᵥ (Q *ᵥ g)) = _
  have hVec : (Rat.castHom ℝ) ∘ (Q *ᵥ g) = Q.map (Rat.cast : ℚ → ℝ) *ᵥ (fun i => (g i : ℝ)) :=
    funext (RingHom.map_mulVec (Rat.castHom ℝ) Q g)
  rw [RingHom.map_dotProduct, hVec]
  rfl

private theorem rational_cut_shape_cast {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) (g : Fin n → ℚ) :
    (ellipsoidCutShape Q g).map (Rat.cast : ℚ → ℝ) =
      ellipsoidCutShape (Q.map (Rat.cast : ℚ → ℝ)) (fun i => (g i : ℝ)) := by
  let v := Q *ᵥ g
  let Qr := Q.map (Rat.cast : ℚ → ℝ)
  let gr (i : Fin n) : ℝ := (g i : ℝ)
  have hV (i : Fin n) : (v i : ℝ) = (Qr *ᵥ gr) i := RingHom.map_mulVec (Rat.castHom ℝ) Q g i
  have hDot : ((g ⬝ᵥ v : ℚ) : ℝ) = gr ⬝ᵥ (Qr *ᵥ gr) := rational_dot_mulVec_cast Q g
  ext i j
  simp only [Matrix.map_apply, ellipsoidCutShape, Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]
  change _ = ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) *
    ((Q i j : ℝ) - ((2 / ((n : ℝ) + 1)) / (gr ⬝ᵥ (Qr *ᵥ gr))) * ((Qr *ᵥ gr) i * (Qr *ᵥ gr) j))
  rw [← hDot, ← hV, ← hV]

private def shapeEllipsoid {n : ℕ} (c : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n → ℝ) :=
  {x | (x - c) ⬝ᵥ (Q⁻¹ *ᵥ (x - c)) ≤ 1}

private theorem factor_inverse_quadratic {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0)
    (u : Fin n → ℝ) : (B *ᵥ u) ⬝ᵥ ((ellipsoidShape B)⁻¹ *ᵥ (B *ᵥ u)) = u ⬝ᵥ u := by
  have hUnit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have hCancel : B⁻¹ *ᵥ (B *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hUnit, Matrix.one_mulVec]
  rw [ellipsoidShape, Matrix.mul_inv_rev, ← Matrix.mulVec_mulVec, hCancel]
  rw [Matrix.dotProduct_mulVec, ← Matrix.transpose_nonsing_inv B, Matrix.vecMul_transpose, hCancel]

private theorem factor_ellipsoid_eq_shape_ellipsoid {n : ℕ} (c : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.det ≠ 0) : factorEllipsoid c B = shapeEllipsoid c (ellipsoidShape B) := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    change _ ⬝ᵥ ((ellipsoidShape B)⁻¹ *ᵥ _) ≤ 1
    rw [add_sub_cancel_left, factor_inverse_quadratic B hB]
    exact hu
  · intro hx
    let u := B⁻¹ *ᵥ (x - c)
    have hu : B *ᵥ u = x - c := by
      rw [show u = B⁻¹ *ᵥ (x - c) from rfl, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB), Matrix.one_mulVec]
    refine ⟨u, ?_, by rw [hu, add_sub_cancel]⟩
    rw [← factor_inverse_quadratic B hB, hu]
    exact hx

/-- The retained half is contained in the update written directly in terms
of the shape matrix. Thus the factor can be used solely in the proof. -/
private theorem shape_ellipsoid_central_cut_contains {n : ℕ} (hn : 2 ≤ n) (c : Fin n → ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0) (g : Fin n → ℝ) (hg : g ≠ 0) :
    shapeEllipsoid c (ellipsoidShape B) ∩ {x | g ⬝ᵥ x ≤ g ⬝ᵥ c} ⊆
      shapeEllipsoid (ellipsoidCutCenter c (ellipsoidShape B) g) (ellipsoidCutShape (ellipsoidShape B) g) := by
  have h := ellipsoid_central_cut_contains hn c B hB g hg
  rw [factor_ellipsoid_eq_shape_ellipsoid c B hB,
    factor_ellipsoid_eq_shape_ellipsoid _ (ellipsoidCutFactor B g) (ellipsoid_cut_factor_det_ne_zero hn B hB g hg),
    ellipsoid_cut_shape_eq hn B hB g hg] at h
  exact h

private theorem axis_decomposition_norm {n : ℕ} (a : Fin n → ℝ) (hUnit : a ⬝ᵥ a = 1) (v : Fin n → ℝ) :
    let t := a ⬝ᵥ v
    let z := v - t • a
    t ^ 2 + z ⬝ᵥ z = v ⬝ᵥ v := by
  let t := a ⬝ᵥ v
  have hComm : v ⬝ᵥ a = t := dotProduct_comm _ _
  change t ^ 2 + (v - t • a) ⬝ᵥ (v - t • a) = v ⬝ᵥ v
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, hUnit, hComm, t]
  ring

/-- Quadratic bounds on the new shape control the growth and possible loss
of precision before a rounded update. -/
private theorem ellipsoid_cut_shape_quadratic_bounds {n : ℕ} (hn : 2 ≤ n) (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.det ≠ 0) (g : Fin n → ℝ) (hg : g ≠ 0) (v : Fin n → ℝ) :
    let Q := ellipsoidShape B
    let Q' := ellipsoidCutShape Q g
    cutAxisRatio n ^ 2 * (v ⬝ᵥ (Q *ᵥ v)) ≤ v ⬝ᵥ (Q' *ᵥ v) ∧
      v ⬝ᵥ (Q' *ᵥ v) ≤ cutTransverseSquared n * (v ⬝ᵥ (Q *ᵥ v)) := by
  let a := ellipsoidCutNormal B g
  let Q := ellipsoidShape B
  let Q' := ellipsoidCutShape Q g
  let p := cutAxisRatio n
  let q := Real.sqrt (cutTransverseSquared n)
  let u := Bᵀ *ᵥ v
  let t := a ⬝ᵥ u
  let z := u - t • a
  have hUnit : a ⬝ᵥ a = 1 := ellipsoid_cut_normal_unit B hB g hg
  have hα : p ^ 2 ≤ cutTransverseSquared n := by
    have h := cut_squared_axis_difference n hn
    have hPos : 0 ≤ cutTransverseSquared n * (2 / ((n : ℝ) + 1)) :=
      mul_nonneg (cut_transverse_squared_pos n hn).le (by positivity)
    change p ^ 2 - cutTransverseSquared n = _ at h
    linarith
  have hOld := ellipsoid_shape_quadratic B v
  change v ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ u at hOld
  have hNew : v ⬝ᵥ (Q' *ᵥ v) = p ^ 2 * t ^ 2 + cutTransverseSquared n * (z ⬝ᵥ z) := by
    dsimp only [Q']
    rw [← ellipsoid_cut_shape_eq hn B hB g hg, ellipsoid_shape_quadratic, ellipsoidCutFactor,
      Matrix.transpose_mul, ← Matrix.mulVec_mulVec, normalizedCutFactor, axis_scale_matrix_transpose]
    change (axisScaleMatrix a p q *ᵥ u) ⬝ᵥ (axisScaleMatrix a p q *ᵥ u) = _
    rw [axis_scale_perpendicular_norm a hUnit, show q ^ 2 = cutTransverseSquared n from
      Real.sq_sqrt (cut_transverse_squared_pos n hn).le]
  have hZ : 0 ≤ z ⬝ᵥ z := by
    unfold dotProduct
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hSplit : t ^ 2 + z ⬝ᵥ z = u ⬝ᵥ u := axis_decomposition_norm a hUnit u
  change p ^ 2 * (v ⬝ᵥ (Q *ᵥ v)) ≤ v ⬝ᵥ (Q' *ᵥ v) ∧
    v ⬝ᵥ (Q' *ᵥ v) ≤ cutTransverseSquared n * (v ⬝ᵥ (Q *ᵥ v))
  rw [hOld, hNew, ← hSplit, mul_add, mul_add]
  exact ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_right hα hZ),
    add_le_add (mul_le_mul_of_nonneg_right hα (sq_nonneg _)) le_rfl⟩

end BoundedWeights.ExactLP
