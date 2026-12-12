module

public import Solution.Optimization.ExactLP.Slack.EllipsoidShapeRounding
import all Solution.Optimization.ExactLP.Slack.EllipsoidShapeRounding
import Solution.Optimization.ExactLP.Imports
import Mathlib.Analysis.Matrix.Spectrum

/-! # Determinant contraction after a rounded central cut -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset
open scoped Matrix

private theorem det_le_of_symmetric_quadratic_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hSym : Aᵀ = A) (M : ℝ) (hNonneg : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x))
    (hUpper : ∀ x : Fin n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ M * (x ⬝ᵥ x)) :
    A.det ≤ M ^ n := by
  have hHermitian : A.IsHermitian := by
    change Aᴴ = A
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hSym]
  have hEigen (i : Fin n) : 0 ≤ hHermitian.eigenvalues i ∧ hHermitian.eigenvalues i ≤ M := by
    let v : Fin n → ℝ := ⇑(hHermitian.eigenvectorBasis i)
    have hv : v ≠ 0 := by
      intro hv0
      apply (hHermitian.eigenvectorBasis.toBasis.ne_zero i)
      exact WithLp.ofLp_injective 2 hv0
    have hVNonneg : 0 ≤ v ⬝ᵥ v := by
      unfold dotProduct
      exact sum_nonneg fun _ _ => mul_self_nonneg _
    have hVPos : 0 < v ⬝ᵥ v := lt_of_le_of_ne hVNonneg (fun h => hv (dotProduct_self_eq_zero.mp h.symm))
    have hEval : A *ᵥ v = hHermitian.eigenvalues i • v := hHermitian.mulVec_eigenvectorBasis i
    have hLo := hNonneg v
    have hHi := hUpper v
    rw [hEval, dotProduct_smul, smul_eq_mul] at hLo hHi
    exact ⟨nonneg_of_mul_nonneg_left hLo hVPos, le_of_mul_le_mul_right hHi hVPos⟩
  rw [hHermitian.det_eq_prod_eigenvalues]
  calc
    _ ≤ ∏ _ : Fin n, M := prod_le_prod₀ (fun i _ => (hEigen i).1) (fun i _ => (hEigen i).2)
    _ = _ := by simp only [prod_const, card_univ, Fintype.card_fin]

private theorem quadratic_congruence {n : ℕ} (C A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ ((C * A * Cᵀ) *ᵥ x) = (Cᵀ *ᵥ x) ⬝ᵥ (A *ᵥ (Cᵀ *ᵥ x)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- A relative upper bound in quadratic-form order yields the corresponding
nth-power upper bound on the determinant. -/
private theorem det_le_of_relative_quadratic_bound {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0) (A : Matrix (Fin n) (Fin n) ℝ)
    (hSym : Aᵀ = A) (M : ℝ) (hNonneg : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x))
    (hUpper : ∀ x : Fin n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ M * (x ⬝ᵥ (ellipsoidShape B *ᵥ x))) :
    A.det ≤ M ^ n * (ellipsoidShape B).det := by
  let C := B⁻¹
  let W := C * A * Cᵀ
  have hInv : C * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB)
  have hSymW : Wᵀ = W := by
    simp only [W, Matrix.transpose_mul, Matrix.transpose_transpose, hSym, Matrix.mul_assoc]
  have hWUpper (x : Fin n → ℝ) : x ⬝ᵥ (W *ᵥ x) ≤ M * (x ⬝ᵥ x) := by
    have hNorm : (Cᵀ *ᵥ x) ⬝ᵥ (ellipsoidShape B *ᵥ (Cᵀ *ᵥ x)) = x ⬝ᵥ x := by
      rw [ellipsoid_shape_quadratic, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hInv,
        Matrix.transpose_one, Matrix.one_mulVec]
    change x ⬝ᵥ ((C * A * Cᵀ) *ᵥ x) ≤ _
    rw [quadratic_congruence, ← hNorm]
    exact hUpper (Cᵀ *ᵥ x)
  have hWLow (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ (W *ᵥ x) := by
    change 0 ≤ x ⬝ᵥ ((C * A * Cᵀ) *ᵥ x)
    rw [quadratic_congruence]
    exact hNonneg (Cᵀ *ᵥ x)
  have hDet := det_le_of_symmetric_quadratic_bound W hSymW M hWLow hWUpper
  have hDetInv : C.det * B.det = 1 := by
    rw [← Matrix.det_mul, hInv, Matrix.det_one]
  have hDetRel : W.det * (ellipsoidShape B).det = A.det := by
    calc
      _ = A.det * (C.det * B.det) ^ 2 := by
        dsimp only [W]
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ellipsoid_shape_det]
        ring
      _ = _ := by rw [hDetInv, one_pow, mul_one]
  rw [← hDetRel]
  exact mul_le_mul_of_nonneg_right hDet (by rw [ellipsoid_shape_det]; exact sq_nonneg _)

private theorem rounded_cut_log_budget (n : ℕ) (η : ℝ) (hη : 0 ≤ η)
    (hBudget : (3 : ℝ) * n * η ≤ 1 / (2 * ((n : ℝ) + 1))) :
    (1 + η) ^ (3 * n) * Real.exp (-(1 : ℝ) / ((n : ℝ) + 1)) ≤
      Real.exp (-(1 : ℝ) / (2 * ((n : ℝ) + 1))) := by
  have hBase : 0 < 1 + η := by linarith
  have hExp : (1 + η) ^ (3 * n) ≤ Real.exp ((3 : ℝ) * n * η) := by
    apply Real.le_exp_of_log_le
    rw [Real.log_pow]
    have h := Real.log_le_sub_one_of_pos hBase
    have hLog : Real.log (1 + η) ≤ η := by linarith
    push_cast
    exact mul_le_mul_of_nonneg_left hLog (by positivity)
  have hDen : (n : ℝ) + 1 ≠ 0 := (by positivity : 0 < (n : ℝ) + 1).ne'
  calc
    _ ≤ Real.exp ((3 : ℝ) * n * η) * Real.exp (-(1 : ℝ) / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right hExp (Real.exp_nonneg _)
    _ = Real.exp ((3 : ℝ) * n * η + (-(1 : ℝ) / ((n : ℝ) + 1))) := by rw [Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hEq : (1 : ℝ) / (2 * ((n : ℝ) + 1)) + (-(1 : ℝ) / ((n : ℝ) + 1)) =
          -(1 : ℝ) / (2 * ((n : ℝ) + 1)) := by field_simp [hDen]; ring
      rw [← hEq]
      exact add_le_add hBudget le_rfl

/-- A rounded central step still contains the retained half and contracts
the determinant. The error budgets apply to the center and to the matrix
after center inflation, respectively. -/
private theorem rounded_central_cut_contains_and_contracts {n : ℕ} (hn : 2 ≤ n) (c c' : Fin n → ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0) (g : Fin n → ℝ) (hg : g ≠ 0)
    (σ η ε : ℝ) (hσ : 0 < σ) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : Sᵀ = S)
    (hBudget : (3 : ℝ) * n * η ≤ 1 / (2 * ((n : ℝ) + 1))) :
    let Q := ellipsoidShape B
    let exactCenter := ellipsoidCutCenter c Q g
    let cutShape := ellipsoidCutShape Q g
    let inflated := (1 + η) ^ 2 • cutShape
    let rounded := outwardRoundedShape S ε
    (∀ x : Fin n → ℝ, σ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (cutShape *ᵥ x)) →
    (exactCenter - c') ⬝ᵥ (exactCenter - c') ≤ σ * η ^ 2 →
    (∀ i j, |S i j - inflated i j| ≤ ε) →
    2 * (n : ℝ) * ε ≤ ((1 + η) ^ 2 * σ) * η →
    roundedᵀ = rounded ∧ rounded.det ≠ 0 ∧
      shapeEllipsoid c Q ∩ {x | g ⬝ᵥ x ≤ g ⬝ᵥ c} ⊆ shapeEllipsoid c' rounded ∧
      rounded.det ≤ Real.exp (-(1 : ℝ) / (2 * ((n : ℝ) + 1))) * Q.det ∧
      ∀ x : Fin n → ℝ, x ⬝ᵥ (cutShape *ᵥ x) ≤ x ⬝ᵥ (rounded *ᵥ x) ∧
        x ⬝ᵥ (rounded *ᵥ x) ≤ (1 + η) ^ 3 * (x ⬝ᵥ (cutShape *ᵥ x)) := by
  let Q := ellipsoidShape B
  let cCut := ellipsoidCutCenter c Q g
  let QCut := ellipsoidCutShape Q g
  let BCut := ellipsoidCutFactor B g
  let α := 1 + η
  let rho := α ^ 2 * σ
  let inflated := α ^ 2 • QCut
  let BInflated := α • BCut
  let rounded := outwardRoundedShape S ε
  have hα : 0 < α := by dsimp only [α]; linarith
  have hrho : 0 < rho := mul_pos (pow_pos hα _) hσ
  have hBCut : BCut.det ≠ 0 := ellipsoid_cut_factor_det_ne_zero hn B hB g hg
  have hQCut : ellipsoidShape BCut = QCut := ellipsoid_cut_shape_eq hn B hB g hg
  have hShape : ellipsoidShape BInflated = inflated := by
    dsimp only [BInflated, inflated]
    rw [← hQCut, ellipsoidShape, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← pow_two, ellipsoidShape]
  have hBInflated : BInflated.det ≠ 0 := by
    dsimp only [BInflated]
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hα.ne') hBCut
  have hInflated : inflatedᵀ = inflated := by
    rw [← hShape, ellipsoidShape, Matrix.transpose_mul, Matrix.transpose_transpose]
  dsimp only
  intro hLower hOffset hError hInflateBudget
  have hLower' (x : Fin n → ℝ) : rho * (x ⬝ᵥ x) ≤ x ⬝ᵥ (inflated *ᵥ x) := by
    dsimp only [rho, inflated]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hLower x) (sq_nonneg _)
  have hCut := shape_ellipsoid_central_cut_contains hn c B hB g hg
  have hShift : shapeEllipsoid cCut QCut ⊆ shapeEllipsoid c' inflated := by
    have hShifted := shifted_center_ellipsoid_contains cCut c' BCut hBCut σ η hη
      (by simpa only [hQCut] using hLower) hOffset
    simpa only [hQCut, inflated, α] using hShifted
  obtain ⟨hRounded, hDet, hContain, hUpper⟩ :=
    outward_rounded_shape_contains c' inflated S ε rho hε hrho hError hInflated hS hLower'
  have hBudget' : 2 * (n : ℝ) * ε / rho ≤ η :=
    (div_le_iff₀ hrho).mpr (by simpa only [mul_comm η rho] using hInflateBudget)
  have hUpper' (x : Fin n → ℝ) : x ⬝ᵥ (rounded *ᵥ x) ≤ α * (x ⬝ᵥ (inflated *ᵥ x)) := by
    have hN : 0 ≤ x ⬝ᵥ (inflated *ᵥ x) := by
      rw [← hShape, ellipsoid_shape_quadratic]
      unfold dotProduct
      exact sum_nonneg fun _ _ => mul_self_nonneg _
    exact (hUpper x).trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hBudget') hN)
  have hNonneg (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ (rounded *ᵥ x) := by
    have hN : 0 ≤ x ⬝ᵥ x := by unfold dotProduct; exact sum_nonneg fun _ _ => mul_self_nonneg _
    exact ((mul_nonneg hrho.le hN).trans (hLower' x)).trans
      (outward_rounded_shape_quadratic_bounds inflated S ε hε hError x).1
  have hDetBound := det_le_of_relative_quadratic_bound BInflated hBInflated rounded hRounded α hNonneg
    (by simpa only [hShape] using hUpper')
  rw [hShape] at hDetBound
  have hDetScale : inflated.det = α ^ (2 * n) * QCut.det := by
    dsimp only [inflated]
    rw [Matrix.det_smul, Fintype.card_fin, ← pow_mul]
  have hDetQ : 0 ≤ Q.det := by
    change 0 ≤ (ellipsoidShape B).det
    rw [ellipsoid_shape_det]
    exact sq_nonneg _
  refine ⟨hRounded, hDet, hCut.trans (hShift.trans hContain), ?_, ?_⟩
  · calc
      rounded.det ≤ α ^ n * inflated.det := hDetBound
      _ = α ^ (3 * n) * QCut.det := by
        rw [hDetScale, ← mul_assoc, ← pow_add, show n + 2 * n = 3 * n by omega]
      _ ≤ α ^ (3 * n) * (Real.exp (-(1 : ℝ) / ((n : ℝ) + 1)) * Q.det) :=
        mul_le_mul_of_nonneg_left (ellipsoid_cut_shape_det_le hn B hB g hg) (pow_nonneg hα.le _)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (rounded_cut_log_budget n η hη hBudget) hDetQ
  · intro x
    have hScale : x ⬝ᵥ (inflated *ᵥ x) = α ^ 2 * (x ⬝ᵥ (QCut *ᵥ x)) := by
      dsimp only [inflated]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hCutNonneg : 0 ≤ x ⬝ᵥ (QCut *ᵥ x) := by
      rw [← hQCut, ellipsoid_shape_quadratic]
      exact sum_nonneg fun _ _ => mul_self_nonneg _
    constructor
    · calc
        x ⬝ᵥ (QCut *ᵥ x) ≤ α ^ 2 * (x ⬝ᵥ (QCut *ᵥ x)) :=
          le_mul_of_one_le_left hCutNonneg (one_le_pow₀ (le_add_of_nonneg_right hη))
        _ = x ⬝ᵥ (inflated *ᵥ x) := hScale.symm
        _ ≤ x ⬝ᵥ (rounded *ᵥ x) :=
          (outward_rounded_shape_quadratic_bounds inflated S ε hε hError x).1
    · calc
        x ⬝ᵥ (rounded *ᵥ x) ≤ α * (x ⬝ᵥ (inflated *ᵥ x)) := hUpper' x
        _ = α ^ 3 * (x ⬝ᵥ (QCut *ᵥ x)) := by rw [hScale]; ring

end BoundedWeights.ExactLP
