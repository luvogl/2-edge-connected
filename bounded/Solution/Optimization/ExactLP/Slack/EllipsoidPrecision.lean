module

public import Solution.Optimization.ExactLP.Slack.EllipsoidDyadicRounding
import all Solution.Optimization.ExactLP.Slack.EllipsoidDyadicRounding
import Solution.Optimization.ExactLP.Imports
import Mathlib.Analysis.Matrix.Spectrum

/-! # Uniform precision throughout the ellipsoid loop -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset
open scoped Matrix

private theorem shape_factor_of_uniform_lower_bound {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (hSym : Qᵀ = Q) (σ : ℝ) (hσ : 0 < σ)
    (hLower : ∀ x : Fin n → ℝ, σ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x)) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, B.det ≠ 0 ∧ ellipsoidShape B = Q := by
  have hH : Q.IsHermitian := by
    change Qᴴ = Q
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hSym]
  let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i))
  have hEigen (i : Fin n) : 0 ≤ hH.eigenvalues i := by
    let e := hH.eigenvectorBasis i
    let v : Fin n → ℝ := ⇑e
    have hNorm : 0 ≤ v ⬝ᵥ v := by
      exact sum_nonneg fun _ _ => mul_self_nonneg _
    have hQ := (mul_nonneg hσ.le hNorm).trans (hLower v)
    have hVal : hH.eigenvalues i = v ⬝ᵥ (Q *ᵥ v) := by
      simpa only [RCLike.re_to_real, star_trivial, v, e] using hH.eigenvalues_eq i
    exact hVal ▸ hQ
  have hD : D * D = Matrix.diagonal hH.eigenvalues := by
    dsimp only [D]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← pow_two, Real.sq_sqrt (hEigen i)]
  have hSpec : Q = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    have he := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at he
    change Q = U * Matrix.diagonal hH.eigenvalues * star U at he
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at he
  have hShape : ellipsoidShape (U * D) = Q := by
    rw [ellipsoidShape, Matrix.transpose_mul, show Dᵀ = D from Matrix.diagonal_transpose _,
      ← Matrix.mul_assoc, Matrix.mul_assoc U D D, hD, ← hSpec]
  refine ⟨U * D, ?_, hShape⟩
  have hQDet := det_ne_zero_of_uniform_quadratic_lower Q σ hσ hLower
  rw [← hShape, ellipsoid_shape_det] at hQDet
  exact fun hZero => hQDet (by rw [hZero, zero_pow (by decide : 2 ≠ 0)])

private def ellipsoidInflationExponent (n : ℕ) : ℕ := 2 * n + 4

private def ellipsoidInflation (n : ℕ) : ℚ := (dyadicGrid (ellipsoidInflationExponent n))⁻¹

private def ellipsoidGridExponent (n steps : ℕ) : ℕ :=
  2 * (steps + 1) + ellipsoidInflationExponent n + (n + 1)

private noncomputable def inverseDyadic (k : ℕ) : ℝ := ((2 : ℝ) ^ k)⁻¹

private theorem inverse_dyadic_pos (k : ℕ) : 0 < inverseDyadic k := by
  unfold inverseDyadic
  positivity

private theorem inverse_dyadic_antitone : Antitone inverseDyadic := by
  intro a b hab
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hab)

private theorem inverse_dyadic_add (a b : ℕ) :
    inverseDyadic (a + b) = inverseDyadic a * inverseDyadic b := by
  simp only [inverseDyadic, pow_add]
  field_simp

private theorem dyadic_grid_inv_cast (k : ℕ) :
    ((dyadicGrid k : ℚ) : ℝ)⁻¹ = inverseDyadic k := by
  simp only [dyadicGrid, Rat.cast_pow, Rat.cast_ofNat, inverseDyadic]

private theorem ellipsoid_inflation_cast (n : ℕ) :
    (ellipsoidInflation n : ℝ) = inverseDyadic (ellipsoidInflationExponent n) := by
  rw [ellipsoidInflation, Rat.cast_inv, dyadic_grid_inv_cast]

private theorem ellipsoid_inflation_nonneg (n : ℕ) : 0 ≤ ellipsoidInflation n :=
  inv_nonneg.mpr (dyadic_grid_pos _).le

private theorem ellipsoid_inflation_le_quarter (n : ℕ) : (ellipsoidInflation n : ℝ) ≤ 1 / 4 := by
  rw [ellipsoid_inflation_cast]
  calc
    _ ≤ inverseDyadic 2 := inverse_dyadic_antitone (by unfold ellipsoidInflationExponent; omega)
    _ = _ := by norm_num [inverseDyadic]

private theorem ellipsoid_inflation_budget (n : ℕ) :
    (3 : ℝ) * n * (ellipsoidInflation n : ℝ) ≤ 1 / (2 * ((n : ℝ) + 1)) := by
  have hN : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))
  have hProd : (n : ℝ) * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n :=
    mul_le_mul (by linarith) hN (by positivity) (by positivity)
  rw [ellipsoid_inflation_cast, inverseDyadic, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    (3 : ℝ) * n * (2 * ((n : ℝ) + 1)) = 6 * ((n : ℝ) * ((n : ℝ) + 1)) := by ring
    _ ≤ 6 * ((2 : ℝ) ^ n * (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hProd (by norm_num)
    _ ≤ 16 * ((2 : ℝ) ^ n * (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 1 * (2 : ℝ) ^ ellipsoidInflationExponent n := by
      rw [ellipsoidInflationExponent, pow_add, two_mul, pow_add]
      norm_num
      ring

private noncomputable def ellipsoidShapeLower (step : ℕ) : ℝ := inverseDyadic (2 * step)

private noncomputable def ellipsoidShapeUpper (outerExponent step : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * (outerExponent + step))

private theorem ellipsoid_shape_lower_succ (step : ℕ) :
    ellipsoidShapeLower (step + 1) = (1 / 4) * ellipsoidShapeLower step := by
  rw [ellipsoidShapeLower, Nat.mul_succ, inverse_dyadic_add, ellipsoidShapeLower, mul_comm]
  norm_num [inverseDyadic]

private theorem ellipsoid_shape_upper_succ (outerExponent step : ℕ) :
    ellipsoidShapeUpper outerExponent (step + 1) = 4 * ellipsoidShapeUpper outerExponent step := by
  rw [ellipsoidShapeUpper, ← Nat.add_assoc, Nat.mul_succ, pow_add, ellipsoidShapeUpper, mul_comm]
  norm_num

private theorem ellipsoid_grid_error_budgets {n t step : ℕ} (hn : 0 < n) (hstep : step ≤ t) :
    let η : ℝ := (ellipsoidInflation n : ℝ)
    let ε : ℝ := ((dyadicGrid (ellipsoidGridExponent n t) : ℚ) : ℝ)⁻¹
    let σ := ellipsoidShapeLower (step + 1)
    (n : ℝ) * ε ^ 2 ≤ σ * η ^ 2 ∧ 2 * (n : ℝ) * ε ≤ ((1 + η) ^ 2 * σ) * η := by
  dsimp only
  let η : ℝ := (ellipsoidInflation n : ℝ)
  let ε : ℝ := ((dyadicGrid (ellipsoidGridExponent n t) : ℚ) : ℝ)⁻¹
  let σ := ellipsoidShapeLower (step + 1)
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hη : 0 ≤ η := by dsimp only [η]; exact_mod_cast ellipsoid_inflation_nonneg n
  have hσ : 0 < σ := inverse_dyadic_pos _
  have hσOne : σ ≤ 1 := by
    have h := inverse_dyadic_antitone (show 0 ≤ 2 * (step + 1) by omega)
    change inverseDyadic (2 * (step + 1)) ≤ 1
    simpa only [inverseDyadic, pow_zero, inv_one] using h
  have hε : 0 ≤ ε := by dsimp only [ε]; rw [dyadic_grid_inv_cast]; exact (inverse_dyadic_pos _).le
  have hTwoN : (2 : ℝ) * n ≤ (2 : ℝ) ^ (n + 1) := by
    have hnPow : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hnPow (by norm_num)
  have hGrid : ε ≤ σ * η * ((2 : ℝ) ^ (n + 1))⁻¹ := by
    dsimp only [ε, σ, η]
    rw [dyadic_grid_inv_cast, ellipsoid_inflation_cast, ellipsoidShapeLower, ← show
      inverseDyadic (n + 1) = ((2 : ℝ) ^ (n + 1))⁻¹ from rfl, ← inverse_dyadic_add, ← inverse_dyadic_add]
    apply inverse_dyadic_antitone
    unfold ellipsoidGridExponent
    omega
  have hScaled : 2 * (n : ℝ) * ε ≤ σ * η := by
    calc
      _ ≤ ((2 : ℝ) ^ (n + 1)) * ε := mul_le_mul_of_nonneg_right hTwoN hε
      _ ≤ ((2 : ℝ) ^ (n + 1)) * (σ * η * ((2 : ℝ) ^ (n + 1))⁻¹) :=
        mul_le_mul_of_nonneg_left hGrid (by positivity)
      _ = _ := by
        rw [mul_comm ((2 : ℝ) ^ (n + 1)), mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  have hScaled' : (n : ℝ) * ε ≤ σ * η := by
    nlinarith only [hScaled, mul_nonneg (show 0 ≤ (n : ℝ) by positivity) hε]
  refine ⟨?_, ?_⟩
  · have hE : ε ≤ σ * η := (le_mul_of_one_le_left hε hnR).trans hScaled'
    calc
      (n : ℝ) * ε ^ 2 = ((n : ℝ) * ε) * ε := by ring
      _ ≤ (σ * η) * (σ * η) := mul_le_mul hScaled' hE hε (mul_nonneg hσ.le hη)
      _ = σ * (σ * η ^ 2) := by ring
      _ ≤ 1 * (σ * η ^ 2) := mul_le_mul_of_nonneg_right hσOne (mul_nonneg hσ.le (sq_nonneg _))
      _ = _ := one_mul _
  · have hInfl : 1 ≤ (1 + η) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right hη)
    change 2 * (n : ℝ) * ε ≤ ((1 + η) ^ 2 * σ) * η
    rw [mul_assoc ((1 + η) ^ 2)]
    exact hScaled.trans (le_mul_of_one_le_left (mul_nonneg hσ.le hη) hInfl)

private theorem cut_axis_ratio_sq_ge_quarter {n : ℕ} (hn : 2 ≤ n) :
    (1 / 4 : ℝ) ≤ cutAxisRatio n ^ 2 := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h : (1 / 2 : ℝ) ≤ cutAxisRatio n := by
    unfold cutAxisRatio
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  simpa only [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] using pow_le_pow_left₀ (by norm_num) h 2

private theorem cut_transverse_sq_le_four_thirds {n : ℕ} (hn : 2 ≤ n) :
    cutTransverseSquared n ≤ (4 / 3 : ℝ) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hPow := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hnR 2
  unfold cutTransverseSquared
  exact (div_le_iff₀ (by linarith)).mpr (by linarith)

private structure EllipsoidShapeBounds {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (outerExponent step : ℕ) : Prop where
  symmetric : Qᵀ = Q
  lower : ∀ x : Fin n → ℝ, ellipsoidShapeLower step * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x)
  upper : ∀ x : Fin n → ℝ, x ⬝ᵥ (Q *ᵥ x) ≤ ellipsoidShapeUpper outerExponent step * (x ⬝ᵥ x)

private theorem EllipsoidShapeBounds.det_ne_zero {n outer step : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (h : EllipsoidShapeBounds Q outer step) : Q.det ≠ 0 :=
  det_ne_zero_of_uniform_quadratic_lower Q _ (inverse_dyadic_pos _) h.lower

private theorem EllipsoidShapeBounds.quadratic_nonneg {n outer step : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (h : EllipsoidShapeBounds Q outer step) (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ (Q *ᵥ x) :=
  (mul_nonneg (inverse_dyadic_pos _).le (sum_nonneg fun _ _ => mul_self_nonneg _)).trans (h.lower x)

/-- The same grid works at every prescribed step, and each rounded update
preserves the lower and upper quadratic bounds for the following step. -/
private theorem fixed_grid_cut_correct {n : ℕ} (hn : 2 ≤ n) (outer steps j : ℕ) (hj : j ≤ steps)
    (c : Fin n → ℚ) (Q : Matrix (Fin n) (Fin n) ℚ) (g : Fin n → ℚ) (hg : g ≠ 0)
    (hQ : EllipsoidShapeBounds (Q.map (Rat.cast : ℚ → ℝ)) outer j) :
    let k := ellipsoidGridExponent n steps
    let Qr := Q.map (Rat.cast : ℚ → ℝ)
    let cr := fun i => (c i : ℝ)
    let gr := fun i => (g i : ℝ)
    let newC := fun i => (dyadicCutCenter k c Q g i : ℝ)
    let newQ := (dyadicRoundedCutShape k (ellipsoidInflation n) Q g).map (Rat.cast : ℚ → ℝ)
    EllipsoidShapeBounds newQ outer (j + 1) ∧
      shapeEllipsoid cr Qr ∩ {x | gr ⬝ᵥ x ≤ gr ⬝ᵥ cr} ⊆ shapeEllipsoid newC newQ ∧
      newQ.det ≤ Real.exp (-(1 : ℝ) / (2 * ((n : ℝ) + 1))) * Qr.det := by
  let k := ellipsoidGridExponent n steps
  let Qr := Q.map (Rat.cast : ℚ → ℝ)
  let gr := fun i => (g i : ℝ)
  let η := ellipsoidInflation n
  let σ := ellipsoidShapeLower (j + 1)
  obtain ⟨B, hB, hMatch⟩ := shape_factor_of_uniform_lower_bound Qr hQ.symmetric _
    (inverse_dyadic_pos _) hQ.lower
  have hgR : gr ≠ 0 := by
    intro h
    apply hg
    funext i
    have hi : (g i : ℝ) = 0 := congrFun h i
    exact_mod_cast hi
  have hOldNonneg := hQ.quadratic_nonneg
  have hExact (x : Fin n → ℝ) := ellipsoid_cut_shape_quadratic_bounds hn B hB gr hgR x
  have hLower (x : Fin n → ℝ) : σ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (ellipsoidCutShape (ellipsoidShape B) gr *ᵥ x) := by
    calc
      _ = (1 / 4 : ℝ) * (ellipsoidShapeLower j * (x ⬝ᵥ x)) := by
        change ellipsoidShapeLower (j + 1) * (x ⬝ᵥ x) = _
        rw [ellipsoid_shape_lower_succ, mul_assoc]
      _ ≤ (1 / 4 : ℝ) * (x ⬝ᵥ (ellipsoidShape B *ᵥ x)) := by
        rw [hMatch]
        exact mul_le_mul_of_nonneg_left (hQ.lower x) (by norm_num)
      _ ≤ cutAxisRatio n ^ 2 * (x ⬝ᵥ (ellipsoidShape B *ᵥ x)) := by
        rw [hMatch]
        exact mul_le_mul_of_nonneg_right (cut_axis_ratio_sq_ge_quarter hn) (hOldNonneg x)
      _ ≤ _ := (hExact x).1
  obtain ⟨hCenterGrid, hShapeGrid⟩ := ellipsoid_grid_error_budgets (by omega : 0 < n) hj
  obtain ⟨hSym, _, hContain, hDrop, hRound⟩ :=
    dyadic_rounded_cut_correct hn k η (ellipsoid_inflation_nonneg n) c Q g hg B hB hMatch.symm σ
      (inverse_dyadic_pos _) hLower (ellipsoid_inflation_budget n) hCenterGrid hShapeGrid
  rw [hMatch] at hContain hDrop hRound hLower
  refine ⟨⟨hSym, fun x => (hLower x).trans (hRound x).1, ?_⟩, hContain, hDrop⟩
  intro x
  rw [hMatch] at hExact
  let Qnew := (dyadicRoundedCutShape k η Q g).map (Rat.cast : ℚ → ℝ)
  change x ⬝ᵥ (Qnew *ᵥ x) ≤ ellipsoidShapeUpper outer (j + 1) * (x ⬝ᵥ x)
  have hInfl : (1 + (η : ℝ)) ^ 3 ≤ (5 / 4 : ℝ) ^ 3 := by
    have hEta := ellipsoid_inflation_le_quarter n
    have hEtaZero : 0 ≤ (η : ℝ) := by dsimp only [η]; exact_mod_cast ellipsoid_inflation_nonneg n
    exact pow_le_pow_left₀ (by linarith) (by dsimp only [η]; linarith only [hEta]) 3
  have hCoeff : (1 + (η : ℝ)) ^ 3 * cutTransverseSquared n ≤ 4 := by
    calc
      _ ≤ (5 / 4 : ℝ) ^ 3 * (4 / 3 : ℝ) :=
        mul_le_mul hInfl (cut_transverse_sq_le_four_thirds hn)
          (cut_transverse_squared_pos n hn).le (by norm_num)
      _ ≤ _ := by norm_num
  have hInflZero : 0 ≤ (1 + (η : ℝ)) ^ 3 := by
    have h : 0 ≤ (η : ℝ) := by dsimp only [η]; exact_mod_cast ellipsoid_inflation_nonneg n
    positivity
  calc
    _ ≤ (1 + (η : ℝ)) ^ 3 * (x ⬝ᵥ (ellipsoidCutShape Qr gr *ᵥ x)) := (hRound x).2
    _ ≤ (1 + (η : ℝ)) ^ 3 * (cutTransverseSquared n * (x ⬝ᵥ (Qr *ᵥ x))) :=
      mul_le_mul_of_nonneg_left (hExact x).2 hInflZero
    _ ≤ 4 * (x ⬝ᵥ (Qr *ᵥ x)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hCoeff (hOldNonneg x)
    _ ≤ 4 * (ellipsoidShapeUpper outer j * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left (hQ.upper x) (by norm_num)
    _ = _ := by rw [ellipsoid_shape_upper_succ, mul_assoc]

end BoundedWeights.ExactLP
