module

public import Solution.Optimization.ExactLP.Slack.EllipsoidRoundedCut
import all Solution.Optimization.ExactLP.Slack.EllipsoidRoundedCut
import Solution.Optimization.ExactLP.Imports
import Mathlib.Data.Nat.Sqrt

/-! # Dyadic rounding for the rational ellipsoid update -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open scoped Matrix

private def dyadicGrid (k : ℕ) : ℚ := (2 : ℚ) ^ k

private def dyadicFloor (k : ℕ) (q : ℚ) : ℚ :=
  (⌊dyadicGrid k * q⌋ : ℤ) / dyadicGrid k

private def dyadicSqrtFloor (k : ℕ) (q : ℚ) : ℚ :=
  (Nat.sqrt (⌊dyadicGrid k ^ 2 * q⌋ : ℤ).toNat : ℚ) / dyadicGrid k

private theorem dyadic_grid_pos (k : ℕ) : 0 < dyadicGrid k := by
  unfold dyadicGrid
  positivity

private theorem dyadic_floor_error (k : ℕ) (q : ℚ) :
    0 ≤ q - dyadicFloor k q ∧ q - dyadicFloor k q < (dyadicGrid k)⁻¹ := by
  let D := dyadicGrid k
  have hD : 0 < D := dyadic_grid_pos k
  have hLo : (⌊D * q⌋ : ℚ) ≤ D * q := Int.floor_le _
  have hHi : D * q < (⌊D * q⌋ : ℚ) + 1 := Int.lt_floor_add_one _
  change 0 ≤ q - (⌊D * q⌋ : ℤ) / D ∧ q - (⌊D * q⌋ : ℤ) / D < D⁻¹
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ hD).mpr (by rwa [mul_comm q D])), ?_⟩
  rw [inv_eq_one_div, lt_div_iff₀ hD, sub_mul, div_mul_cancel₀ _ hD.ne', mul_comm q D]
  exact sub_lt_iff_lt_add.mpr (by simpa only [add_comm] using hHi)

private theorem dyadic_floor_abs_error_real (k : ℕ) (q : ℚ) :
    |(dyadicFloor k q : ℝ) - (q : ℝ)| ≤ ((dyadicGrid k : ℚ) : ℝ)⁻¹ := by
  obtain ⟨hLo, hHi⟩ := dyadic_floor_error k q
  have hLoReal : (dyadicFloor k q : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast sub_nonneg.mp hLo
  rw [abs_of_nonpos (sub_nonpos.mpr hLoReal), neg_sub]
  exact_mod_cast hHi.le

/-- The natural square root of the scaled floor gives a lower dyadic
approximation to the real square root with error less than one grid unit. -/
private theorem dyadic_sqrt_floor_error_real (k : ℕ) (q : ℚ) (hq : 0 ≤ q) :
    0 ≤ Real.sqrt (q : ℝ) - (dyadicSqrtFloor k q : ℝ) ∧
      Real.sqrt (q : ℝ) - (dyadicSqrtFloor k q : ℝ) < ((dyadicGrid k : ℚ) : ℝ)⁻¹ := by
  let D := dyadicGrid k
  let z : ℤ := ⌊D ^ 2 * q⌋
  let m := z.toNat
  let s := m.sqrt
  have hD : 0 < (D : ℝ) := by exact_mod_cast dyadic_grid_pos k
  have hNonneg : 0 ≤ z := Int.floor_nonneg.mpr (mul_nonneg (sq_nonneg _) hq)
  have hCast : (m : ℤ) = z := Int.toNat_of_nonneg hNonneg
  have hCastReal : (m : ℝ) = (z : ℝ) := by exact_mod_cast hCast
  have hLo : (m : ℝ) ≤ (D : ℝ) ^ 2 * (q : ℝ) := by
    have h : (z : ℚ) ≤ D ^ 2 * q := Int.floor_le _
    have h' : (z : ℝ) ≤ (D : ℝ) ^ 2 * (q : ℝ) := by exact_mod_cast h
    simpa only [hCastReal] using h'
  have hHi : (D : ℝ) ^ 2 * (q : ℝ) < (m : ℝ) + 1 := by
    have h : D ^ 2 * q < (z : ℚ) + 1 := Int.lt_floor_add_one _
    have h' : (D : ℝ) ^ 2 * (q : ℝ) < (z : ℝ) + 1 := by exact_mod_cast h
    simpa only [hCastReal] using h'
  have hSqLo : (s : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast Nat.sqrt_le' m
  have hSqHi : (m : ℝ) + 1 ≤ ((s : ℝ) + 1) ^ 2 := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_succ_sqrt' m)
  have hRoot : Real.sqrt ((D : ℝ) ^ 2 * (q : ℝ)) = (D : ℝ) * Real.sqrt (q : ℝ) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hD.le]
  have hSqrtLo : (s : ℝ) ≤ (D : ℝ) * Real.sqrt (q : ℝ) := by
    rw [← hRoot]
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr (hSqLo.trans hLo)
  have hSqrtHi : (D : ℝ) * Real.sqrt (q : ℝ) < (s : ℝ) + 1 := by
    rw [← hRoot]
    exact (Real.sqrt_lt (by positivity) (by positivity)).mpr (hHi.trans_le hSqHi)
  change 0 ≤ Real.sqrt (q : ℝ) - (((s : ℕ) : ℚ) / D : ℚ) ∧
    Real.sqrt (q : ℝ) - (((s : ℕ) : ℚ) / D : ℚ) < (D : ℝ)⁻¹
  push_cast
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ hD).mpr (by rwa [mul_comm])), ?_⟩
  rw [inv_eq_one_div, lt_div_iff₀ hD]
  rw [sub_mul, div_mul_cancel₀ _ hD.ne', mul_comm (Real.sqrt (q : ℝ))]
  exact sub_lt_iff_lt_add.mpr (by simpa only [add_comm] using hSqrtHi)

private def dyadicSqrtQuotient (k : ℕ) (a b : ℚ) : ℚ :=
  let magnitude := dyadicSqrtFloor k (a ^ 2 / b)
  if a < 0 then -magnitude else magnitude

private theorem dyadic_sqrt_quotient_error (k : ℕ) (a b : ℚ) (hb : 0 < b) :
    |(dyadicSqrtQuotient k a b : ℝ) - (a : ℝ) / Real.sqrt (b : ℝ)| ≤ ((dyadicGrid k : ℚ) : ℝ)⁻¹ := by
  have hRoot : Real.sqrt ((a ^ 2 / b : ℚ) : ℝ) = |(a : ℝ)| / Real.sqrt (b : ℝ) := by
    rw [Rat.cast_div, Rat.cast_pow, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]
  obtain ⟨hLo, hHi⟩ := dyadic_sqrt_floor_error_real k (a ^ 2 / b) (div_nonneg (sq_nonneg _) hb.le)
  rw [hRoot] at hLo hHi
  by_cases ha : a < 0
  · rw [dyadicSqrtQuotient, ite_eq_left ha, Rat.cast_neg]
    have ha' : (a : ℝ) < 0 := by exact_mod_cast ha
    rw [abs_of_neg ha', neg_div] at hLo hHi
    rw [neg_sub_comm, abs_of_nonneg hLo]
    exact hHi.le
  · rw [dyadicSqrtQuotient, ite_eq_right ha]
    have ha' : 0 ≤ (a : ℝ) := by exact_mod_cast le_of_not_gt ha
    rw [abs_of_nonneg ha'] at hLo hHi
    rw [abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp hLo)), neg_sub]
    exact hHi.le

private def dyadicCutCenter {n : ℕ} (k : ℕ) (c : Fin n → ℚ)
    (Q : Matrix (Fin n) (Fin n) ℚ) (g : Fin n → ℚ) : Fin n → ℚ :=
  let v := Q *ᵥ g
  let d := g ⬝ᵥ v
  fun j => c j - dyadicSqrtQuotient k (v j / ((n : ℚ) + 1)) d

/-- The signed coordinate approximation avoids approximating the inverse
square root as a separate scalar. -/
private theorem dyadic_cut_center_error {n : ℕ} (k : ℕ) (c : Fin n → ℚ)
    (Q : Matrix (Fin n) (Fin n) ℚ) (g : Fin n → ℚ) (hd : 0 < g ⬝ᵥ (Q *ᵥ g)) :
    let Qr := Q.map (Rat.cast : ℚ → ℝ)
    let gr := fun i => (g i : ℝ)
    let cr := fun i => (c i : ℝ)
    let offset := ellipsoidCutCenter cr Qr gr - fun i => (dyadicCutCenter k c Q g i : ℝ)
    offset ⬝ᵥ offset ≤ (n : ℝ) * (((dyadicGrid k : ℚ) : ℝ)⁻¹) ^ 2 := by
  let Qr := Q.map (Rat.cast : ℚ → ℝ)
  let gr := fun i => (g i : ℝ)
  let cr := fun i => (c i : ℝ)
  let v := Q *ᵥ g
  let d := g ⬝ᵥ v
  have hV (i : Fin n) : (v i : ℝ) = (Qr *ᵥ gr) i := RingHom.map_mulVec (Rat.castHom ℝ) Q g i
  have hDot : (d : ℝ) = gr ⬝ᵥ (Qr *ᵥ gr) := rational_dot_mulVec_cast Q g
  dsimp only
  let offset := ellipsoidCutCenter cr Qr gr - fun i => (dyadicCutCenter k c Q g i : ℝ)
  change offset ⬝ᵥ offset ≤ _
  have hEntry (i : Fin n) : |offset i| ≤ ((dyadicGrid k : ℚ) : ℝ)⁻¹ := by
    have hError := dyadic_sqrt_quotient_error k (v i / ((n : ℚ) + 1)) d hd
    have hEntryEq :
        offset i = (dyadicSqrtQuotient k (v i / ((n : ℚ) + 1)) d : ℝ) -
          ((v i / ((n : ℚ) + 1) : ℚ) : ℝ) / Real.sqrt (d : ℝ) := by
      simp only [offset, ellipsoidCutCenter, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dyadicCutCenter,
        Rat.cast_sub, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, ← hDot, ← hV, cr, v, d]
      ring
    rw [hEntryEq]
    exact hError
  unfold dotProduct
  calc
    _ ≤ ∑ _ : Fin n, (((dyadicGrid k : ℚ) : ℝ)⁻¹) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← pow_two, ← sq_abs (offset i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hEntry i) 2
    _ = _ := by simp

private def dyadicRoundedCutShape {n : ℕ} (k : ℕ) (η : ℚ)
    (Q : Matrix (Fin n) (Fin n) ℚ) (g : Fin n → ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  outwardRoundedShape (((1 + η) ^ 2 • ellipsoidCutShape Q g).map (dyadicFloor k)) (dyadicGrid k)⁻¹

/-- Implementing the shape and center by dyadic operations meets the
geometric step specification once the grid size satisfies the two budgets. -/
private theorem dyadic_rounded_cut_correct {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (η : ℚ) (hη : 0 ≤ η)
    (c : Fin n → ℚ) (Q : Matrix (Fin n) (Fin n) ℚ) (g : Fin n → ℚ) (hg : g ≠ 0)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0)
    (hQ : Q.map (Rat.cast : ℚ → ℝ) = ellipsoidShape B) (σ : ℝ) (hσ : 0 < σ)
    (hLower : ∀ x : Fin n → ℝ, σ * (x ⬝ᵥ x) ≤
      x ⬝ᵥ (ellipsoidCutShape (ellipsoidShape B) (fun i => (g i : ℝ)) *ᵥ x))
    (hBudget : (3 : ℝ) * n * (η : ℝ) ≤ 1 / (2 * ((n : ℝ) + 1)))
    (hCenterGrid : (n : ℝ) * (((dyadicGrid k : ℚ) : ℝ)⁻¹) ^ 2 ≤ σ * (η : ℝ) ^ 2)
    (hShapeGrid : 2 * (n : ℝ) * ((dyadicGrid k : ℚ) : ℝ)⁻¹ ≤ ((1 + (η : ℝ)) ^ 2 * σ) * (η : ℝ)) :
    let cReal := fun i => (c i : ℝ)
    let gReal := fun i => (g i : ℝ)
    let exactShape := ellipsoidCutShape (ellipsoidShape B) gReal
    let updatedCenter := fun i => (dyadicCutCenter k c Q g i : ℝ)
    let updatedShape := (dyadicRoundedCutShape k η Q g).map (Rat.cast : ℚ → ℝ)
    updatedShapeᵀ = updatedShape ∧ updatedShape.det ≠ 0 ∧
      shapeEllipsoid cReal (ellipsoidShape B) ∩ {x | gReal ⬝ᵥ x ≤ gReal ⬝ᵥ cReal} ⊆
        shapeEllipsoid updatedCenter updatedShape ∧
      updatedShape.det ≤ Real.exp (-(1 : ℝ) / (2 * ((n : ℝ) + 1))) * (ellipsoidShape B).det ∧
      ∀ x : Fin n → ℝ, x ⬝ᵥ (exactShape *ᵥ x) ≤ x ⬝ᵥ (updatedShape *ᵥ x) ∧
        x ⬝ᵥ (updatedShape *ᵥ x) ≤ (1 + (η : ℝ)) ^ 3 * (x ⬝ᵥ (exactShape *ᵥ x)) := by
  let gr := fun i => (g i : ℝ)
  let Qr := ellipsoidShape B
  let inflated : Matrix (Fin n) (Fin n) ℚ := (1 + η) ^ 2 • ellipsoidCutShape Q g
  let S := (inflated.map (dyadicFloor k)).map (Rat.cast : ℚ → ℝ)
  let ε := ((dyadicGrid k : ℚ) : ℝ)⁻¹
  have hg' : gr ≠ 0 := by
    intro hz
    apply hg
    funext i
    have hi : (g i : ℝ) = 0 := congrFun hz i
    exact_mod_cast hi
  have hCutCast := rational_cut_shape_cast Q g
  rw [hQ] at hCutCast
  have hInflated : inflated.map (Rat.cast : ℚ → ℝ) = (1 + (η : ℝ)) ^ 2 • ellipsoidCutShape Qr gr := by
    ext i j
    simp only [inflated, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_add, Rat.cast_one]
    rw [show ((ellipsoidCutShape Q g i j : ℚ) : ℝ) = ellipsoidCutShape Qr gr i j from
      congrFun (congrFun hCutCast i) j]
  have hSymInflated : (inflated.map (Rat.cast : ℚ → ℝ))ᵀ = inflated.map (Rat.cast : ℚ → ℝ) := by
    rw [hInflated]
    change ((1 + (η : ℝ)) ^ 2 • ellipsoidCutShape (ellipsoidShape B) gr)ᵀ = _
    rw [← ellipsoid_cut_shape_eq hn B hB gr hg', Matrix.transpose_smul, ellipsoidShape, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hSym (i j : Fin n) : inflated j i = inflated i j := by
    have h : (inflated j i : ℝ) = (inflated i j : ℝ) := congrFun (congrFun hSymInflated i) j
    exact_mod_cast h
  have hS : Sᵀ = S := by
    ext i j
    change (dyadicFloor k (inflated j i) : ℝ) = (dyadicFloor k (inflated i j) : ℝ)
    rw [hSym i j]
  have hError (i j : Fin n) : |S i j - ((1 + (η : ℝ)) ^ 2 • ellipsoidCutShape Qr gr) i j| ≤ ε := by
    rw [← hInflated]
    exact dyadic_floor_abs_error_real k (inflated i j)
  have hdR : 0 < gr ⬝ᵥ (Q.map (Rat.cast : ℚ → ℝ) *ᵥ gr) := by
    rw [hQ]
    exact ellipsoid_shape_quadratic_pos B hB gr hg'
  have hd : 0 < g ⬝ᵥ (Q *ᵥ g) := by
    rw [← rational_dot_mulVec_cast Q g] at hdR
    exact_mod_cast hdR
  have hCenter := dyadic_cut_center_error k c Q g hd
  dsimp only at hCenter
  rw [hQ] at hCenter
  have hε : 0 ≤ ε := by
    have h : 0 ≤ (dyadicGrid k : ℝ) := by exact_mod_cast (dyadic_grid_pos k).le
    exact inv_nonneg.mpr h
  have hEta : 0 ≤ (η : ℝ) := by exact_mod_cast hη
  have hStep := rounded_central_cut_contains_and_contracts hn (fun i => (c i : ℝ))
    (fun i => (dyadicCutCenter k c Q g i : ℝ)) B hB gr hg' σ (η : ℝ) ε hσ hEta hε S hS hBudget
    hLower (hCenter.trans hCenterGrid) hError hShapeGrid
  have hRounded : (dyadicRoundedCutShape k η Q g).map (Rat.cast : ℚ → ℝ) = outwardRoundedShape S ε := by
    ext i j
    by_cases hij : i = j <;>
      simp [dyadicRoundedCutShape, outwardRoundedShape, S, inflated, ε, hij]
  rw [hRounded]
  exact hStep

end BoundedWeights.ExactLP
