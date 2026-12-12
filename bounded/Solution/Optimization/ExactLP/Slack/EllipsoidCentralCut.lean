module

import Solution.Optimization.ExactLP.Imports
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Mul

/-! # The normalized central ellipsoid cut -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

/-- In coordinates aligned with the cut normal, the negative half of the
unit ball fits in the shifted ellipsoid. Here `s` is the signed axial
coordinate and `u` is the squared length of the perpendicular component. -/
private theorem central_cut_unit_ball_containment (n : ℕ) (hn : 2 ≤ n) (s u : ℝ)
    (hu : 0 ≤ u) (hBall : s ^ 2 + u ≤ 1) (hCut : s ≤ 0) :
    (((n : ℝ) + 1) * s + 1) ^ 2 + ((n : ℝ) ^ 2 - 1) * u ≤ (n : ℝ) ^ 2 := by
  have hN : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hAxis : -1 ≤ s := by
    by_contra! h
    nlinarith [mul_pos (show 0 < -1 - s by linarith) (show 0 < 1 - s by linarith)]
  have hSign : s * (s + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hCut (by linarith)
  have hFactor : 0 ≤ (n : ℝ) ^ 2 - 1 := by nlinarith [sq_nonneg ((n : ℝ) - 2)]
  have hU : u ≤ 1 - s ^ 2 := by linarith
  calc
    _ ≤ (((n : ℝ) + 1) * s + 1) ^ 2 + ((n : ℝ) ^ 2 - 1) * (1 - s ^ 2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hU hFactor)
    _ = (n : ℝ) ^ 2 + 2 * ((n : ℝ) + 1) * (s * (s + 1)) := by ring
    _ ≤ _ := add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) hSign)

/-- The squared semiaxis ratios of the central cut contract the determinant
by at least the factor `exp (-1 / (n + 1))`. -/
private theorem central_cut_determinant_contraction (n : ℕ) (hn : 2 ≤ n) :
    (((n : ℝ) / ((n : ℝ) + 1)) ^ 2) * (((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ (n - 1)) ≤
      Real.exp (-(1 : ℝ) / ((n : ℝ) + 1)) := by
  let d := (n : ℝ)
  let axial := d / (d + 1)
  let transverse := d ^ 2 / (d ^ 2 - 1)
  have hd : (2 : ℝ) ≤ d := by dsimp only [d]; exact_mod_cast hn
  have hd1 : 0 < d + 1 := by linarith
  have hd2 : 0 < d ^ 2 - 1 := by nlinarith [sq_nonneg (d - 2)]
  have hAxial : 0 < axial := div_pos (by linarith) hd1
  have hTransverse : 0 < transverse := div_pos (by nlinarith [sq_nonneg (d - 2)]) hd2
  apply Real.le_exp_of_log_le
  change Real.log (axial ^ 2 * transverse ^ (n - 1)) ≤ -(1 : ℝ) / (d + 1)
  rw [Real.log_mul (pow_ne_zero _ hAxial.ne') (pow_ne_zero _ hTransverse.ne'), Real.log_pow, Real.log_pow]
  calc
    _ ≤ (2 : ℝ) * (axial - 1) + ((n - 1 : ℕ) : ℝ) * (transverse - 1) :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hAxial) (by norm_num))
        (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hTransverse) (Nat.cast_nonneg _))
    _ = _ := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      change (2 : ℝ) * (axial - 1) + (d - 1) * (transverse - 1) = -(1 : ℝ) / (d + 1)
      dsimp only [axial, transverse]
      field_simp [hd1.ne', hd2.ne']
      ring

open scoped Matrix

/-- The central cut expressed as a quadratic form on vectors. The center
moves by `-a/(n+1)`, where the normal `a` has unit length. -/
private theorem normalized_central_cut_quadratic_bound (n : ℕ) (hn : 2 ≤ n) (a x : Fin n → ℝ)
    (hUnit : a ⬝ᵥ a = 1) (hBall : x ⬝ᵥ x ≤ 1) (hCut : a ⬝ᵥ x ≤ 0) :
    let w := x + (1 / ((n : ℝ) + 1)) • a
    let parallel := a ⬝ᵥ w
    let perpendicular := w - parallel • a
    ((((n : ℝ) + 1) * parallel) ^ 2 + ((n : ℝ) ^ 2 - 1) * (perpendicular ⬝ᵥ perpendicular)) /
      (n : ℝ) ^ 2 ≤ 1 := by
  let s := a ⬝ᵥ x
  let z := x - s • a
  let d := (n : ℝ)
  let w := x + (1 / (d + 1)) • a
  have hSwap : x ⬝ᵥ a = s := dotProduct_comm _ _
  have hDecompose : z ⬝ᵥ z = x ⬝ᵥ x - s ^ 2 := by
    dsimp only [z]
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, hUnit, hSwap, ← show a ⬝ᵥ x = s from rfl]
    ring
  have hParallel : a ⬝ᵥ w = s + 1 / (d + 1) := by
    simp only [w, dotProduct_add, dotProduct_smul, hUnit, smul_eq_mul, mul_one, s]
  have hPerp : w - (a ⬝ᵥ w) • a = z := by
    rw [hParallel]
    funext j
    simp only [w, z, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hNonneg : 0 ≤ z ⬝ᵥ z := by
    unfold dotProduct
    exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hSize : s ^ 2 + z ⬝ᵥ z ≤ 1 := by rw [hDecompose]; linarith
  have hCutShape := central_cut_unit_ball_containment n hn s (z ⬝ᵥ z) hNonneg hSize hCut
  have hPos : 0 < d := by dsimp only [d]; exact_mod_cast (show 0 < n by omega)
  have hAxial : (d + 1) * (s + 1 / (d + 1)) = (d + 1) * s + 1 := by
    rw [mul_add, mul_one_div_cancel (show d + 1 ≠ 0 by positivity)]
  change (((d + 1) * (a ⬝ᵥ w)) ^ 2 + (d ^ 2 - 1) * ((w - (a ⬝ᵥ w) • a) ⬝ᵥ (w - (a ⬝ᵥ w) • a))) /
    d ^ 2 ≤ 1
  rw [hPerp, hParallel, hAxial]
  exact div_le_one_of_le₀ hCutShape (pow_nonneg hPos.le _)

end BoundedWeights.ExactLP
