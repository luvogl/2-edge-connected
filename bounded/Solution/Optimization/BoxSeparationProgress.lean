module

public import Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Polynomial progress for separation from a set containing a box of inverse-polynomial width. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

@[expose] def squaredDistance {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ i, (x i - y i)^2

@[expose] def separatesBox {n : ℕ} (x g w : Fin n → ℝ) (δ : ℝ) : Prop :=
  ∀ y : Fin n → ℝ, (∀ i, |y i - w i| ≤ δ) → (∑ i, g i * x i) ≤ ∑ i, g i * y i

theorem separatesBox_margin {n : ℕ} (x g w : Fin n → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : separatesBox x g w δ) :
    δ*(∑ i, |g i|) ≤ ∑ i, g i*(w i-x i) := by
  let y : Fin n → ℝ := fun i => w i - if 0 ≤ g i then δ else -δ
  have hNear (i : Fin n) : |y i-w i| ≤ δ := by
    by_cases hi : 0 ≤ g i <;> simp [y,hi,abs_of_nonneg hδ]
  have hSep := h y hNear
  have hEq : (∑ i, g i*y i) = (∑ i, g i*w i) - δ*(∑ i, |g i|) := by
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ g i
    · simp only [y,hi,ite_true,abs_of_nonneg hi]
      ring
    · simp only [y,hi,ite_false,abs_of_neg (lt_of_not_ge hi)]
      ring
  rw [hEq] at hSep
  simp only [mul_sub,sum_sub_distrib]
  linarith only [hSep]

theorem squaredDistance_step {n : ℕ} (x g w : Fin n → ℝ) {δ K : ℝ}
    (hδ : 0 < δ) (hK : 0 < K) (hg : ∀ i, |g i| ≤ K)
    (hSome : ∃ i, 1 ≤ |g i|) (hBox : separatesBox x g w δ) :
    squaredDistance (fun i => x i + (δ/K)*g i) w + δ^2/K ≤ squaredDistance x w := by
  let mass := ∑ i, |g i|
  let shift := δ/K
  have hs : 0 < shift := div_pos hδ hK
  have hm : 1 ≤ mass := by
    obtain ⟨i,hi⟩ := hSome
    exact hi.trans (single_le_sum (f := fun j => |g j|) (fun _ _ => abs_nonneg _) (mem_univ i))
  have hSquare : (∑ i, (g i)^2) ≤ K * mass := by
    change (∑ i, (g i)^2) ≤ K*(∑ i, |g i|)
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← sq_abs (g i),pow_two]
    exact mul_le_mul_of_nonneg_right (hg i) (abs_nonneg _)
  have hMargin : δ*mass ≤ ∑ i, g i*(w i-x i) := separatesBox_margin x g w hδ.le hBox
  have hDelta : squaredDistance (fun i => x i + shift*g i) w =
      squaredDistance x w - 2*shift*(∑ i, g i*(w i-x i)) + shift^2*(∑ i, (g i)^2) := by
    unfold squaredDistance
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have hδeq : shift*K = δ := div_mul_cancel₀ δ hK.ne'
  have hGain : shift*δ ≤ shift*δ*mass := le_mul_of_one_le_right (mul_nonneg hs.le hδ.le) hm
  have h1 := mul_le_mul_of_nonneg_left hMargin (show 0 ≤ 2*shift by positivity)
  have h2 := mul_le_mul_of_nonneg_left hSquare (sq_nonneg shift)
  have h3 : shift^2*(K*mass) = shift*δ*mass := by
    calc
      _ = shift*(shift*K)*mass := by ring
      _ = _ := by rw [hδeq]
  have h4 : shift*δ = δ^2/K := by simp only [shift,pow_two,div_mul_eq_mul_div]
  change squaredDistance (fun i => x i + shift*g i) w + δ^2/K ≤ _
  rw [h3] at h2
  rw [← h4,hDelta]
  linarith only [h1,h2,hGain]

end BoundedWeights
