module

public import Model
public import Solution.Paths.Ports
import Solution.Paths.LayerStates
import Solution.Probability.Expectation

/-! Second moments of sums of locally centered functions of three-wise independent states. -/

public section
noncomputable section
open Finset hiding expect
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Graph

lemma state_card_cast (l : ℕ) : (Fintype.card (Fin l × Bool) : ℝ) = 2 * (l : ℝ) := by
  simp [Fintype.card_prod, mul_comm]

theorem expect_centered_sq_sum (G : Graph) {l : ℕ} (w : List (G.levelState l × ℝ))
    (hw : G.admissible w) (i : FreeComponent G) (A : Finset (FreeComponent G)) (hi : i ∉ A)
    (f : FreeComponent G → (Fin l × Bool) → (Fin l × Bool) → ℝ)
    (hzero : ∀ j ∈ A, ∀ p, ∑ q, f j p q = 0) :
    expect w (fun s => (∑ j ∈ A, f j (s i) (s j))^2) =
      ∑ j ∈ A, expect w (fun s => (f j (s i) (s j))^2) := by
  classical
  have hcross {j k : FreeComponent G} (hj : j ∈ A) (hk : k ∈ A) (hjk : j ≠ k) :
      expect w (fun s => f j (s i) (s j) * f k (s i) (s k)) = 0 := by
    have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
    have hik : i ≠ k := fun h => hi (h.symm ▸ hk)
    rw [admissible_triple_expect G w hw hij hik hjk (fun p q r => f j p q * f k p r)]
    simp only [← mul_sum, hzero k hk, mul_zero, sum_const_zero]
  simp only [pow_two, mul_sum, sum_mul, expect_finset_sum]
  apply sum_congr rfl
  intro j hj
  apply sum_eq_single_of_mem j hj
  intro k hk hkj
  exact hcross hk hj hkj

/-- Average conditional variance for a bounded nonnegative contribution. -/
theorem expect_pair_centered_sq_le (G : Graph) {l : ℕ} (hl : 0 < l) (w : List (G.levelState l × ℝ))
    (hw : G.admissible w) {i j : FreeComponent G} (hij : i ≠ j)
    (f : (Fin l × Bool) → (Fin l × Bool) → ℝ) (μ : (Fin l × Bool) → ℝ) (cap mass : ℝ)
    (hcap : 0 ≤ cap) (hf : ∀ p q, 0 ≤ f p q ∧ f p q ≤ cap) (hμ : ∀ p, μ p ≤ mass)
    (hsum : ∀ p, (∑ q, f p q) = 2*(l : ℝ)*μ p) :
    expect w (fun s => (f (s i) (s j) - μ (s i))^2) ≤ cap * mass := by
  classical
  let d := 2*(l : ℝ)
  have hd : 0 < d := by
    have : (0 : ℝ) < l := by exact_mod_cast hl
    dsimp [d]
    positivity
  have hcol (p : Fin l × Bool) :
      (∑ q, (f p q - μ p)^2) ≤ d*(cap*mass) := by
    have hq := hsum p
    change (∑ q, f p q) = d*μ p at hq
    have hform : (∑ q, (f p q - μ p)^2) = (∑ q, (f p q)^2) - d*(μ p)^2 := by
      calc
        _ = ∑ q, ((f p q)^2 + (-2*μ p)*f p q + (μ p)^2) := by
          apply sum_congr rfl
          intro q _
          ring
        _ = _ := by
          simp only [sum_add_distrib, ← mul_sum, hq, sum_const,
            nsmul_eq_mul, card_univ, state_card_cast]
          unfold d
          ring
    have hsq : (∑ q, (f p q)^2) ≤ cap * (d*μ p) := by
      rw [← hq, mul_sum]
      exact sum_le_sum fun q _ => by
        simpa [pow_two] using (mul_le_mul_of_nonneg_right (hf p q).2 (hf p q).1)
    rw [hform]
    have hprod := mul_le_mul_of_nonneg_left (hμ p) (mul_nonneg hcap hd.le)
    linarith only [hsq, hprod, mul_nonneg hd.le (sq_nonneg (μ p))]
  rw [admissible_pair_expect G w hw hij (fun p q => (f p q - μ p)^2)]
  change 1 / d^2 * (∑ p, ∑ q, (f p q - μ p)^2) ≤ _
  calc
    _ ≤ 1 / d^2 * ∑ _ : Fin l × Bool, d*(cap*mass) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => hcol p) (by positivity)
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, card_univ, state_card_cast]
      change 1 / d^2 * (d * (d * (cap * mass))) = _
      field_simp

end BoundedWeights
