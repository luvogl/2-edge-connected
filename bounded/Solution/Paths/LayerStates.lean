module

public import Model
import Solution.Probability.Expectation

/-! The number of layers and the pair marginals of an admissible law. -/

public section
noncomputable section
open Finset hiding expect
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Graph

@[expose] def nextLayer {l : ℕ} (i : Fin l) : Fin l :=
  ⟨(i.val + 1) % l, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

lemma nextLayer_val {l : ℕ} (i : Fin l) :
    (nextLayer i).val = if i.val + 1 < l then i.val + 1 else 0 := by
  unfold nextLayer
  by_cases h : i.val + 1 < l
  · simp [h, Nat.mod_eq_of_lt]
  · have hi : i.val + 1 = l := by have := i.isLt; omega
    simp [hi]

lemma layers_ge (K : ℚ) : 100*K ≤ (layers K : ℚ) := by
  have hn : ⌈100*K⌉₊ ≤ layers K := Nat.le_pow_clog (by decide) _
  exact (Nat.le_ceil _).trans (by exact_mod_cast hn)

lemma layers_at_least_three {K : ℚ} (hK : 1 ≤ K) : 3 ≤ layers K := by
  have h₁ := layers_ge K
  have h₂ : (3 : ℚ) ≤ layers K := by linarith only [hK, h₁]
  exact_mod_cast h₂

private lemma admissible_pair_mass (G : Graph) {l : ℕ} (w : List (G.levelState l × ℝ))
    (hw : G.admissible w) {i j : {C // C ∈ G.components G.free}} (hij : i ≠ j)
    (p q : Fin l × Bool) :
    ((w.filter fun a => a.1 i = p ∧ a.1 j = q).map Prod.snd).sum = 1 / (2 * (l : ℝ)) ^ 2 := by
  classical
  let f : G.levelState l := fun k => if k = i then p else q
  have hcard : ({i, j} : Finset {C // C ∈ G.components G.free}).card = 2 := card_pair hij
  have h := hw.2.2 {i,j} (by rw [hcard]; decide) f
  have hfilter (a : G.levelState l × ℝ) :
      (∀ k ∈ ({i,j} : Finset {C // C ∈ G.components G.free}), a.1 k = f k) ↔
        a.1 i = p ∧ a.1 j = q := by
    simp [f, Ne.symm hij]
  simpa only [hfilter, hcard] using h

theorem admissible_pair_expect (G : Graph) {l : ℕ} (w : List (G.levelState l × ℝ))
    (hw : G.admissible w) {i j : {C // C ∈ G.components G.free}} (hij : i ≠ j)
    (f : (Fin l × Bool) → (Fin l × Bool) → ℝ) :
    expect w (fun s => f (s i) (s j)) = (1 / (2 * (l : ℝ)) ^ 2) * ∑ p, ∑ q, f p q := by
  classical
  have hs (s : G.levelState l) : f (s i) (s j) =
      ∑ p, ∑ q, f p q * (if s i = p ∧ s j = q then 1 else 0) := by
    have hi (p : Fin l × Bool) : (∑ q, f p q * (if s i = p ∧ s j = q then 1 else 0)) =
        if s i = p then f p (s j) else 0 := by
      by_cases hp : s i = p <;> simp [hp, mul_ite]
    simp only [hi, sum_ite_eq, mem_univ, ite_true]
  calc
    _ = ∑ p, ∑ q, expect w (fun s => f p q * (if s i = p ∧ s j = q then 1 else 0)) := by
      simp only [hs, expect_finset_sum]
    _ = _ := by
      simp only [expect_mul_left, expect_indicator, admissible_pair_mass G w hw hij, mul_sum]
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro q _
      ring

private lemma admissible_triple_mass (G : Graph) {l : ℕ} (w : List (G.levelState l × ℝ))
    (hw : G.admissible w) {i j k : {C // C ∈ G.components G.free}}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (p q r : Fin l × Bool) :
    ((w.filter fun a => a.1 i = p ∧ a.1 j = q ∧ a.1 k = r).map Prod.snd).sum =
      1 / (2 * (l : ℝ)) ^ 3 := by
  classical
  let f : G.levelState l := fun v => if v = i then p else if v = j then q else r
  have hcard : ({i, j, k} : Finset {C // C ∈ G.components G.free}).card = 3 := by
    rw [card_insert_of_notMem (by simp [hij, hik]), card_pair hjk]
  have h := hw.2.2 {i,j,k} (by rw [hcard]) f
  have hfilter (a : G.levelState l × ℝ) :
      (∀ v ∈ ({i,j,k} : Finset {C // C ∈ G.components G.free}), a.1 v = f v) ↔
        a.1 i = p ∧ a.1 j = q ∧ a.1 k = r := by
    simp [f, Ne.symm hij, Ne.symm hik, Ne.symm hjk]
  simpa only [hfilter, hcard] using h

theorem admissible_triple_expect (G : Graph) {l : ℕ} (w : List (G.levelState l × ℝ))
    (hw : G.admissible w) {i j k : {C // C ∈ G.components G.free}}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (f : (Fin l × Bool) → (Fin l × Bool) → (Fin l × Bool) → ℝ) :
    expect w (fun s => f (s i) (s j) (s k)) = (1 / (2 * (l : ℝ)) ^ 3) * ∑ p, ∑ q, ∑ r, f p q r := by
  classical
  have hs (s : G.levelState l) : f (s i) (s j) (s k) =
      ∑ p, ∑ q, ∑ r, f p q r * (if s i = p ∧ s j = q ∧ s k = r then 1 else 0) := by
    have hi (p q : Fin l × Bool) : (∑ r, f p q r * (if s i = p ∧ s j = q ∧ s k = r then 1 else 0)) =
        if s i = p ∧ s j = q then f p q (s k) else 0 := by
      by_cases hp : s i = p <;> by_cases hq : s j = q <;> simp [hp, hq, mul_ite]
    have hj (p : Fin l × Bool) : (∑ q, if s i = p ∧ s j = q then f p q (s k) else 0) =
        if s i = p then f p (s j) (s k) else 0 := by
      by_cases hp : s i = p <;> simp [hp]
    simp only [hi, hj, sum_ite_eq, mem_univ, ite_true]
  calc
    _ = ∑ p, ∑ q, ∑ r, expect w (fun s => f p q r * (if s i = p ∧ s j = q ∧ s k = r then 1 else 0)) := by
      simp only [hs, expect_finset_sum]
    _ = _ := by
      simp only [expect_mul_left, expect_indicator, admissible_triple_mass G w hw hij hik hjk, mul_sum]
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro q _
      apply sum_congr rfl
      intro r _
      ring

end BoundedWeights
