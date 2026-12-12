module

public import Solution.Optimization.TreeMarginals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A lexicographically optimal forest marginal vector is an assignment vector. -/

public section
noncomputable section
open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.TreeConstraints

variable {V E S : Type} [Fintype V] [Fintype E] [Fintype S]

omit [Fintype V] [Fintype E] in
private lemma scaled_normalizeAfterPeel (T : TreeConstraints V E S)
    {p q : Coord (V := V) (E := E) (S := S) → ℚ} (hp : T.scaled 1 p) (hq : T.scaled 1 q)
    {a : ℚ} (ha : a < 1) (hSub : ∀ c, a*q c ≤ p c) :
    T.scaled 1 (fun c => (p c-a*q c)/(1-a)) := by
  have hDen : 0 < 1-a := sub_pos.mpr ha
  let y := fun c => (p c-a*q c)/(1-a)
  refine ⟨fun c => div_nonneg (sub_nonneg.mpr (hSub c)) hDen.le,?_ ,?_,?_,?_⟩
  · intro c hc
    simp only [hp.disabled c hc,hq.disabled c hc,mul_zero,sub_zero,zero_div]
  · intro v
    simp only [node,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [show ∑ s, p (.inl (v,s)) = 1 from hp.total v,
      show ∑ s, q (.inl (v,s)) = 1 from hq.total v,mul_one,← div_eq_mul_inv,div_self hDen.ne']
  · intro e s
    simp only [node,edge,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [show ∑ t, p (.inr (e,s,t)) = node p (T.parent e) s from hp.left e s,
      show ∑ t, q (.inr (e,s,t)) = node q (T.parent e) s from hq.left e s]
    rfl
  · intro e t
    simp only [node,edge,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [show ∑ s, p (.inr (e,s,t)) = node p (T.child e) t from hp.right e t,
      show ∑ s, q (.inr (e,s,t)) = node q (T.child e) t from hq.right e t]
    rfl

omit [Fintype V] [Fintype E] [Fintype S] in
private lemma atom_entry {T : TreeConstraints V E S} (a : V → S) (c : Coord (V := V) (E := E) (S := S)) :
    T.atom a c = 0 ∨ T.atom a c = 1 := by
  rcases c with ⟨v,s⟩ | ⟨e,s,t⟩
  · by_cases h : s = a v <;> simp [atom,h]
  · by_cases h : s = a (T.parent e) ∧ t = a (T.child e) <;> simp [atom,h]

theorem lex_optimal_assignment (T : TreeConstraints V E S)
    (p cost : Coord (V := V) (E := E) (S := S) → ℚ) (hp : T.scaled 1 p)
    (order : Coord (V := V) (E := E) (S := S) → ℕ)
    (hBest : ∀ y, T.scaled 1 y → (∑ c, cost c*y c) ≤ ∑ c, cost c*p c)
    (hLex : ∀ y, T.scaled 1 y → (∑ c, cost c*y c) = (∑ c, cost c*p c) →
      ∀ c, (∀ d, order d < order c → y d = p d) → y c ≤ p c) :
    ∃ a : V → S, T.assignment a ∧ p = T.atom a := by
  classical
  obtain ⟨u,hu,hNodes,hEdges⟩ := T.positive_assignment zero_lt_one hp
  let x := T.atom u
  have hx := T.atom_scaled u hu
  have hPos (c : Coord (V := V) (E := E) (S := S)) (h : x c = 1) : 0 < p c := by
    rcases c with ⟨v,s⟩ | ⟨e,s,t⟩
    · have he : s = u v := by simpa [x,atom] using h
      exact he.symm ▸ hNodes v
    · have he : s = u (T.parent e) ∧ t = u (T.child e) := by simpa [x,atom] using h
      rw [he.1,he.2]
      exact hEdges e
  let C := (univ : Finset (Coord (V := V) (E := E) (S := S))).filter (fun c => x c = 1)
  let values := insert (1:ℚ) (C.image p)
  have hList : values.Nonempty := ⟨1,mem_insert_self _ _⟩
  let minVal := values.min' hList
  let a := minVal/2
  have ha₀ : 0 < a := by
    apply div_pos _ (by norm_num)
    have hmem : minVal ∈ values := min'_mem values hList
    rcases mem_insert.mp hmem with h | h
    · rw [h]
      exact zero_lt_one
    · obtain ⟨c,hc,he⟩ := mem_image.mp h
      exact he ▸ hPos c (mem_filter.mp hc).2
  have ha₁ : a < 1 := by
    have h : minVal ≤ 1 := min'_le values _ (mem_insert_self _ _)
    change minVal/2 < 1
    linarith
  have hSub (c : Coord (V := V) (E := E) (S := S)) : a*x c ≤ p c := by
    rcases atom_entry u c with h | h
    · rw [show x c = 0 from h,mul_zero]
      exact hp.nonneg c
    · have hVal : minVal ≤ p c := min'_le values _ (mem_insert_of_mem
        (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)))
      change a * x c ≤ _
      rw [show x c = 1 from h,mul_one]
      change minVal/2 ≤ _
      have hP := hp.nonneg c
      linarith
  let y := fun c => (p c-a*x c)/(1-a)
  have hy := scaled_normalizeAfterPeel T hp hx ha₁ hSub
  have hBlend (c : Coord (V := V) (E := E) (S := S)) : p c = a*x c+(1-a)*y c := by
    simp only [y,mul_div_cancel₀ _ (sub_ne_zero.mpr ha₁.ne')]
    ring
  have hCost : (∑ c, cost c*p c) = a*(∑ c, cost c*x c)+(1-a)*(∑ c, cost c*y c) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro c _
    nth_rw 1 [hBlend c]
    ring
  have hCostX := hBest x hx
  have hCostY := hBest y hy
  have hCostXEq : (∑ c, cost c*x c) = ∑ c, cost c*p c := by
    apply le_antisymm hCostX
    by_contra! hn
    nlinarith only [hCost,hCostX,mul_nonneg (sub_pos.mpr ha₁).le (sub_nonneg.mpr hCostY),
      mul_pos ha₀ (sub_pos.mpr hn)]
  have hCostYEq : (∑ c, cost c*y c) = ∑ c, cost c*p c := by
    rw [hCostXEq] at hCost
    have h : (1-a)*((∑ c, cost c*p c)-(∑ c, cost c*y c)) = 0 := by linarith only [hCost]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_pos.mpr ha₁).ne')).symm
  have hAll (n : ℕ) (c : Coord (V := V) (E := E) (S := S)) (hc : order c = n) : x c = p c ∧ y c = p c := by
    induction n using Nat.strong_induction_on generalizing c with
    | ind n ih =>
      have hX := hLex x hx hCostXEq c (fun d hd => (ih (order d) (hc ▸ hd) d rfl).1)
      have hY := hLex y hy hCostYEq c (fun d hd => (ih (order d) (hc ▸ hd) d rfl).2)
      have hZero : a*(p c-x c)+(1-a)*(p c-y c) = 0 := by linarith only [hBlend c]
      have hA := mul_nonneg ha₀.le (sub_nonneg.mpr hX)
      have hB := mul_nonneg (sub_pos.mpr ha₁).le (sub_nonneg.mpr hY)
      have hZa : a*(p c-x c) = 0 := by linarith only [hZero,hA,hB]
      have hZb : (1-a)*(p c-y c) = 0 := by linarith only [hZero,hA,hB]
      exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp hZa).resolve_left ha₀.ne')).symm,
        (sub_eq_zero.mp ((mul_eq_zero.mp hZb).resolve_left (sub_pos.mpr ha₁).ne')).symm⟩
  exact ⟨u,hu,funext fun c => (hAll (order c) c rfl).1.symm⟩

end BoundedWeights.TreeConstraints
