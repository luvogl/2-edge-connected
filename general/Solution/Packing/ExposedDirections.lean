module

public import Solution.Packing.TightGroups
import Solution.Flow.RootedCutRounding
import Mathlib.Tactic

/-! A two-sided perturbation at the midpoint of neighboring packings lies
on the exposed line segment between them. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph

variable (G : Graph)

@[expose] def arcMidpoint (D N : Arcs G) (a : Arc G) : ℝ :=
  (G.arcIndicator D a + G.arcIndicator N a) / 2

theorem sum_arcMidpoint (D N B : Arcs G) :
    (∑ a ∈ B, G.arcMidpoint D N a) = ((D ∩ B).card + (N ∩ B).card : ℝ) / 2 := by
  simp only [arcMidpoint,← sum_div,sum_add_distrib,G.sum_arcIndicator]

theorem packing_rows_midpoint {r : V G} {D N : Arcs G} (hD : G.packing r D)
    (hN : G.packing r N) : G.packingRows r (G.arcMidpoint D N) := by
  obtain ⟨hbD,hhD,hiD⟩ := G.packing_rows_indicator hD
  obtain ⟨hbN,hhN,hiN⟩ := G.packing_rows_indicator hN
  refine ⟨fun a => ?_,fun v => ?_,fun S hs => ?_⟩
  · obtain ⟨hD₀,hD₁⟩ := hbD a
    obtain ⟨hN₀,hN₁⟩ := hbN a
    change (0 : ℝ) ≤ (G.arcIndicator D a + G.arcIndicator N a) / 2 ∧
      (G.arcIndicator D a + G.arcIndicator N a) / 2 ≤ 1
    exact ⟨by linarith,by linarith⟩
  · simp only [arcMidpoint,← sum_div,sum_add_distrib,hhD,hhN]
    ring
  · simp only [arcMidpoint,← sum_div,sum_add_distrib]
    linarith [hiD S hs,hiN S hs]

theorem midpoint_tight_iff {r : V G} {D N : Arcs G} (hD : G.packing r D)
    (hN : G.packing r N) {S : Shore G} (hs : S.Nonempty) :
    (∑ a ∈ G.insideArcs S, G.arcMidpoint D N a) = 2*((S.card : ℝ)-1) ↔
      G.commonTight D N S := by
  have hn : 1 ≤ S.card := card_pos.mpr hs
  have hcast : ((2 * (S.card - 1) : ℕ) : ℝ) = 2*((S.card : ℝ)-1) := by
    rw [Nat.cast_mul,Nat.cast_sub hn]
    norm_num
  rw [← hcast,G.sum_arcMidpoint]
  have h₁ : ((D ∩ G.insideArcs S).card : ℝ) ≤ ((2 * (S.card - 1) : ℕ) : ℝ) := by
    exact_mod_cast G.twoForests_internal_card (G.packing_twoForests hD) S hs
  have h₂ : ((N ∩ G.insideArcs S).card : ℝ) ≤ ((2 * (S.card - 1) : ℕ) : ℝ) := by
    exact_mod_cast G.twoForests_internal_card (G.packing_twoForests hN) S hs
  refine ⟨fun h => ⟨⟨hs,?_⟩,⟨hs,?_⟩⟩,?_⟩
  · exact_mod_cast (show ((D ∩ G.insideArcs S).card : ℝ) = ((2 * (S.card - 1) : ℕ) : ℝ) by linarith)
  · exact_mod_cast (show ((N ∩ G.insideArcs S).card : ℝ) = ((2 * (S.card - 1) : ℕ) : ℝ) by linarith)
  · rintro ⟨⟨_,h₁⟩,⟨_,h₂⟩⟩
    rw [h₁,h₂]
    ring

private theorem finite_two_sided_step {I : Type} [Fintype I] (a b : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hactive : ∀ i, a i = 0 → b i = 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 0 ≤ a i + t * b i ∧ 0 ≤ a i - t * b i := by
  by_cases hb : ∃ i, b i ≠ 0
  · obtain ⟨i,hi⟩ := hb
    obtain ⟨t,ht,hs,_⟩ := finite_slack_step a (fun j => -|b j|) ha
      (fun j hj => by rw [hactive j hj,abs_zero,neg_zero])
      ⟨i,neg_lt_zero.mpr (abs_pos.mpr hi)⟩
    refine ⟨t,ht,fun j => ?_⟩
    have h₁ := mul_le_mul_of_nonneg_left (neg_abs_le (b j)) ht.le
    have h₂ := mul_le_mul_of_nonneg_left (le_abs_self (b j)) ht.le
    exact ⟨by linarith [hs j],by linarith [hs j]⟩
  · push Not at hb
    exact ⟨1,zero_lt_one,fun j => by simpa [hb j] using ha j⟩

theorem midpoint_two_sided_rows {r : V G} {D N : Arcs G}
    (hD : G.packing r D) (hN : G.packing r N) (d : Arc G → ℝ)
    (hbox : ∀ a, G.arcIndicator D a = G.arcIndicator N a → d a = 0)
    (hhead : ∀ v, ∑ a ∈ G.heads v, d a = 0)
    (hint : ∀ S, G.commonTight D N S → ∑ a ∈ G.insideArcs S, d a = 0) :
    ∃ t : ℝ, 0 < t ∧
      G.packingRows r (fun a => G.arcMidpoint D N a + t * d a) ∧
      G.packingRows r (fun a => G.arcMidpoint D N a - t * d a) := by
  let I := (Arc G ⊕ Arc G) ⊕ {S : Shore G // S.Nonempty}
  let x := G.arcMidpoint D N
  let slack : I → ℝ
    | .inl (.inl a) => x a
    | .inl (.inr a) => 1 - x a
    | .inr S => 2 * (((S : Shore G).card : ℝ) - 1) - ∑ a ∈ G.insideArcs S, x a
  let rate : I → ℝ
    | .inl (.inl a) => d a
    | .inl (.inr a) => -d a
    | .inr S => -(∑ a ∈ G.insideArcs S, d a)
  have hx := G.packing_rows_midpoint hD hN
  have hs : ∀ i, 0 ≤ slack i := by
    rintro ((a | a) | ⟨S,hS⟩)
    · exact (hx.1 a).1
    · exact sub_nonneg.mpr (hx.1 a).2
    · exact sub_nonneg.mpr (hx.2.2 S hS)
  have hactive : ∀ i, slack i = 0 → rate i = 0 := by
    rintro ((a | a) | ⟨S,hS⟩) he
    · apply hbox
      change G.arcMidpoint D N a = 0 at he
      by_cases hDa : a ∈ D <;> by_cases hNa : a ∈ N <;>
        simp_all [arcMidpoint,arcIndicator]
    · change -d a = 0
      rw [neg_eq_zero]
      apply hbox
      change 1 - G.arcMidpoint D N a = 0 at he
      by_cases hDa : a ∈ D
      · by_cases hNa : a ∈ N
        · simp [arcIndicator,hDa,hNa]
        · norm_num [arcMidpoint,arcIndicator,hDa,hNa] at he
      · by_cases hNa : a ∈ N
        · norm_num [arcMidpoint,arcIndicator,hDa,hNa] at he
        · simp [arcIndicator,hDa,hNa]
    · change 2 * ((S.card : ℝ) - 1) - (∑ a ∈ G.insideArcs S, x a) = 0 at he
      change -(∑ a ∈ G.insideArcs S, d a) = 0
      rw [hint S ((G.midpoint_tight_iff hD hN hS).mp (sub_eq_zero.mp he).symm),neg_zero]
  obtain ⟨t,ht,hstep⟩ := finite_two_sided_step slack rate hs hactive
  refine ⟨t,ht,⟨fun a => ?_,fun v => ?_,fun S hS => ?_⟩,
    ⟨fun a => ?_,fun v => ?_,fun S hS => ?_⟩⟩
  · exact ⟨(hstep (.inl (.inl a))).1,
      by have h := (hstep (.inl (.inr a))).1; dsimp [slack,rate] at h; linarith⟩
  · rw [sum_add_distrib,← mul_sum,hhead,mul_zero,add_zero]
    exact hx.2.1 v
  · rw [sum_add_distrib,← mul_sum]
    have h := (hstep (.inr ⟨S,hS⟩)).1
    dsimp [slack,rate] at h
    linarith
  · exact ⟨(hstep (.inl (.inl a))).2,
      by have h := (hstep (.inl (.inr a))).2; dsimp [slack,rate] at h; linarith⟩
  · rw [sum_sub_distrib,← mul_sum,hhead,mul_zero,sub_zero]
    exact hx.2.1 v
  · rw [sum_sub_distrib,← mul_sum]
    have h := (hstep (.inr ⟨S,hS⟩)).2
    dsimp [slack,rate] at h
    linarith

theorem exposed_midpoint_direction {r : V G} {D N : Arcs G} (hDN : G.neighbor r D N)
    (d : Arc G → ℝ) {t : ℝ} (ht : 0 < t)
    (hp : G.packingRows r (fun a => G.arcMidpoint D N a + t * d a))
    (hm : G.packingRows r (fun a => G.arcMidpoint D N a - t * d a)) :
    ∃ k : ℝ, ∀ a, d a = k * (G.arcIndicator N a - G.arcIndicator D a) := by
  classical
  obtain ⟨_,_,hne,f,hDN,hf⟩ := hDN
  let cost (A : Arcs G) : ℝ := ∑ a ∈ A, f a
  let value (y : Arc G → ℝ) : ℝ := ∑ a, f a * y a
  have hv (y : Arc G → ℝ) (p : Arcs G → ℝ)
      (hy : ∀ a, y a = ∑ A, if a ∈ A then p A else 0) :
      value y = ∑ A, p A * cost A := by
    simp only [value,hy,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro A _
    simp only [mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,cost,mul_sum]
    exact sum_congr rfl fun a _ => mul_comm _ _
  have bound (y : Arc G → ℝ) (hy : G.packingHull r y) :
      value y ≤ cost D ∧ (value y = cost D → ∃ p : Arcs G → ℝ,
        p D + p N = 1 ∧ ∀ a, y a = p D * G.arcIndicator D a + p N * G.arcIndicator N a) := by
    obtain ⟨p,hp,ht,hs,hy⟩ := hy
    have hle (A : Arcs G) : p A * cost A ≤ p A * cost D := by
      by_cases hA : p A = 0
      · simp [hA]
      by_cases haD : A = D
      · simp [haD]
      by_cases haN : A = N
      · simpa [haN,cost] using (le_of_eq (congrArg (p N * ·) hDN.symm))
      exact mul_le_mul_of_nonneg_left (hf A (hs A hA) haD haN).le (hp A)
    have htotal : (∑ A, p A * cost D) = cost D := by rw [← sum_mul,ht,one_mul]
    refine ⟨by rw [hv y p hy,← htotal]; exact sum_le_sum fun A _ => hle A,fun h => ?_⟩
    have hzero (A : Arcs G) (haD : A ≠ D) (haN : A ≠ N) : p A = 0 := by
      by_contra hn
      have hlt : p A * cost A < p A * cost D :=
        mul_lt_mul_of_pos_left (hf A (hs A hn) haD haN)
          (lt_of_le_of_ne (hp A) (Ne.symm hn))
      have := sum_lt_sum (fun B _ => hle B) ⟨A,mem_univ A,hlt⟩
      rw [htotal,← hv y p hy,h] at this
      exact (lt_irrefl _ this)
    have restrict (g : Arcs G → ℝ) (hg : ∀ A, A ≠ D → A ≠ N → g A = 0) :
        (∑ A, g A) = g D + g N := by
      rw [← sum_pair hne]
      symm
      exact sum_subset (subset_univ _) (fun A _ ha => hg A (by aesop) (by aesop))
    refine ⟨p, (restrict p hzero).symm.trans ht,fun a => ?_⟩
    rw [hy,restrict _ (fun A hD hN => by simp [hzero A hD hN])]
    by_cases hD : a ∈ D <;> by_cases hN : a ∈ N <;> simp [arcIndicator,hD,hN]
  let x := G.arcMidpoint D N
  have hx : value x = cost D := by
    have on_ind (A : Arcs G) : value (G.arcIndicator A) = cost A := by
      simp only [value,cost,arcIndicator,mul_ite,mul_one,mul_zero,← sum_filter,
        filter_mem_eq_inter,univ_inter]
    simp only [value,x,arcMidpoint,← mul_div_assoc,mul_add,← sum_div,sum_add_distrib]
    change (value (G.arcIndicator D) + value (G.arcIndicator N)) / 2 = cost D
    rw [on_ind,on_ind,← (show cost D = cost N from hDN)]
    ring
  have item (s : ℝ) :
      value (fun a => x a + s * d a) = value x + s * value d := by
    simp only [value,mul_add,sum_add_distrib,mul_sum]
    congr 1
    exact sum_congr rfl fun a _ => by ring
  have hpos := bound _ (G.packing_hull_of_rows hp)
  have hneg := bound _ (G.packing_hull_of_rows hm)
  have hev_neg : value (fun a => x a - t * d a) = value x - t * value d := by
    simpa [sub_eq_add_neg,neg_mul] using item (-t)
  have hcost : value (fun a => x a + t * d a) = cost D := by
    have h₁ := hpos.1
    have h₂ := hneg.1
    change value (fun a => x a + t * d a) ≤ cost D at h₁
    change value (fun a => x a - t * d a) ≤ cost D at h₂
    rw [item t,hx] at h₁
    rw [hev_neg,hx] at h₂
    rw [item t,hx]
    linarith
  obtain ⟨p,hp,he⟩ := hpos.2 hcost
  refine ⟨(p N - 1/2)/t,fun a => ?_⟩
  have h := he a
  change (G.arcIndicator D a + G.arcIndicator N a) / 2 + t * d a = _ at h
  have hpD : p D = 1 - p N := by linarith
  rw [hpD] at h
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff ht.ne').2
  linear_combination h

end Graph
end WeightedECSS
