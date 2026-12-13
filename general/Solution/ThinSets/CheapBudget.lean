module

public import Solution.ThinSets.Ratio
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! The cheap-tree run saves a fixed fraction of the reference weight it removes. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

open Graph

@[expose] def cheapThreshold (G : Graph) (x : Point G) (u : ℚ) : ℝ := (1+(u : ℝ)/2)*G.z x

@[expose] def buysProviders (G : Graph) (T : Edges G) (C : Finset (Edges G)) (buy : Edges G → E G) : Prop :=
  ∀ P ∈ C, buy P ∈ G.providers T P ∧ G.c (buy P) = G.shadowPrice T P

inductive CheapRun (G : Graph) (h : ℚ) (x : Point G) (u : ℚ) (T : Edges G) :
    Finset (Edges G) → Sum (Finset (Edges G)) (Edges G) → Prop
  | empty : CheapRun G h x u T ∅ (.inr ∅)
  | finish {U} (buy : Edges G → E G) :
      (G.familyPrice T U : ℝ) ≤ cheapThreshold G x u → buysProviders G T U buy →
      CheapRun G h x u T U (.inr (U.image buy))
  | reject {U} : U.Nonempty → ¬ G.thinRow h x T U → CheapRun G h x u T U (.inl U)
  | buy {U C out} (buy : Edges G → E G) :
      cheapThreshold G x u < (G.familyPrice T U : ℝ) → G.thinRow h x T U →
      G.eligible T (thinness h) U C → G.ratio T U C = G.h T (thinness h) U → buysProviders G T C buy →
      CheapRun G h x u T (U \ G.drop U C) out → CheapRun G h x u T U (out.map id (fun A => A ∪ C.image buy))

namespace Graph

variable (G : Graph)

theorem cheap_reference_subset {T : Edges G} {r : V G} {U W : Finset (Edges G)}
    (hU : G.reference T r U) (hW : W ⊆ U) (hn : W.Nonempty) : G.reference T r W :=
  ⟨hn, fun P hP => hU.2.1 P (hW hP), fun P hP Q hQ => hU.2.2 P (hW hP) Q (hW hQ)⟩

theorem cheap_remaining_lt {T : Edges G} {b : ℕ} {U C : Finset (Edges G)} (h : G.eligible T b U C) :
    (U \ G.drop U C).card < U.card := by
  obtain ⟨P,hP⟩ := G.drop_nonempty_of_eligible h
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun he => ?_⟩
  have hp : P ∈ U \ G.drop U C := he.symm ▸ G.drop_subset U C hP
  exact (mem_sdiff.mp hp).2 hP

theorem provider_image_bound {T : Edges G} {C : Finset (Edges G)} {buy : Edges G → E G}
    (hbuy : buysProviders G T C buy) : G.price (C.image buy) ≤ G.familyPrice T C :=
  (sum_image_le_of_nonneg (fun e _ => G.nonneg e)).trans_eq (sum_congr rfl fun P hP => (hbuy P hP).2)

theorem provider_image_covers {T : Edges G} {C : Finset (Edges G)} {buy : Edges G → E G}
    (hbuy : buysProviders G T C buy) {f : E G} (hf : f ∈ C.biUnion id) :
    ∃ e ∈ C.image buy, e ∉ T ∧ f ∈ G.route T e := by
  obtain ⟨P,hP,hf⟩ := mem_biUnion.mp hf
  have h := G.provider_spec (hbuy P hP).1
  exact ⟨buy P,mem_image_of_mem _ hP,(mem_sdiff.mp h.1).2,h.2 hf⟩

theorem cheap_price_union_le (A B : Edges G) : G.price (A ∪ B) ≤ G.price A + G.price B := by
  have hs := sum_union_inter (s₁ := A) (s₂ := B) (f := G.c)
  have hn : 0 ≤ ∑ e ∈ A ∩ B, G.c e := sum_nonneg fun e _ => G.nonneg e
  unfold price
  linarith

private theorem cheap_ratio_bound {h u : ℚ} {x : Point G} {T : Edges G} {U : Finset (Edges G)}
    (hu : smallA h ≤ u) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1/2) (hz : 0 < G.z x)
    (hW : cheapThreshold G x u < (G.familyPrice T U : ℝ)) (hrow : G.thinRow h x T U) :
    (G.h T (thinness h) U : ℝ) ≤ 1-(u : ℝ)/5 := by
  let v : ℝ := u
  let w : ℝ := G.familyPrice T U
  let a : ℝ := alpha h
  have hv : 0 ≤ v := by dsimp only [v]; exact_mod_cast hu₀
  have hv' : v ≤ 1/2 := by
    have h' := (Rat.cast_le (K := ℝ)).mpr hu₁
    push_cast at h'
    exact h'
  have ha : a ≤ v/8 := by
    change ((smallA h / 8 : ℚ) : ℝ) ≤ _
    have hb : (smallA h : ℝ) ≤ v := by dsimp only [v]; exact_mod_cast hu
    push_cast
    linarith
  have hpoly : 1 ≤ (1-v/5)*(1-v/8)*(1+v/2) := by
    have hsq : v^2 ≤ v/2 := by nlinarith only [mul_nonneg hv (sub_nonneg.mpr hv')]
    nlinarith only [hv,hsq,pow_nonneg hv 3]
  have hw : (1+v/2)*G.z x ≤ w := hW.le
  have hw₀ : 0 < w := (mul_pos (by linarith) hz).trans_le hw
  change (((1-alpha h)*G.familyPrice T U*G.h T (thinness h) U : ℚ) : ℝ) ≤ G.z x at hrow
  push_cast at hrow
  have hrow' : (1-a)*w*(G.h T (thinness h) U : ℝ) ≤ G.z x := hrow
  have hd : 0 < (1-a)*w := mul_pos (by linarith) hw₀
  have hden : G.z x ≤ (1-a)*w*(1-v/5) := by
    calc
      _ ≤ ((1-v/5)*(1-v/8)*(1+v/2))*G.z x := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hpoly hz.le
      _ = (1-v/5)*(1-v/8)*((1+v/2)*G.z x) := by ring
      _ ≤ (1-v/5)*(1-v/8)*w := mul_le_mul_of_nonneg_left hw (mul_nonneg (by linarith) (by linarith))
      _ ≤ (1-v/5)*(1-a)*w := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) hw₀.le
      _ = _ := by ring
  exact (le_of_mul_le_mul_left (hrow'.trans hden) hd : (G.h T (thinness h) U : ℝ) ≤ 1-v/5)

private theorem cheap_buy_bound {h u : ℚ} {x : Point G} {T : Edges G} {U C : Finset (Edges G)}
    (hu : smallA h ≤ u) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1/2) (hz : 0 < G.z x)
    (hW : cheapThreshold G x u < (G.familyPrice T U : ℝ)) (hrow : G.thinRow h x T U)
    (hC : G.eligible T (thinness h) U C) (hr : G.ratio T U C = G.h T (thinness h) U) :
    (G.familyPrice T C : ℝ) ≤ (1-(u : ℝ)/5)*(G.familyPrice T U - G.familyPrice T (U \ G.drop U C)) := by
  have hsplit : G.familyPrice T (U \ G.drop U C) + G.familyPrice T (G.drop U C) = G.familyPrice T U :=
    sum_sdiff (G.drop_subset U C)
  have he : G.familyPrice T C = G.h T (thinness h) U * G.familyPrice T (G.drop U C) :=
    (div_eq_iff hC.2.ne').mp hr
  have hs : (G.familyPrice T (U \ G.drop U C) : ℝ) + (G.familyPrice T (G.drop U C) : ℝ) = G.familyPrice T U := by
    exact_mod_cast hsplit
  have hp : (0 : ℝ) ≤ G.familyPrice T (G.drop U C) := by exact_mod_cast hC.2.le
  rw [he,Rat.cast_mul,show (G.familyPrice T U : ℝ) - (G.familyPrice T (U \ G.drop U C) : ℝ) =
    (G.familyPrice T (G.drop U C) : ℝ) by linarith only [hs]]
  exact mul_le_mul_of_nonneg_right (G.cheap_ratio_bound hu hu₀ hu₁ hz hW hrow) hp

set_option maxHeartbeats 450000 in
theorem cheap_run_bound {h u : ℚ} {x : Point G} {T : Edges G} {r : V G} {U : Finset (Edges G)}
    {out : Sum (Finset (Edges G)) (Edges G)} (hrun : CheapRun G h x u T U out)
    (hu : smallA h ≤ u) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1/2) (hz : 0 < G.z x)
    (hU : U.Nonempty → G.reference T r U) :
    match out with
    | .inl W => G.reference T r W ∧ ¬ G.thinRow h x T W
    | .inr H => (∀ f ∈ U.biUnion id, ∃ e ∈ H, e ∉ T ∧ f ∈ G.route T e) ∧
        (G.price H : ℝ) ≤ G.familyPrice T U - (u : ℝ)/5*max 0 (G.familyPrice T U - cheapThreshold G x u) := by
  let a := (u : ℝ)/5
  let lim := cheapThreshold G x u
  have ha : 0 ≤ a := by
    have h : (0 : ℝ) ≤ u := by exact_mod_cast hu₀
    exact div_nonneg h (by norm_num)
  have hlim : 0 ≤ lim := by
    change 0 ≤ (1+(u : ℝ)/2)*G.z x
    have h : (0 : ℝ) ≤ u := by exact_mod_cast hu₀
    positivity
  induction hrun with
  | empty =>
    have hm : max (0 : ℝ) (-cheapThreshold G x u) = 0 := max_eq_left (neg_nonpos.mpr hlim)
    simp [price,familyPrice,hm]
  | finish buy hW hbuy =>
    have he : max (0 : ℝ) (G.familyPrice T _ - lim) = 0 := max_eq_left (sub_nonpos.mpr hW)
    change _ ∧ (G.price (_ : Edges G) : ℝ) ≤ _ - a * max 0 (_ - lim)
    rw [he,mul_zero,sub_zero]
    exact ⟨fun _ hf => G.provider_image_covers hbuy hf,by exact_mod_cast G.provider_image_bound hbuy⟩
  | reject hn hb => exact ⟨hU hn,hb⟩
  | @buy U C out buy hw hrow hC hRatio hbuy hrun ih =>
    have hn := (G.drop_nonempty_of_eligible hC).mono (G.drop_subset U C)
    have hrest := ih (fun h => G.cheap_reference_subset (hU hn) sdiff_subset h)
    cases out with
    | inl W => exact hrest
    | inr H =>
      obtain ⟨hc,hcost⟩ := hrest
      refine ⟨?_,?_⟩
      · intro f hf
        obtain ⟨P,hP,hf⟩ := mem_biUnion.mp hf
        by_cases hp : P ∈ G.drop U C
        · obtain ⟨e,he,hf⟩ := G.provider_image_covers hbuy ((G.drop_spec.mp hp).2 hf)
          exact ⟨e,mem_union_right _ he,hf⟩
        · obtain ⟨e,he,hf⟩ := hc f (mem_biUnion.mpr ⟨P,mem_sdiff.mpr ⟨hP,hp⟩,hf⟩)
          exact ⟨e,mem_union_left _ he,hf⟩
      · let W := U \ G.drop U C
        let w : ℝ := G.familyPrice T U
        let w' : ℝ := G.familyPrice T W
        have hbuyBound : (G.price (C.image buy) : ℝ) ≤ (1-a)*(w-w') :=
          (by exact_mod_cast G.provider_image_bound hbuy : (G.price (C.image buy) : ℝ) ≤ G.familyPrice T C).trans
            (G.cheap_buy_bound hu hu₀ hu₁ hz hw hrow hC hRatio)
        have hcomb : (G.price (H ∪ C.image buy) : ℝ) ≤ (G.price H : ℝ) + (G.price (C.image buy) : ℝ) := by
          exact_mod_cast G.cheap_price_union_le H (C.image buy)
        change (G.price H : ℝ) ≤ w' - a*max 0 (w'-lim) at hcost
        change (G.price (H ∪ C.image buy) : ℝ) ≤ w - a*max 0 (w-lim)
        have hge : lim ≤ w := hw.le
        rw [max_eq_right (sub_nonneg.mpr hge)]
        have hpiece : a*(w'-lim) ≤ a*max 0 (w'-lim) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) ha
        linarith only [hbuyBound,hcomb,hcost,hpiece]

theorem cheap_saving_arithmetic {u z t w C : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/2) (hz : 0 ≤ z)
    (ht : t ≤ (1-u)*z) (hw : t+w ≤ (2+u^2/100)*z)
    (hC : C ≤ w-u/5*max 0 (w-(1+u/2)*z)) :
    t+C ≤ (2-u^2/100)*z := by
  by_cases h : t+w ≤ (2-u^2/100)*z
  · have hn := mul_nonneg (show 0 ≤ u/5 by positivity) (le_max_left 0 (w-(1+u/2)*z))
    linarith only [h,hC,hn]
  · have hu₁ : 0 ≤ u/5 := by positivity
    have hW : (u/2-u^2/100)*z ≤ w-(1+u/2)*z := by linarith only [ht,lt_of_not_ge h]
    have hL := mul_le_mul_of_nonneg_left (hW.trans (le_max_right 0 (w-(1+u/2)*z))) hu₁
    have hp : 2*u^2/100*z ≤ u/5*((u/2-u^2/100)*z) := by
      have hh : 0 ≤ (2/25 : ℝ)-u/500 := by linarith
      nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg u) hz) hh]
    linarith only [hw,hC,hL,hp]

end Graph
end WeightedECSS
