module

public import Solution.Ascending.ResetSurvival
public import Solution.Ascending.BridgeLeaves
import Solution.Ascending.SmallFresh
import Mathlib.Tactic

/-! A surviving small deferral has a cheap source cut. Its stored list
would have been used if either side's chosen leaf vertex lay in the source. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

theorem reset_small_shift {t : Trace G} {i j : ℕ} (ha : a.valid) (h : a.history t i)
    (hr : a.resetRule t i) (hreset : Climb.resetAt t i) (hji : j < i)
    {C S : Shore G} (hC : C ∈ a.parts (j+1)) (hsmall : ¬ a.large j C)
    (hD : (G.cut (a.external j C \ t.entry i) S).Nonempty) {f : E G}
    (hcut : G.cut (t.entry i) S = {f})
    (hex : f ∈ G.exposedBridges a.x (t.entry i) (a.reserve i (t.entry i))) :
    G.proper C ∧ G.proper (S \ C) ∧ G.proper (S ∪ C) ∧ G.halfSlack a.x C ≤ rho := by
  let A := t.entry j
  let Y := G.internal (t.bought (j+1) \ A) C
  let Z := t.stored j C
  let R := a.reserve (j+1) (A ∪ Y)
  let X := a.external j C
  let D := G.unprotected a.x (A ∪ Y) R X
  have hj := h.2.2.2 j hji
  have hs := hj.2.2.2.2
  have hp := hj.2.1
  have hf := a.deferred_source_has_crossing h hr hji hC hD hcut
  have hfB := (mem_filter.mp hf).1
  obtain ⟨hfe,hcutB⟩ := a.replay_earlier_exposed ha h hr (Nat.succ_le_iff.mpr hji) hex hcut hfB
  obtain ⟨e,he⟩ := hD
  have heF : e ∈ a.fresh t j C S := (a.fresh_survives h hr hji hcut hfB).symm ▸ he
  have heD : e ∈ G.cut D S := a.fresh_unprotected_subset ha hp hs hcutB hf hfe heF
  have heD' := ((G.mem_cut_iff _ _ _).mp heD).1
  have hk : ¬ (a.kids j C).card < 2 := by
    intro hk
    have heX := (mem_sdiff.mp ((G.mem_cut_iff _ _ _).mp he).1).1
    exact notMem_empty e (a.external_eq_empty_of_few_kids ha hC hk ▸ heX)
  have hstep := hs.2.2.2.2 C hC
  rw [ite_eq_right hsmall] at hstep
  have hsmallRule := hstep.2
  rw [ite_eq_right hk] at hsmallRule
  obtain ⟨_,_,hsmallRule⟩ := hsmallRule
  have hexc : ¬ (rho < a.U j C ∨ rho < G.halfSlack a.x C ∨ C = univ) := by
    intro hx
    rw [ite_eq_left hx] at hsmallRule
    exact notMem_empty e (hsmallRule.1 ▸ heD')
  rw [ite_eq_right hexc] at hsmallRule
  have hslack : G.halfSlack a.x C ≤ rho := le_of_not_gt (fun h => hexc (Or.inr (Or.inl h)))
  have hproper : G.proper C := ⟨G.components_nonempty _ hC,fun h => hexc (Or.inr (Or.inr h))⟩
  have hprotect : G.unprotected a.x (A ∪ Y ∪ Z) R X = ∅ := hsmallRule.2.2.2.2
  let leaves := (a.parts i).biUnion (a.leaves i (t.bought i))
  have hr' := hr
  unfold resetRule at hr'
  rw [ite_eq_left hreset] at hr'
  obtain ⟨chosen,_,hchosen,heq⟩ := hr'
  have hDC : Disjoint C chosen := by
    rw [disjoint_iff_inter_eq_empty]
    by_contra hn
    have hZ : Z ⊆ t.entry i := by
      intro e heZ
      rw [heq]
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_range.mpr hji,
        mem_biUnion.mpr ⟨C,mem_filter.mpr ⟨hC,nonempty_iff_ne_empty.mpr hn⟩,heZ⟩⟩)
    have hsub : A ∪ Y ∪ Z ⊆ t.entry i := union_subset
      ((a.local_bought_subset hs C).trans ((a.replay_bought_subset h (Nat.succ_le_iff.mpr hji)).trans
        (a.reset_bought_subset hr))) hZ
    have hR : R ⊆ a.reserve i (t.entry i) := by
      rw [show R = a.reserve (j+1) (t.bought (j+1)) from a.local_reserve_eq ha hp hs C]
      exact a.replay_reserve_subset ha h hr (Nat.succ_le_iff.mpr hji)
    have hf' : f ∈ A ∪ Y ∪ Z := by
      apply mem_union_left
      by_cases h : f ∈ A
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hfB,h⟩,(mem_filter.mp hf).2⟩)
    have hExp := G.exposed_restrict (fun e => (ha.1.2.2.2.1.1.1 e).1) hsub hR
      (fun e he => G.joined_mono (subset_union_left.trans subset_union_left)
        (a.reserve_source_joined ha hp (mem_sdiff.mp he).1))
      (G.cut_of_subset_of_singleton hsub hcut hf') hcut hex
    obtain ⟨he,hsep⟩ := (G.mem_cut_iff _ _ _).mp he
    obtain ⟨heX,heNo⟩ := mem_sdiff.mp he
    have hbad : e ∈ G.unprotected a.x (A ∪ Y ∪ Z) R X := mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨heX,fun he => heNo (hsub he)⟩,S,hExp,(G.mem_cut_iff _ _ _).mpr ⟨heX,hsep⟩⟩
    exact notMem_empty e (hprotect ▸ hbad)
  have hbuy := a.replay_bought_subset h (Nat.succ_le_iff.mpr hji)
  obtain ⟨hfe',hcut'⟩ := a.reset_cut_preserved ha h hr hex hcut
  let U := G.component (t.bought i) (G.ends f).1
  have hU : U ∈ G.components (t.bought i) := (G.mem_components_iff _ _).mpr ⟨_,rfl⟩
  have hp' := a.history_bought_prefixOK ha h
  have hUp : U ∈ a.parts i := hp'.2.2 ▸ hU
  have hL : (G.ends f).1 ∈ U := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
  have hR : (G.ends f).2 ∈ U := (G.mem_component_iff _ _ _).mpr (G.joined_of_mem (hbuy hfB))
  obtain ⟨⟨B,hB,hBS⟩,⟨T,hT,hTS⟩⟩ := a.exposed_sides_have_leaves hp' hUp hfe'
    (mem_filter.mpr ⟨hbuy hfB,hL,hR⟩) hcut'
  have outside {B : Shore G} (hB : B ∈ a.leaves i (t.bought i) U) : ∃ w ∈ B, w ∉ C := by
    have hB' : B ∈ leaves := mem_biUnion.mpr ⟨U,hUp,hB⟩
    have hh := hchosen B hB'
    obtain ⟨w,hw⟩ := card_pos.mp (by omega : 0 < (B ∩ chosen).card)
    exact ⟨w,(mem_inter.mp hw).1,fun h => disjoint_left.mp hDC h (mem_inter.mp hw).2⟩
  obtain ⟨w,hw,hwC⟩ := outside hB
  obtain ⟨z,hz,hzC⟩ := outside hT
  have hwS : w ∈ S := hBS hw
  have hzS : z ∉ S := disjoint_left.mp hTS hz
  have hzU : z ∉ S ∪ C := notMem_union.mpr ⟨hzS,hzC⟩
  exact ⟨hproper,⟨⟨w,mem_sdiff.mpr ⟨hwS,hwC⟩⟩,fun h => hzS (mem_sdiff.mp
    (h.symm ▸ mem_univ z : z ∈ S \ C)).1⟩,⟨⟨w,mem_union_left _ hwS⟩,fun h => hzU (h.symm ▸ mem_univ _)⟩,hslack⟩

end WeightedECSS.Graph.Climb
