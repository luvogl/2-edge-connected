module

public import Solution.Ascending.WorkingSplits
import Solution.Ascending.AwayCrossings
import Solution.Graph.ComponentEdges
import Solution.Graph.RobustConnectivity
import Mathlib.Tactic

/-! Deleting an exposed bridge leaves a working leaf on each side in its
old component. The side's total degree counts the deleted bridge once. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

private theorem bridge_component_has_leaf {i : ℕ} {A : Edges G} (hp : a.prefixOK i A)
    {v T : Shore G} (hv : v ∈ a.parts i) (hTv : T ⊆ v) {f : E G}
    (hf : f ∈ G.exposedBridges a.x A (a.reserve i A)) (hfI : f ∈ G.internal A v)
    (hT : T ∈ G.components (A.erase f)) (hcut : G.cut A T = {f}) :
    ∃ B ∈ a.leaves i A v, B ⊆ T := by
  let E := G.exposedBridges a.x A (a.reserve i A)
  let F := A \ E
  let W := (G.components F).filter (· ⊆ T)
  have hEA : E ⊆ A := filter_subset _ _
  have hdel : (A.erase f) \ E.erase f = F := by
    ext e
    simp only [F,mem_sdiff,mem_erase]
    have he : f ∈ E := hf
    by_cases h : e = f
    · subst e
      simp [he]
    · simp [h]
  have hsub : E.erase f ⊆ A.erase f := fun _ h =>
    mem_erase.mpr ⟨(mem_erase.mp h).1,hEA (mem_erase.mp h).2⟩
  have hb (e : Fin G.m) (he : e ∈ E.erase f) : G.bridge (A.erase f) e := by
    have hb := (mem_filter.mp (mem_erase.mp he).2).2.1
    exact ⟨hsub he,fun hj => hb.2 (G.joined_mono (erase_subset_erase _ (erase_subset _ _)) hj)⟩
  have hc := G.relative_bridges_card hsub hb hT
  rw [hdel] at hc
  change (G.internal (E.erase f) T).card + 1 = W.card at hc
  have hin : G.internal (E.erase f) T = G.internal E T := by
    ext e
    simp only [internal,mem_filter,mem_erase]
    by_cases h : e = f
    · subst e
      have hs := ((G.mem_cut_iff _ _ _).mp (hcut ▸ mem_singleton_self f)).2
      exact ⟨by tauto,fun h => (hs (iff_of_true h.2.1 h.2.2)).elim⟩
    · simp [h]
  rw [hin] at hc
  have hcE : G.cut E T = {f} := G.cut_of_subset_of_singleton hEA hcut hf
  have hcover : W.biUnion id = T := G.subcomponents_cover (by rw [← hdel]; exact sdiff_subset) hT
  have hcross : G.crossingLabels F ∩ E = E := by
    apply inter_eq_right.mpr
    intro e he
    apply (G.mem_crossingLabels F e).mpr
    apply mt (G.joined_mono ?_) (mem_filter.mp he).2.1.2
    intro g hg
    obtain ⟨hgA,hgE⟩ := mem_sdiff.mp hg
    exact mem_erase.mpr ⟨fun h => hgE (h.symm ▸ he),hgA⟩
  have hd := G.sum_component_cuts F E W (filter_subset _ _) (fun _ => 1)
  rw [hcover,hcross,hcE] at hd
  simp only [mass,sum_const,nsmul_eq_mul,mul_one,card_singleton,Nat.cast_one] at hd
  have hd' : (∑ B ∈ W, (G.cut E B).card) = 2 * (G.internal E T).card + 1 := by exact_mod_cast hd
  have hblock (B : Shore G) (hB : B ∈ W) : B ∈ a.blocks i A v :=
    mem_filter.mpr ⟨(mem_filter.mp hB).1,(mem_filter.mp hB).2.trans hTv⟩
  have heq (B : Shore G) (hB : B ∈ W) : G.cut E B = G.cut A B := by
    apply Subset.antisymm (G.cut_mono hEA B)
    intro e he
    have hecut := (G.mem_cut_iff _ _ _).mp he
    exact (G.mem_cut_iff _ _ _).mpr ⟨by
      by_contra hn
      obtain ⟨u,hu⟩ := (G.mem_components_iff _ _).mp (mem_filter.mp hB).1
      have h := G.cut_component F u
      rw [hu] at h
      exact hecut.2 ((G.cut_eq_empty_iff _ _).mp h e (mem_sdiff.mpr ⟨hecut.1,hn⟩)),hecut.2⟩
  have outside : ∃ w ∈ v, w ∉ T := by
    have hsep := ((G.mem_cut_iff _ _ _).mp (hcut ▸ mem_singleton_self f)).2
    obtain ⟨_,hL,hR⟩ := mem_filter.mp hfI
    by_cases h : (G.ends f).1 ∈ T
    · exact ⟨_,hR,fun h' => hsep (iff_of_true h h')⟩
    · exact ⟨_,hL,h⟩
  obtain ⟨w,hw,hwT⟩ := outside
  by_contra! hnone
  have hsum : 2 * W.card ≤ ∑ B ∈ W, (G.cut E B).card := by
    rw [show 2 * W.card = ∑ _ ∈ W, 2 by simp [mul_comm]]
    apply sum_le_sum
    intro B hB
    rw [heq B hB]
    have hnot1 : (G.cut A B).card ≠ 1 := fun h => hnone B (mem_filter.mpr ⟨hblock B hB,h⟩) (mem_filter.mp hB).2
    have hpos : (G.cut A B).Nonempty := by
      obtain ⟨u,hu⟩ := G.components_nonempty _ (mem_filter.mp hB).1
      have hconn := G.joined_componentEdges_of_mem (hp.2.2.symm ▸ hv)
        (hTv ((mem_filter.mp hB).2 hu)) hw
      have hwB : w ∉ B := fun h => hwT ((mem_filter.mp hB).2 h)
      by_contra! hb
      exact hwB ((G.joined_iff _ _ _).mp (G.joined_mono (fun _ he => (G.mem_componentEdges.mp he).1) hconn) B hb |>.mp hu)
    have := card_pos.mpr hpos
    omega
  omega

theorem exposed_sides_have_leaves {i : ℕ} {A : Edges G} (hp : a.prefixOK i A)
    {v S : Shore G} (hv : v ∈ a.parts i) {f : E G}
    (hf : f ∈ G.exposedBridges a.x A (a.reserve i A)) (hfI : f ∈ G.internal A v)
    (hcut : G.cut A S = {f}) :
    (∃ B ∈ a.leaves i A v, B ⊆ S) ∧ (∃ B ∈ a.leaves i A v, Disjoint B S) := by
  let l := (G.ends f).1
  let r := (G.ends f).2
  have hvA : v ∈ G.components A := hp.2.2.symm ▸ hv
  have side (u w : V G) (hu : u ∈ v) (hw : w ∈ v) (hsep : ¬ (u ∈ S ↔ w ∈ S))
      (hpair : (u = l ∧ w = r) ∨ (u = r ∧ w = l)) :
      ∃ B ∈ a.leaves i A v, ∀ b ∈ B, u ∈ S ↔ b ∈ S := by
    let T := G.component (A.erase f) u
    have hT : T ∈ G.components (A.erase f) := (G.mem_components_iff _ _).mpr ⟨u,rfl⟩
    have hTv : T ⊆ v := G.component_subset_of_mem (erase_subset _ _) hvA hu
    have hb (b : V G) (hb : b ∈ T) : u ∈ S ↔ b ∈ S := by
      have hj := (G.mem_component_iff _ _ _).mp hb
      exact (G.joined_erase_iff_of_singleton_cut hcut (G.joined_mono (erase_subset _ _) hj)).mp hj
    have huT : u ∈ T := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
    have hwT : w ∉ T := fun h => hsep (hb w h)
    have hcutT : G.cut A T = {f} := by
      have hzero : G.cut (A.erase f) T = ∅ := G.cut_component _ _
      rw [G.cut_erase] at hzero
      refine Subset.antisymm (fun e he => mem_singleton.mpr (by
        by_contra hne
        exact notMem_empty e (hzero ▸ mem_erase.mpr ⟨hne,he⟩))) ?_
      refine singleton_subset_iff.mpr ((G.mem_cut_iff _ _ _).mpr ⟨(mem_filter.mp hf).1,?_⟩)
      rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact fun h => hwT (h.mp huT)
      · exact fun h => hwT (h.mpr huT)
    obtain ⟨B,hB,hBT⟩ := a.bridge_component_has_leaf hp hv hTv hf hfI hT hcutT
    exact ⟨B,hB,fun b hb' => hb b (hBT hb')⟩
  have hsep := ((G.mem_cut_iff _ _ _).mp (hcut ▸ mem_singleton_self f)).2
  obtain ⟨_,hl,hr⟩ := mem_filter.mp hfI
  obtain ⟨B,hB,hb⟩ := side l r hl hr hsep (Or.inl ⟨rfl,rfl⟩)
  obtain ⟨D,hD,hd⟩ := side r l hr hl (fun h => hsep h.symm) (Or.inr ⟨rfl,rfl⟩)
  by_cases h : l ∈ S
  · have hn : r ∉ S := fun hr => hsep (iff_of_true h hr)
    exact ⟨⟨B,hB,fun b hb' => (hb b hb').mp h⟩,⟨D,hD,disjoint_left.mpr fun b hb' hs => hn ((hd b hb').mpr hs)⟩⟩
  · have hn : r ∈ S := by by_contra hn; exact hsep (iff_of_false h hn)
    exact ⟨⟨D,hD,fun b hb' => (hd b hb').mp hn⟩,⟨B,hB,disjoint_left.mpr fun b hb' hs => h ((hb b hb').mpr hs)⟩⟩

end WeightedECSS.Graph.Climb
