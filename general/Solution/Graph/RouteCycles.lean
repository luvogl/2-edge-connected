module

public import Solution.Graph.ForestPaths
import Solution.Graph.RobustConnectivity
import Solution.Paths.PruneConditions
import Mathlib.Tactic

/-! A route and its exterior label protect each other. Two such cycles can
replace their unique common tree edge. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def routeCycle (T : Edges G) (e : E G) : Edges G := insert e (G.route T e)

theorem routeCycle_cut_ne_one {T : Edges G} (hT : G.tree T) {e : E G} (he : e ∉ T) (S : Shore G) :
    (G.cut (G.routeCycle T e) S).card ≠ 1 := by
  intro hcard
  obtain ⟨f,hf⟩ := card_eq_one.mp hcard
  have hfC : f ∈ G.cut (G.routeCycle T e) S := hf ▸ mem_singleton_self f
  have hfA := ((G.mem_cut_iff _ _ _).mp hfC).1
  have hj := (G.path_connected hT.1 (hT.2 (G.ends e).1 (G.ends e).2)).1
  by_cases h : f = e
  · subst f
    have hcut : G.cut (G.route T e) S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro g hg
      have hg' := G.cut_mono (subset_insert e (G.route T e)) S hg
      have heq : g = e := mem_singleton.mp (hf ▸ hg')
      exact he (heq ▸ G.path_subset _ _ _ ((G.mem_cut_iff _ _ _).mp hg).1)
    exact ((G.mem_cut_iff _ _ _).mp hfC).2 ((G.joined_iff _ _ _).mp hj S hcut)
  · have hfpath : f ∈ G.route T e := (mem_insert.mp hfA).resolve_left h
    have hP : G.cut (G.route T e) S = {f} := by
      apply Subset.antisymm
      · exact hf ▸ G.cut_mono (subset_insert e _) S
      · exact singleton_subset_iff.mpr ((G.mem_cut_iff _ _ _).mpr ⟨hfpath,((G.mem_cut_iff _ _ _).mp hfC).2⟩)
    have heS : (G.ends e).1 ∈ S ↔ (G.ends e).2 ∈ S := by
      by_contra hn
      have heC : e ∈ G.cut (G.routeCycle T e) S :=
        (G.mem_cut_iff _ _ _).mpr ⟨mem_insert_self _ _,hn⟩
      exact h (mem_singleton.mp (hf ▸ heC)).symm
    have hsmall := (G.joined_erase_iff_of_singleton_cut hP hj).mpr heS
    exact (mem_filter.mp hfpath).2.2 (G.joined_mono (erase_subset_erase f (G.path_subset _ _ _)) hsmall)

theorem routeCycle_protected {T : Edges G} (hT : G.tree T) {e : E G} (he : e ∉ T) {f : E G}
    (hf : f ∈ G.routeCycle T e) : G.protectedLabel (G.routeCycle T e) f := by
  intro S hs
  have hcut : f ∈ G.cut (G.routeCycle T e) S :=
    (G.mem_cut_iff _ _ _).mpr ⟨hf,fun h => hs.2 (h.mp hs.1)⟩
  have hpos := card_pos.mpr (show (G.cut (G.routeCycle T e) S).Nonempty from ⟨f,hcut⟩)
  have hno := G.routeCycle_cut_ne_one hT he S
  omega

theorem routeCycles_joined_protected {T : Edges G} (hT : G.tree T) {a b k : E G}
    (ha : a ∉ T) (hb : b ∉ T) (hneq : a ≠ b) (hi : G.route T a ∩ G.route T b = {k}) :
    ∀ f ∈ G.routeCycle T a ∪ G.routeCycle T b,
      G.protectedLabel ((G.routeCycle T a ∪ G.routeCycle T b).erase k) f := by
  let A := G.routeCycle T a
  let B := G.routeCycle T b
  have hab : A ∩ B = {k} := by
    have hrouteA : a ∉ G.route T b := fun h => ha (G.path_subset _ _ _ h)
    have hrouteB : b ∉ G.route T a := fun h => hb (G.path_subset _ _ _ h)
    rw [← hi]
    ext f
    simp only [A,B,routeCycle,mem_inter,mem_insert]
    by_cases h : f = a
    · subst f; simp [hneq,hrouteA]
    by_cases h' : f = b
    · subst f; simp [Ne.symm hneq,hrouteB]
    simp [h,h']
  have hkAB : k ∈ A ∩ B := hab ▸ mem_singleton_self k
  intro f hf S hs
  by_cases hc : k ∈ G.cut univ S
  · have aux {W : Edges G} (hW : k ∈ W) (hcard : (G.cut W S).card ≠ 1) : ∃ w ∈ G.cut W S, w ≠ k := by
      have hk := (G.mem_cut_iff _ _ _).mpr ⟨hW,((G.mem_cut_iff _ _ _).mp hc).2⟩
      have hn : ¬ G.cut W S ⊆ {k} := fun h => hcard (by rw [Subset.antisymm h (singleton_subset_iff.mpr hk),card_singleton])
      obtain ⟨w,hw,hn⟩ := not_subset.mp hn
      exact ⟨w,hw,fun h => hn (h ▸ mem_singleton_self w)⟩
    obtain ⟨u,hu,hun⟩ := aux (mem_inter.mp hkAB).1 (G.routeCycle_cut_ne_one hT ha S)
    obtain ⟨v,hv,hvn⟩ := aux (mem_inter.mp hkAB).2 (G.routeCycle_cut_ne_one hT hb S)
    have hvu : u ≠ v := by
      intro heq
      have hw : u ∈ A ∩ B := mem_inter.mpr ⟨((G.mem_cut_iff _ _ _).mp hu).1,
        heq.symm ▸ ((G.mem_cut_iff _ _ _).mp hv).1⟩
      exact hun (mem_singleton.mp (hab ▸ hw))
    have hu' : u ∈ G.cut ((A ∪ B).erase k) S := (G.mem_cut_iff _ _ _).mpr
      ⟨mem_erase.mpr ⟨hun,mem_union_left _ (((G.mem_cut_iff _ _ _).mp hu).1)⟩,((G.mem_cut_iff _ _ _).mp hu).2⟩
    have hv' : v ∈ G.cut ((A ∪ B).erase k) S := (G.mem_cut_iff _ _ _).mpr
      ⟨mem_erase.mpr ⟨hvn,mem_union_right _ (((G.mem_cut_iff _ _ _).mp hv).1)⟩,((G.mem_cut_iff _ _ _).mp hv).2⟩
    have hc' := card_le_card (insert_subset hu' (singleton_subset_iff.mpr hv'))
    rwa [card_pair hvu] at hc'
  · have hnot : k ∉ G.cut (A ∪ B) S := fun h => hc (G.cut_mono (subset_univ _) S h)
    have heq : G.cut ((A ∪ B).erase k) S = G.cut (A ∪ B) S := by rw [G.cut_erase,erase_eq_of_notMem hnot]
    rw [heq]
    rcases mem_union.mp hf with hf | hf
    · exact (G.routeCycle_protected hT ha hf S hs).trans (card_le_card (G.cut_mono subset_union_left S))
    · exact (G.routeCycle_protected hT hb hf S hs).trans (card_le_card (G.cut_mono subset_union_right S))

theorem protected_of_route_covered {T H : Edges G} (hT : G.tree T) {e : E G}
    (h : ∀ f ∈ G.route T e, G.protectedLabel H f) : G.protectedLabel H e := by
  intro S hs
  obtain ⟨f,hf⟩ := (G.path_connected hT.1 (hT.2 (G.ends e).1 (G.ends e).2)).1 S hs
  exact G.cut_card_of_protected (h f ((G.mem_cut_iff _ _ _).mp hf).1) (G.cut_mono (subset_univ _) S hf)

end WeightedECSS.Graph
