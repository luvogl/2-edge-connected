module

public import Solution.Ascending.TerminalMergerBounds
import Solution.Graph.Connectivity
import Solution.Graph.ComponentEdges
import Mathlib.Tactic

/-! Identify the parent and its children inside the working graph. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

theorem working_parent_flat {i : ℕ} {A : Edges G} {C : Shore G} (ha : a.valid) (hp : a.prefixOK i A)
    (hC : C ∈ a.parts (i+1)) : G.cut A C = ∅ := by
  apply component_flat _ hC
  intro e he
  exact mem_sdiff.mpr ⟨mem_univ _,fun hr => disjoint_left.mp hp.2.1 he (a.rest_succ_subset ha i hr)⟩

theorem mem_workingShore_iff {i : ℕ} {A : Edges G} {S : Shore G} (hG : 0 < G.n)
    (hS : G.cut (a.workingInterior i A) S = ∅) (u : V G) :
    a.workingVertex i A hG u ∈ a.workingShore i A hG S ↔ u ∈ S := by
  have hl := G.denseLift_image (a.workingInterior i A) hG S hS
  change G.denseComponent (a.workingInterior i A) hG u ∈ S.image (G.denseComponent (a.workingInterior i A) hG) ↔ _
  rw [← G.mem_denseLift_iff,hl]

theorem working_external_supported {i : ℕ} {A : Edges G} {C : Shore G} (hG : 0 < G.n) :
    a.external i C ⊆ (a.workingGraph i A hG).internal univ (a.workingShore i A hG C) := by
  intro e he
  have hends := (mem_filter.mp (mem_filter.mp he).1).2
  exact mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨_,hends.1,rfl⟩,mem_image.mpr ⟨_,hends.2,rfl⟩⟩

theorem working_bankChildren {i : ℕ} {A : Edges G} {C : Shore G} (hG : 0 < G.n)
    (ha : a.valid) (hp : a.prefixOK i A) (hC : C ∈ a.parts (i+1)) :
    (a.workingGraph i A hG).bankChildren (a.workingForest i A) (a.workingShore i A hG C) =
      (a.kids i C).image (a.workingShore i A hG) := by
  rw [bankChildren,a.workingGraph_components,hp.2.2]
  ext S
  simp only [mem_filter,mem_image]
  constructor
  · rintro ⟨⟨v,hv,rfl⟩,hS⟩
    refine ⟨v,mem_filter.mpr ⟨hv,?_⟩,rfl⟩
    intro u hu
    have hc : G.cut (a.workingInterior i A) C = ∅ :=
      subset_empty.mp ((G.cut_mono sdiff_subset C).trans_eq (a.working_parent_flat ha hp hC))
    exact (a.mem_workingShore_iff hG hc u).mp (hS (mem_image.mpr ⟨u,hu,rfl⟩))
  · rintro ⟨v,hv,rfl⟩
    exact ⟨⟨v,(mem_filter.mp hv).1,rfl⟩,image_subset_image (mem_filter.mp hv).2⟩

theorem working_bankChildren_card {i : ℕ} {A : Edges G} {C : Shore G} (hG : 0 < G.n)
    (ha : a.valid) (hp : a.prefixOK i A) (hC : C ∈ a.parts (i+1)) :
    ((a.workingGraph i A hG).bankChildren (a.workingForest i A) (a.workingShore i A hG C)).card = (a.kids i C).card := by
  rw [a.working_bankChildren hG ha hp hC]
  exact card_image_of_injOn fun _ hs _ ht he =>
    a.workingShore_injOn i A hG (hp.2.2.symm ▸ (mem_filter.mp hs).1) (hp.2.2.symm ▸ (mem_filter.mp ht).1) he

theorem working_bankChildren_cover {i : ℕ} {A : Edges G} {C : Shore G} (hG : 0 < G.n)
    (ha : a.valid) (hp : a.prefixOK i A) (hC : C ∈ a.parts (i+1)) :
    ((a.workingGraph i A hG).bankChildren (a.workingForest i A) (a.workingShore i A hG C)).biUnion id =
      a.workingShore i A hG C := by
  rw [a.working_bankChildren hG ha hp hC]
  conv_rhs => rw [← a.kids_biUnion ha i C hC]; unfold workingShore
  ext u
  simp only [mem_biUnion,mem_image,id_eq]
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,hu⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact ⟨x,⟨v,hv,hx⟩,rfl⟩
  · rintro ⟨x,⟨v,hv,hx⟩,rfl⟩
    exact ⟨a.workingShore i A hG v,⟨v,hv,rfl⟩,mem_image.mpr ⟨x,hx,rfl⟩⟩

theorem working_child_slack {i : ℕ} {A : Edges G} {C v : Shore G} (hG : 0 < G.n)
    (hp : a.prefixOK i A) (hC : a.large i C) (hv : v ∈ a.kids i C) :
    (a.workingGraph i A hG).childSlack a.x (a.workingShore i A hG v) = G.halfSlack a.x v := by
  have hN : 2 ≤ (a.kids i C).card := by have := hC.2; norm_num [largeL] at this; omega
  have hvA : v ∈ G.components A := hp.2.2.symm ▸ (mem_filter.mp hv).1
  have hvP := a.kid_proper i C hN v hv
  have hFlat : G.cut (a.workingInterior i A) v = ∅ := component_flat sdiff_subset hvA
  have he := a.workingGraph_cut hG univ hFlat
  change ((a.workingGraph i A hG).mass a.x ((a.workingGraph i A hG).cut univ (a.workingShore i A hG v)) - 2)/2 = _
  rw [he]
  simp only [halfSlack,ite_eq_right hvP.2,mass]
  ring

theorem external_connects_parent {i : ℕ} {A : Edges G} {C : Shore G} (ha : a.valid) (hp : a.prefixOK i A)
    (hC : C ∈ a.parts (i+1)) : ∀ u ∈ C, ∀ v ∈ C, G.joined (A ∪ a.external i C) u v := by
  intro u hu v hv
  let P := (univ : Edges G) \ a.rest (i+1)
  have hconn := G.joined_componentEdges_of_mem (A := P) hC hu hv
  apply (G.joined_iff _ _ _).mpr
  intro S hS
  rw [G.cut_union,union_eq_empty] at hS
  apply (G.joined_iff _ _ _).mp hconn S ?_
  apply (G.cut_eq_empty_iff _ _).mpr
  intro e he
  obtain ⟨heP,hleft⟩ := G.mem_componentEdges.mp he
  have hright := (G.componentEnds hC heP).mp hleft
  obtain ⟨D,hD,hLD⟩ := mem_biUnion.mp (show (G.ends e).1 ∈ (a.kids i C).biUnion id from by
    rw [a.kids_biUnion ha i C hC]
    exact hleft)
  have hD' := (mem_filter.mp hD).1
  by_cases hrightD : (G.ends e).2 ∈ D
  · have hDA : D ∈ G.components A := hp.2.2.symm ▸ hD'
    exact (G.joined_iff _ _ _).mp (G.joined_mono (fun _ hf => (G.mem_componentEdges.mp hf).1)
      (G.joined_componentEdges_of_mem hDA hLD hrightD)) S hS.1
  · have heN : e ∈ a.now i := by
      rw [a.band_eq_rest_diff]
      refine mem_sdiff.mpr ⟨?_,(mem_sdiff.mp heP).2⟩
      by_contra hn
      have h := (G.mem_cut_iff (univ \ a.rest i) D e).mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hn⟩,
        fun h => hrightD (h.mp hLD)⟩
      rw [component_flat (subset_refl (univ \ a.rest i)) hD'] at h
      exact notMem_empty e h
    have heX : e ∈ a.external i C := mem_filter.mpr ⟨mem_filter.mpr ⟨heN,hleft,hright⟩,D,hD,
      (G.mem_cut_iff _ _ _).mpr ⟨mem_univ _,fun he => hrightD (he.mp hLD)⟩⟩
    exact (G.cut_eq_empty_iff _ _).mp hS.2 e heX

end WeightedECSS.Graph.Climb
