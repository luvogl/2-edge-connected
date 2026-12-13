module

public import Solution.Assembly.Hierarchy
import Solution.Graph.ComponentEdges
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! Assign each label to the smallest cluster containing both endpoints.
Inside a cluster the labels it owns are exactly the interchild labels. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph) (d : Guide G)

@[expose] def containingClusters (e : E G) : Finset (Shore G) :=
  (G.clusters d).filter fun C => e ∈ G.internal univ C

@[expose] def labelOwner (e : E G) : Shore G :=
  if h : (G.containingClusters d e).Nonempty then
    Classical.choose ((G.containingClusters d e).exists_min_image Finset.card h)
  else ∅

variable (hRoot : (univ : Shore G) ∈ G.clusters d)

include hRoot in
lemma owner_spec (e : E G) : G.labelOwner d e ∈ G.containingClusters d e ∧
    ∀ C ∈ G.containingClusters d e, G.labelOwner d e ⊆ C := by
  let S := G.containingClusters d e
  have hn : S.Nonempty := ⟨univ,mem_filter.mpr ⟨hRoot,by simp [internal]⟩⟩
  let F := Classical.choose (S.exists_min_image Finset.card hn)
  have he : G.labelOwner d e = F := by unfold labelOwner; rw [dite_eq_left hn]
  obtain ⟨hF,hMin⟩ := Classical.choose_spec (S.exists_min_image Finset.card hn)
  rw [he]
  refine ⟨hF,fun C hC => ?_⟩
  rcases G.clusters_laminar (mem_filter.mp hF).1 (mem_filter.mp hC).1 with hd | hs | hs
  · have hF' := (mem_filter.mp (mem_filter.mp hF).2).2.1
    have hC' := (mem_filter.mp (mem_filter.mp hC).2).2.1
    exact (disjoint_left.mp hd hF' hC').elim
  · exact hs
  · exact (eq_of_subset_of_card_le hs (hMin C hC)).ge

include hRoot in
lemma owner_mem (e : E G) : G.labelOwner d e ∈ G.clusters d :=
  (mem_filter.mp (G.owner_spec d hRoot e).1).1

include hRoot in
lemma owner_internal (e : E G) : e ∈ G.internal univ (G.labelOwner d e) :=
  (mem_filter.mp (G.owner_spec d hRoot e).1).2

include hRoot in
lemma owner_large (hLoop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (e : E G) :
    1 < (G.labelOwner d e).card := by
  have hi := (mem_filter.mp (G.owner_internal d hRoot e)).2
  exact one_lt_card.mpr ⟨_,hi.1,_,hi.2,hLoop e⟩

@[expose] def owned (C : Shore G) : Edges G := univ.filter fun e => G.labelOwner d e = C

include hRoot in
lemma owned_internal {A : Shore G} {e : E G} (h : e ∈ G.owned d A) :
    e ∈ G.internal univ A :=
  (mem_filter.mp h).2 ▸ G.owner_internal d hRoot e

lemma exists_child_containing {C D : Shore G} (hD : D ∈ G.clusters d) (hS : D ⊂ C) :
    ∃ U ∈ G.children d C, D ⊆ U := by
  let S := (G.clusters d).filter fun A => D ⊆ A ∧ A ⊂ C
  have hn : S.Nonempty := ⟨D,mem_filter.mpr ⟨hD,Subset.rfl,hS⟩⟩
  obtain ⟨U,hm,hMax⟩ := S.exists_max_image Finset.card hn
  obtain ⟨hU,hDU,hUC⟩ := mem_filter.mp hm
  refine ⟨U,mem_filter.mpr ⟨hU,hUC,?_⟩,hDU⟩
  rintro ⟨A,hA,hUA,hAC⟩
  exact (card_lt_card hUA).not_ge (hMax A (mem_filter.mpr ⟨hA,hDU.trans hUA.le,hAC⟩))

include hRoot in
lemma owned_iff {C : Shore G} {e : E G} (hC : C ∈ G.clusters d) :
    e ∈ G.owned d C ↔ e ∈ G.internal univ C ∧
      ¬ ∃ U ∈ G.children d C, e ∈ G.internal univ U := by
  refine ⟨?_,?_⟩
  · intro hm
    refine ⟨G.owned_internal d hRoot hm,?_⟩
    rintro ⟨U,hU,he⟩
    have hMin := (G.owner_spec d hRoot e).2 U (mem_filter.mpr ⟨(mem_filter.mp hU).1,he⟩)
    rw [(mem_filter.mp hm).2] at hMin
    exact (mem_filter.mp hU).2.1.not_ge hMin
  · rintro ⟨hIn,hNo⟩
    have hMin := (G.owner_spec d hRoot e).2 C (mem_filter.mpr ⟨hC,hIn⟩)
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra hn
    obtain ⟨U,hU,hLe⟩ := G.exists_child_containing d (G.owner_mem d hRoot e)
      (Finset.ssubset_iff_subset_ne.mpr ⟨hMin,hn⟩)
    have hE := (mem_filter.mp (G.owner_internal d hRoot e)).2
    exact hNo ⟨U,hU,mem_filter.mpr ⟨mem_univ _,hLe hE.1,hLe hE.2⟩⟩

include hRoot in
lemma owned_price_le (hLoop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (e : E G) :
    G.clusterPrice d (G.labelOwner d e) ≤ d e := by
  let C := G.labelOwner d e
  let A := G.threshold d (d e)
  let D := G.component A (G.ends e).1
  have hD : D ∈ G.components A := (G.mem_components_iff _ _).mpr ⟨_,rfl⟩
  have hLevel : d e ∈ G.priceLevels d := mem_insert_of_mem (mem_image_of_mem d (mem_univ _))
  have hDC : D ∈ G.clusters d := G.cluster_of_threshold hLevel hD
  have h1 : (G.ends e).1 ∈ D := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
  have hEdge : e ∈ A := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
  have h2 := (G.componentEnds hD hEdge).mp h1
  have he : e ∈ G.internal univ D := mem_filter.mpr ⟨mem_univ _,h1,h2⟩
  have hSub : C ⊆ D := (G.owner_spec d hRoot e).2 D (mem_filter.mpr ⟨hDC,he⟩)
  have hnC := G.owner_large d hRoot hLoop e
  have hnD := hnC.trans_le (card_le_card hSub)
  let h := G.birth_nonempty hDC hnD
  have hBirth : G.clusterPrice d D ≤ d e := by
    rw [G.clusterPrice_eq_birth h hnD]
    exact Rat.cast_le.mpr (G.birth_le h hLevel hD)
  by_cases hEq : C = D
  · change G.clusterPrice d C ≤ d e
    rwa [hEq]
  · exact (G.cluster_birth_strict d (G.owner_mem d hRoot e) hDC hnC
      (Finset.ssubset_iff_subset_ne.mpr ⟨hSub,hEq⟩)).le.trans hBirth

end WeightedECSS.Graph
