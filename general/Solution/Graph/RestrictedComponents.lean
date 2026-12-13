module

public import Solution.Graph.ComponentRefinement
public import Solution.Graph.ComponentEdges
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! Restricting the labels to one component of an ambient graph leaves
the finer components inside that shore and isolates the other vertices. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph

variable (G : Graph)

theorem component_internal {A B : Edges G} (hAB : A ⊆ B) {C : Shore G}
    (hC : C ∈ G.components B) (u : V G) :
    G.component (G.internal A C) u = if u ∈ C then G.component A u else {u} := by
  by_cases hu : u ∈ C
  · rw [ite_eq_left hu]
    ext v
    rw [mem_component_iff,mem_component_iff]
    refine ⟨joined_mono G (filter_subset _ _),fun h => ?_⟩
    let D := G.component A u
    have hD : D ∈ G.components A := (mem_components_iff G _ _).mpr ⟨u,rfl⟩
    have hDC := G.component_subset_of_mem hAB hC hu
    have hSu : u ∈ D := (mem_component_iff G _ _ _).mpr (joined_refl G _ _)
    have hSv : v ∈ D := (mem_component_iff G _ _ _).mpr h
    apply joined_mono G _ (G.joined_componentEdges_of_mem hD hSu hSv)
    intro e he
    obtain ⟨he,hL⟩ := (G.mem_componentEdges).mp he
    exact mem_filter.mpr ⟨he,hDC hL,hDC ((G.componentEnds hD he).mp hL)⟩
  · rw [ite_eq_right hu]
    ext v
    rw [mem_component_iff,mem_singleton]
    have hc : G.cut (G.internal A C) {u} = ∅ := by
      apply (cut_eq_empty_iff G _ _).mpr
      intro e he
      simp only [mem_singleton]
      obtain ⟨_,hL,hR⟩ := mem_filter.mp he
      exact iff_of_false (fun h => hu (h ▸ hL)) (fun h => hu (h ▸ hR))
    exact ⟨fun h => mem_singleton.mp (((joined_iff G _ _ _).mp h _ hc).mp (mem_singleton_self u)),
      fun h => h ▸ joined_refl G _ _⟩

theorem components_internal {A B : Edges G} (hAB : A ⊆ B) {C : Shore G}
    (hC : C ∈ G.components B) :
    G.components (G.internal A C) = G.subcomponents A C ∪ ((univ \ C).image fun u => ({u} : Shore G)) := by
  ext D
  rw [mem_components_iff]
  constructor
  · rintro ⟨u,hu⟩
    rw [G.component_internal hAB hC] at hu
    by_cases h : u ∈ C
    · rw [ite_eq_left h] at hu
      exact mem_union_left _ (mem_filter.mpr
        ⟨(mem_components_iff G _ _).mpr ⟨u,hu⟩,hu ▸ G.component_subset_of_mem hAB hC h⟩)
    · rw [ite_eq_right h] at hu
      exact mem_union_right _ (mem_image.mpr ⟨u,mem_sdiff.mpr ⟨mem_univ _,h⟩,hu⟩)
  · intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨ha,hsub⟩ := mem_filter.mp h
      obtain ⟨u,hu⟩ := (mem_components_iff G _ _).mp ha
      have huc : u ∈ C := hsub (hu ▸ (mem_component_iff G _ _ _).mpr (joined_refl G _ _))
      exact ⟨u,by rw [G.component_internal hAB hC,ite_eq_left huc,hu]⟩
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact ⟨u,by rw [G.component_internal hAB hC,ite_eq_right (mem_sdiff.mp hu).2]⟩

theorem components_internal_card {A B : Edges G} (hAB : A ⊆ B) {C : Shore G}
    (hC : C ∈ G.components B) :
    (G.components (G.internal A C)).card =
      (G.subcomponents A C).card + (univ \ C).card := by
  rw [G.components_internal hAB hC,card_union_of_disjoint,card_image_of_injective _ singleton_injective]
  apply disjoint_left.mpr
  intro D hD hS
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hS
  exact (mem_sdiff.mp hu).2 ((mem_filter.mp hD).2 (mem_singleton_self _))

theorem subcomponents_self {A : Edges G} {C : Shore G} (hC : C ∈ G.components A) :
    G.subcomponents A C = {C} := by
  ext B
  rw [mem_singleton]
  constructor
  · intro hB
    obtain ⟨hB,hBC⟩ := mem_filter.mp hB
    by_contra hn
    obtain ⟨u,hu⟩ := G.components_nonempty A hB
    exact disjoint_left.mp (G.components_disjoint A B hB C hC hn) hu (hBC hu)
  · rintro rfl
    exact mem_filter.mpr ⟨hC,Subset.rfl⟩

end Graph
end WeightedECSS
