module

public import Model
import Solution.Graph.Connectivity

/-! Edges restricted to one connected component of a labelled multigraph. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS.Graph

variable (G : Graph)

/-- Restrict to the edges of a component, keeping vertex labels. -/
def componentEdges (A : Edges G) (C : Shore G) : Edges G := by
  classical
  exact A.filter fun e => (G.ends e).1 ∈ C

lemma mem_componentEdges {A : Edges G} {C : Shore G} {e : E G} :
    e ∈ G.componentEdges A C ↔ e ∈ A ∧ (G.ends e).1 ∈ C := by
  classical
  exact mem_filter

lemma componentEnds {A : Edges G} {C : Shore G} (hC : C ∈ G.components A) {e : E G}
    (he : e ∈ A) : (G.ends e).1 ∈ C ↔ (G.ends e).2 ∈ C := by
  obtain ⟨u, rfl⟩ := (mem_components_iff G A C).mp hC
  exact (cut_eq_empty_iff G _ _).mp (cut_component G A u) e he

lemma component_eq_of_mem {A : Edges G} {C : Shore G} (hC : C ∈ G.components A)
    {u : V G} (hu : u ∈ C) : G.component A u = C := by
  obtain ⟨r,rfl⟩ := (mem_components_iff G _ _).mp hC
  exact (component_eq_iff G _ _ _).mpr (joined_symm G ((mem_component_iff G _ _ _).mp hu))

lemma mem_biUnion_components_iff {A : Edges G} {Z : Finset (Shore G)} (hZ : Z ⊆ G.components A) (u : V G) :
    u ∈ Z.biUnion id ↔ G.component A u ∈ Z := by
  classical
  constructor
  · intro h
    obtain ⟨C,hC,hu⟩ := mem_biUnion.mp h
    exact (component_eq_of_mem G (hZ hC) hu).symm ▸ hC
  · intro hu
    exact mem_biUnion.mpr ⟨_,hu,(mem_component_iff G _ _ _).mpr (joined_refl G _ _)⟩

lemma joined_componentEdges_of_mem {A : Edges G} {C : Shore G} (hC : C ∈ G.components A)
    {u v : V G} (hu : u ∈ C) (hv : v ∈ C) : G.joined (G.componentEdges A C) u v := by
  classical
  have hjoined : G.joined A u v := by
    obtain ⟨r, rfl⟩ := (mem_components_iff G A C).mp hC
    exact joined_trans G (joined_symm G ((mem_component_iff G _ _ _).mp hu))
      ((mem_component_iff G _ _ _).mp hv)
  rw [joined_iff]
  intro S hS
  have hcut : G.cut A (S ∩ C) = ∅ := by
    rw [cut_eq_empty_iff] at hS ⊢
    intro e he
    have heq := componentEnds G hC he
    by_cases heC : (G.ends e).1 ∈ C
    · have hm := (mem_componentEdges G).mpr ⟨he, heC⟩
      simpa [heC, heq.mp heC] using hS e hm
    · have hm : (G.ends e).2 ∉ C := fun h => heC (heq.mpr h)
      simp [heC, hm]
  simpa [hu, hv] using (joined_iff G _ _ _).mp hjoined (S ∩ C) hcut

private lemma component_componentEdges {A : Edges G} {C : Shore G} (hC : C ∈ G.components A)
    (u : V G) : G.component (G.componentEdges A C) u = if u ∈ C then C else {u} := by
  classical
  by_cases hu : u ∈ C
  · rw [ite_eq_left hu]
    ext v
    rw [mem_component_iff]
    refine ⟨fun hv => ?_, joined_componentEdges_of_mem G hC hu⟩
    have hcut : G.cut (G.componentEdges A C) C = ∅ :=
      (cut_eq_empty_iff G _ _).mpr fun _ he => componentEnds G hC ((mem_componentEdges G).mp he).1
    exact ((joined_iff G _ _ _).mp hv C hcut).mp hu
  · rw [ite_eq_right hu]
    ext v
    rw [mem_component_iff]
    constructor
    · intro hv
      have hc : G.cut (G.componentEdges A C) {u} = ∅ := by
        rw [cut_eq_empty_iff]
        intro e he
        have he₁ := ((mem_componentEdges G).mp he).2
        have he₂ := (componentEnds G hC ((mem_componentEdges G).mp he).1).mp he₁
        have hn₁ : (G.ends e).1 ≠ u := fun h => hu (h ▸ he₁)
        have hn₂ : (G.ends e).2 ≠ u := fun h => hu (h ▸ he₂)
        simp [hn₁, hn₂]
      exact ((joined_iff G _ _ _).mp hv _ hc).mp (mem_singleton_self u)
    · intro hv
      obtain rfl := mem_singleton.mp hv
      exact joined_refl G _ _

lemma card_componentEdges_add_one {A : Edges G} {C : Shore G} (hA : G.forest A)
    (hC : C ∈ G.components A) : (G.componentEdges A C).card + 1 = C.card := by
  classical
  obtain ⟨r, hr⟩ := (mem_components_iff G A C).mp hC
  have hrC : r ∈ C := hr ▸ (mem_component_iff G _ _ _).mpr (joined_refl G A r)
  have hcomp : G.components (G.componentEdges A C) =
      insert C ((univ \ C).image fun u => ({u} : Shore G)) := by
    ext U
    rw [mem_components_iff, mem_insert]
    constructor
    · rintro ⟨u, hu⟩
      rw [component_componentEdges G hC] at hu
      split at hu
      · exact Or.inl hu.symm
      · rename_i hn
        exact Or.inr (mem_image.mpr ⟨u, by simp [hn], hu⟩)
    · rintro (rfl | h)
      · exact ⟨r, by rw [component_componentEdges G hC, ite_eq_left hrC]⟩
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
        exact ⟨u, by rw [component_componentEdges G hC, ite_eq_right (mem_sdiff.mp hu).2]⟩
  have hni : C ∉ (univ \ C).image fun u => ({u} : Shore G) := by
    rintro h
    obtain ⟨u, hu, he⟩ := mem_image.mp h
    exact (mem_sdiff.mp hu).2 (he ▸ mem_singleton_self u)
  have hb : G.forest (G.componentEdges A C) :=
    forest_mono G hA fun _ he => ((mem_componentEdges G).mp he).1
  have hf := forest_card G _ hb
  rw [hcomp, card_insert_of_notMem hni, card_image_of_injective _ singleton_injective] at hf
  have hs := card_sdiff_add_card_eq_card (subset_univ C)
  rw [card_univ, Fintype.card_fin] at hs
  omega

lemma degree_componentEdges {A : Edges G} {C : Shore G} (hC : C ∈ G.components A) (v : V G) :
    G.degree (G.componentEdges A C) v = if v ∈ C then G.degree A v else 0 := by
  classical
  by_cases hv : v ∈ C
  · rw [ite_eq_left hv]
    unfold degree
    apply congrArg Finset.card
    ext e
    simp only [mem_cut_iff, mem_componentEdges, mem_singleton]
    constructor
    · tauto
    · rintro ⟨he, hn⟩
      refine ⟨⟨he, ?_⟩, hn⟩
      by_cases h₁ : (G.ends e).1 = v
      · exact h₁ ▸ hv
      · have h₂ : (G.ends e).2 = v := by by_contra h₂; exact hn (iff_of_false h₁ h₂)
        exact (componentEnds G hC he).mpr (h₂ ▸ hv)
  · rw [ite_eq_right hv]
    apply card_eq_zero.mpr
    rw [cut_eq_empty_iff]
    intro e he
    obtain ⟨heA, he₁⟩ := (mem_componentEdges G).mp he
    have he₂ := (componentEnds G hC heA).mp he₁
    have hn₁ : (G.ends e).1 ≠ v := fun h => hv (h ▸ he₁)
    have hn₂ : (G.ends e).2 ≠ v := fun h => hv (h ▸ he₂)
    simp [hn₁, hn₂]

end WeightedECSS.Graph
