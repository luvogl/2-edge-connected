module

public import Solution.Graph.CutSums
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Adding labels merges old components into disjoint nonempty groups. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace WeightedECSS.Graph

variable (G : Graph)

/-- The old components contained in the given new component. -/
@[expose] def subcomponents (A : Edges G) (C : Shore G) : Finset (Shore G) :=
  (G.components A).filter (· ⊆ C)

theorem subcomponents_cover {A B : Edges G} (hAB : A ⊆ B) {C : Shore G} (hC : C ∈ G.components B) :
    (G.subcomponents A C).biUnion id = C := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨D,hD,hv⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp hD).2 hv
  · intro hv
    obtain ⟨u,rfl⟩ := (mem_components_iff G B C).mp hC
    refine mem_biUnion.mpr ⟨G.component A v, mem_filter.mpr
      ⟨(mem_components_iff G A _).mpr ⟨v,rfl⟩, ?_⟩,
      (mem_component_iff G A v v).mpr (joined_refl G A v)⟩
    intro w hw
    exact (mem_component_iff G B u w).mpr (joined_trans G
      ((mem_component_iff G B u v).mp hv) (joined_mono G hAB ((mem_component_iff G A v w).mp hw)))

theorem subcomponents_partition {A B : Edges G} (hAB : A ⊆ B) :
    (G.components B).biUnion (G.subcomponents A) = G.components A := by
  classical
  ext C
  constructor
  · rintro h
    obtain ⟨D,_,hD⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hD).1
  · intro h
    obtain ⟨u,rfl⟩ := (mem_components_iff G A _).mp h
    exact mem_biUnion.mpr ⟨G.component B u, (mem_components_iff G B _).mpr ⟨u,rfl⟩,
      mem_filter.mpr ⟨h,fun v hv => (mem_component_iff G B _ _).mpr
        (joined_mono G hAB ((mem_component_iff G A _ _).mp hv))⟩⟩

theorem subcomponents_disjoint (A B : Edges G) :
    (↑(G.components B) : Set (Shore G)).PairwiseDisjoint (G.subcomponents A) := by
  intro C hC D hD hne
  apply disjoint_left.mpr
  intro F hF hF'
  obtain ⟨hFA,hFC⟩ := mem_filter.mp hF
  obtain ⟨v,hv⟩ := G.components_nonempty A hFA
  exact (disjoint_left.mp (G.components_disjoint B C hC D hD hne)) (hFC hv)
    ((mem_filter.mp hF').2 hv)

theorem subcomponents_nonempty {A B : Edges G} (hAB : A ⊆ B) {C : Shore G} (hC : C ∈ G.components B) :
    (G.subcomponents A C).Nonempty := by
  obtain ⟨v,hv⟩ := G.components_nonempty B hC
  rw [← G.subcomponents_cover hAB hC] at hv
  obtain ⟨D,hD,_⟩ := mem_biUnion.mp hv
  exact ⟨D,hD⟩

theorem sum_subcomponents_card {A B : Edges G} (hAB : A ⊆ B) :
    (∑ C ∈ G.components B, (G.subcomponents A C).card) = (G.components A).card := by
  rw [← card_biUnion (G.subcomponents_disjoint A B), G.subcomponents_partition hAB]

theorem components_card_antitone {A B : Edges G} (hAB : A ⊆ B) :
    (G.components B).card ≤ (G.components A).card := by
  rw [← G.sum_subcomponents_card hAB]
  calc
    _ = ∑ _ ∈ G.components B, (1 : ℕ) := by simp
    _ ≤ _ := sum_le_sum fun C hC => card_pos.mpr (G.subcomponents_nonempty hAB hC)

theorem sum_subcomponents_excess {A B : Edges G} (hAB : A ⊆ B) :
    (∑ C ∈ G.components B, ((G.subcomponents A C).card - 1)) =
      (G.components A).card - (G.components B).card := by
  have he : (∑ C ∈ G.components B, ((G.subcomponents A C).card - 1)) +
      (G.components B).card = (G.components A).card := by
    calc
      _ = ∑ C ∈ G.components B, ((G.subcomponents A C).card - 1 + 1) := by
        simp [sum_add_distrib]
      _ = ∑ C ∈ G.components B, (G.subcomponents A C).card :=
        sum_congr rfl fun C hC => Nat.sub_add_cancel (card_pos.mpr (G.subcomponents_nonempty hAB hC))
      _ = _ := G.sum_subcomponents_card hAB
  omega

theorem sum_selected_subcomponents {A B : Edges G} (hAB : A ⊆ B) {Q : Finset (Shore G)}
    (hQ : Q ⊆ G.components A) :
    (∑ C ∈ G.components B, (G.subcomponents A C ∩ Q).card) = Q.card := by
  have he : (G.components B).biUnion (fun C => G.subcomponents A C ∩ Q) = Q := by
    ext D
    simp only [mem_biUnion,mem_inter]
    constructor
    · rintro ⟨_,_,_,h⟩
      exact h
    · intro h
      have h' := hQ h
      rw [← G.subcomponents_partition hAB] at h'
      obtain ⟨C,hC,hD⟩ := mem_biUnion.mp h'
      exact ⟨C,hC,hD,h⟩
  calc
    _ = ((G.components B).biUnion (fun C => G.subcomponents A C ∩ Q)).card := by
      symm
      apply card_biUnion
      intro X hX Y hY hne
      exact (G.subcomponents_disjoint A B hX hY hne).mono inter_subset_left inter_subset_left
    _ = Q.card := congrArg Finset.card he

theorem component_subset_of_mem {A B : Edges G} (hAB : A ⊆ B) {C : Shore G}
    (hC : C ∈ G.components B) {u : V G} (hu : u ∈ C) : G.component A u ⊆ C := by
  intro v hv
  obtain ⟨p,rfl⟩ := (mem_components_iff G B C).mp hC
  exact (mem_component_iff G _ _ _).mpr (joined_trans G
    ((mem_component_iff G _ _ _).mp hu)
    (joined_mono G hAB ((mem_component_iff G _ _ _).mp hv)))

end WeightedECSS.Graph
