module

public import Solution.Packing.Hull
import Mathlib.Tactic

/-! Intersecting tight sets and the partition of arcs by their smallest tight sets. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph

variable (G : Graph)

@[expose] def packingTight (D : Arcs G) (S : Shore G) : Prop :=
  S.Nonempty ∧ (D ∩ G.insideArcs S).card = 2 * (S.card - 1)

theorem insideArcs_mono {S T : Shore G} (h : S ⊆ T) :
    G.insideArcs S ⊆ G.insideArcs T := by
  intro a ha
  have he := (mem_filter.mp ha).2
  exact mem_filter.mpr ⟨mem_univ _,h he.1,h he.2⟩

theorem insideArcs_inter (S T : Shore G) :
    G.insideArcs (S ∩ T) = G.insideArcs S ∩ G.insideArcs T := by
  ext a
  simp only [insideArcs,mem_filter,mem_univ,true_and,mem_inter]
  tauto

theorem insideArcs_univ : G.insideArcs univ = univ := by
  ext a
  simp [insideArcs]

theorem packingTight_univ {r : V G} {D : Arcs G} (hD : G.packing r D) :
    G.packingTight D univ := by
  refine ⟨⟨r,mem_univ _⟩,?_⟩
  rw [G.insideArcs_univ,inter_univ,G.packing_card hD,card_univ,Fintype.card_fin]

theorem packingTight_uncross {D : Arcs G} (hD : G.twoForests D) {S T : Shore G}
    (hS : G.packingTight D S) (hT : G.packingTight D T) (hi : (S ∩ T).Nonempty) :
    G.packingTight D (S ∩ T) ∧ G.packingTight D (S ∪ T) ∧
      D ∩ G.insideArcs (S ∪ T) = (D ∩ G.insideArcs S) ∪ (D ∩ G.insideArcs T) := by
  have hu : (S ∪ T).Nonempty := hS.1.mono subset_union_left
  have he : (D ∩ G.insideArcs S) ∩ (D ∩ G.insideArcs T) = D ∩ G.insideArcs (S ∩ T) := by
    rw [G.insideArcs_inter]
    ext a
    simp only [mem_inter]
    tauto
  have hs : (D ∩ G.insideArcs S) ∪ (D ∩ G.insideArcs T) ⊆ D ∩ G.insideArcs (S ∪ T) :=
    union_subset
      (inter_subset_inter Subset.rfl (G.insideArcs_mono subset_union_left))
      (inter_subset_inter Subset.rfl (G.insideArcs_mono subset_union_right))
  have vc := card_union_add_card_inter S T
  have ac := card_union_add_card_inter (D ∩ G.insideArcs S) (D ∩ G.insideArcs T)
  rw [he,hS.2,hT.2] at ac
  have hb₁ := G.twoForests_internal_card hD (S ∩ T) hi
  have hb₂ := G.twoForests_internal_card hD (S ∪ T) hu
  have hc := card_le_card hs
  have hnS := card_pos.mpr hS.1
  have hnT := card_pos.mpr hT.1
  have hni := card_pos.mpr hi
  have hnu := card_pos.mpr hu
  exact ⟨⟨hi,by omega⟩,⟨hu,by omega⟩,(eq_of_subset_of_card_le hs (by omega)).symm⟩

@[expose] def commonTight (D N : Arcs G) (S : Shore G) : Prop :=
  G.packingTight D S ∧ G.packingTight N S

theorem tightGroup_exists {r : V G} {D N : Arcs G}
    (hD : G.packing r D) (hN : G.packing r N) (a : Arc G) :
    ∃ S : Shore G, G.commonTight D N S ∧ a ∈ G.insideArcs S ∧
      ∀ T : Shore G, G.commonTight D N T → a ∈ G.insideArcs T → S ⊆ T := by
  let f : Finset (Shore G) := univ.filter fun S => G.commonTight D N S ∧ a ∈ G.insideArcs S
  have hf : f.Nonempty :=
    ⟨univ,mem_filter.mpr ⟨mem_univ _,⟨G.packingTight_univ hD,G.packingTight_univ hN⟩,
      by rw [G.insideArcs_univ]; exact mem_univ _⟩⟩
  obtain ⟨S,hS,hmin⟩ := Finset.exists_min_image f Finset.card hf
  obtain ⟨hSt,haS⟩ := (mem_filter.mp hS).2
  refine ⟨S,hSt,haS,fun T hT haT => ?_⟩
  have hai : a ∈ G.insideArcs (S ∩ T) := by rw [G.insideArcs_inter]; exact mem_inter.mpr ⟨haS,haT⟩
  have hi : (S ∩ T).Nonempty := ⟨_,(mem_filter.mp hai).2.1⟩
  have hit : G.commonTight D N (S ∩ T) :=
    ⟨(G.packingTight_uncross (G.packing_twoForests hD) hSt.1 hT.1 hi).1,
      (G.packingTight_uncross (G.packing_twoForests hN) hSt.2 hT.2 hi).1⟩
  have he := eq_of_subset_of_card_le inter_subset_left
    (hmin (S ∩ T) (mem_filter.mpr ⟨mem_univ _,hit,hai⟩))
  exact he ▸ inter_subset_right

@[expose] def tightGroup {r : V G} {D N : Arcs G} (hD : G.packing r D)
    (hN : G.packing r N) (a : Arc G) : Shore G :=
  Classical.choose (G.tightGroup_exists hD hN a)

theorem tightGroup_common {r : V G} {D N : Arcs G}
    (hD : G.packing r D) (hN : G.packing r N) (a : Arc G) :
    G.commonTight D N (G.tightGroup hD hN a) :=
  (Classical.choose_spec (G.tightGroup_exists hD hN a)).1

theorem mem_inside_tightGroup {r : V G} {D N : Arcs G}
    (hD : G.packing r D) (hN : G.packing r N) (a : Arc G) :
    a ∈ G.insideArcs (G.tightGroup hD hN a) :=
  (Classical.choose_spec (G.tightGroup_exists hD hN a)).2.1

theorem tightGroup_subset_iff {r : V G} {D N : Arcs G}
    (hD : G.packing r D) (hN : G.packing r N) (a : Arc G) {S : Shore G}
    (hS : G.commonTight D N S) :
    G.tightGroup hD hN a ⊆ S ↔ a ∈ G.insideArcs S :=
  ⟨fun h => G.insideArcs_mono h (G.mem_inside_tightGroup hD hN a),
    (Classical.choose_spec (G.tightGroup_exists hD hN a)).2.2 S hS⟩

theorem tightGroup_refines {r : V G} {D N : Arcs G}
    (hD : G.packing r D) (hN : G.packing r N) {a b : Arc G}
    (h : G.tightGroup hD hD a = G.tightGroup hD hD b) :
    G.tightGroup hD hN a = G.tightGroup hD hN b := by
  have hin (S : Shore G) (hS : G.commonTight D N S) :
      a ∈ G.insideArcs S ↔ b ∈ G.insideArcs S := by
    rw [← G.tightGroup_subset_iff hD hD a ⟨hS.1,hS.1⟩,
      ← G.tightGroup_subset_iff hD hD b ⟨hS.1,hS.1⟩,h]
  apply Subset.antisymm
  · rw [G.tightGroup_subset_iff hD hN a (G.tightGroup_common hD hN b),
      hin _ (G.tightGroup_common hD hN b)]
    exact G.mem_inside_tightGroup hD hN b
  · rw [G.tightGroup_subset_iff hD hN b (G.tightGroup_common hD hN a),
      ← hin _ (G.tightGroup_common hD hN a)]
    exact G.mem_inside_tightGroup hD hN a

@[expose] def groupArcs {r : V G} {D N : Arcs G}
    (hD : G.packing r D) (hN : G.packing r N) (S : Shore G) : Arcs G :=
  univ.filter (fun a => G.tightGroup hD hN a = S)

theorem disjoint_groupArcs {r : V G} {D N : Arcs G}
    (hD : G.packing r D) (hN : G.packing r N) {S T : Shore G} (hne : S ≠ T) :
    Disjoint (G.groupArcs hD hN S) (G.groupArcs hD hN T) := by
  rw [disjoint_left]
  intro a ha hb
  exact hne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)

@[expose] def tightSubsets (D N : Arcs G) (S : Shore G) : Finset (Shore G) :=
  S.powerset.filter (G.commonTight D N)

theorem insideArcs_group_partition {r : V G} {D N : Arcs G}
    (hD : G.packing r D) (hN : G.packing r N) {S : Shore G}
    (hS : G.commonTight D N S) :
    (G.tightSubsets D N S).biUnion (G.groupArcs hD hN) = G.insideArcs S := by
  ext a
  simp only [mem_biUnion,tightSubsets,groupArcs,mem_filter,mem_powerset,mem_univ,true_and]
  constructor
  · rintro ⟨T,⟨hTS,_⟩,rfl⟩
    exact G.insideArcs_mono hTS (G.mem_inside_tightGroup hD hN a)
  · intro ha
    exact ⟨G.tightGroup hD hN a,⟨(G.tightGroup_subset_iff hD hN a hS).mpr ha,
      G.tightGroup_common hD hN a⟩,rfl⟩

theorem group_sums_of_inside_sums {r : V G} {D N : Arcs G}
    (hD : G.packing r D) (hN : G.packing r N) (f : Arc G → ℝ)
    (hf : ∀ S, G.commonTight D N S → ∑ a ∈ G.insideArcs S, f a = 0)
    (S : Shore G) : ∑ a ∈ G.groupArcs hD hN S, f a = 0 := by
  induction S using (measure (Finset.card : Shore G → ℕ)).wf.induction with
  | h S ih =>
    by_cases hS : G.commonTight D N S
    · have hsum := hf S hS
      rw [← G.insideArcs_group_partition hD hN hS,sum_biUnion] at hsum
      · have hm : S ∈ G.tightSubsets D N S :=
          mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hS⟩
        rw [← sum_erase_add _ _ hm] at hsum
        have hzero : (∑ T ∈ (G.tightSubsets D N S).erase S, ∑ a ∈ G.groupArcs hD hN T, f a) = 0 := by
          apply sum_eq_zero
          intro T hT
          have ht := mem_erase.mp hT
          exact ih T (card_lt_card (ssubset_of_subset_of_ne (mem_powerset.mp (mem_filter.mp ht.2).1) ht.1))
        simpa [hzero] using hsum
      · intro A _ B _ hab
        exact G.disjoint_groupArcs hD hN hab
    · apply sum_eq_zero
      intro a ha
      exact False.elim (hS ((mem_filter.mp ha).2 ▸ G.tightGroup_common hD hN a))

theorem inside_sums_of_group_sums {r : V G} {D N : Arcs G}
    (hD : G.packing r D) (hN : G.packing r N) (f : Arc G → ℝ)
    (hf : ∀ S, ∑ a ∈ G.groupArcs hD hN S, f a = 0)
    {S : Shore G} (hS : G.commonTight D N S) :
    ∑ a ∈ G.insideArcs S, f a = 0 := by
  rw [← G.insideArcs_group_partition hD hN hS,sum_biUnion]
  · exact sum_eq_zero fun T _ => hf T
  · intro A _ B _ hab
    exact G.disjoint_groupArcs hD hN hab

end Graph
end WeightedECSS
