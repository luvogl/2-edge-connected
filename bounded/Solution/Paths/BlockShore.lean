module

public import Solution.Paths.InducedQuotient
import Solution.Graph.Connectivity
import Solution.Graph.ComponentEdges

/-! Identify a quotient block using its original-vertex shore. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

@[expose] def shoreJoined (A : Edges G) (S : Shore G) (u v : V G) : Prop :=
  u ∈ S ∧ v ∈ S ∧ G.joined (G.induceEdges A S) u v

lemma union_erase_component {P : Edges G} {B : Groups G} (hB : B ⊆ G.components P) (d : V G) :
    (B.erase (G.component P d)).biUnion id = B.biUnion id \ G.component P d := by
  ext w
  have hB' := (erase_subset (G.component P d) B).trans hB
  rw [mem_sdiff,mem_biUnion_components_iff G hB' w,mem_biUnion_components_iff G hB w,mem_erase,
    mem_component_iff]
  have he : G.component P w = G.component P d ↔ G.joined P d w :=
    (component_eq_iff G P w d).trans ⟨joined_symm G,joined_symm G⟩
  exact ⟨fun h => ⟨h.2,fun hh => h.1 (he.mpr hh)⟩,fun h => ⟨fun hh => h.2 (he.mp hh),h.1⟩⟩

lemma union_components (P : Edges G) : (G.components P).biUnion id = (univ : Shore G) := by
  ext w
  rw [mem_biUnion_components_iff G Subset.rfl w]
  simp [components]

@[expose] def blockShore (P X : Edges G) (e : E G) : Shore G :=
  univ.filter fun w => ∀ d : V G, let C := G.component P d
    let S := univ \ C
    w ∈ C ∨ G.shoreJoined (P ∪ X) S w (G.ends e).1 ∨ G.shoreJoined (P ∪ X) S w (G.ends e).2

lemma blockShore_eq {P X : Edges G} {B : Groups G} (hB : G.block P X B) {e : E G}
    (he : e ∈ G.exterior P) (ha : G.component P (G.ends e).1 ∈ B) (hb : G.component P (G.ends e).2 ∈ B) :
    G.blockShore P X e = B.biUnion id := by
  classical
  let u := (G.ends e).1
  let v := (G.ends e).2
  have huv : G.component P u ≠ G.component P v :=
    fun h => (mem_filter.mp he).2 ((component_eq_iff G P u v).mp h)
  ext w
  rw [mem_biUnion_components_iff G hB.1 w]
  have hC : G.component P w ∈ G.components P := mem_image_of_mem _ (mem_univ _)
  rw [block_membership_iff G hB ha hb huv hC]
  simp only [blockShore,mem_filter,mem_univ,true_and]
  have hReach (d : V G) (z : V G) :
      G.quotientReach X ((G.components P).erase (G.component P d)) (G.component P w) (G.component P z) ↔
        G.shoreJoined (P ∪ X) (univ \ G.component P d) w z := by
    rw [quotientReach_iff_joined G (erase_subset _ _) w z,union_erase_component G Subset.rfl,union_components]
    rfl
  constructor
  · intro h D hD hne
    obtain ⟨d,_,rfl⟩ := mem_image.mp hD
    rcases h d with hm | hu | hv
    · have hEq := (component_eq_iff G P _ _).mpr ((mem_component_iff G _ _ _).mp hm)
      exact (hne hEq.symm).elim
    · exact Or.inl ((hReach d u).mpr hu)
    · exact Or.inr ((hReach d v).mpr hv)
  · intro h d
    by_cases hm : w ∈ G.component P d
    · exact Or.inl hm
    · have hne : G.component P w ≠ G.component P d := fun hEq =>
        hm ((mem_component_iff G _ _ _).mpr (joined_symm G ((component_eq_iff G _ _ _).mp hEq)))
      have hc : G.component P d ∈ G.components P := mem_image_of_mem _ (mem_univ _)
      exact Or.inr ((h _ hc hne).imp (hReach d u).mp (hReach d v).mp)

lemma block_seed {P X : Edges G} {B : Groups G} (hB : G.block P X B) :
    ∃ e ∈ X, G.component P (G.ends e).1 ∈ B ∧ G.component P (G.ends e).2 ∈ B := by
  classical
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < B.card from (by decide : 0 < 2).trans_le hB.2.1.1)
  have hne : ({u} : Groups G) ≠ B := by
    intro he
    have hb := hB.2.1.1
    rw [← he,card_singleton] at hb
    omega
  obtain ⟨a,ha,b,hb,_,e,he,d,h₁,h₂⟩ :=
    hB.2.1.2.1 {u} (singleton_subset_iff.mpr hu) (singleton_nonempty _) hne
  have haB := (singleton_subset_iff.mpr hu : {u} ⊆ B) ha
  have hbB := (mem_sdiff.mp hb).1
  have hq₁ := component_eq_of_mem G (hB.1 haB) h₁
  have hq₂ := component_eq_of_mem G (hB.1 hbB) h₂
  cases d
  · exact ⟨e,he,hq₁.symm ▸ haB,hq₂.symm ▸ hbB⟩
  · exact ⟨e,he,hq₂.symm ▸ hbB,hq₁.symm ▸ haB⟩

lemma exists_seed_block {P X : Edges G} {e : E G} (he : e ∈ X) (hx : X ⊆ G.exterior P) :
    ∃ B, G.block P X B ∧ G.component P (G.ends e).1 ∈ B ∧ G.component P (G.ends e).2 ∈ B := by
  classical
  let u := (G.ends e).1
  let v := (G.ends e).2
  have hu : G.component P u ∈ G.components P := mem_image_of_mem _ (mem_univ _)
  have hv : G.component P v ∈ G.components P := mem_image_of_mem _ (mem_univ _)
  have hne : G.component P u ≠ G.component P v := fun h => (mem_filter.mp (hx he)).2 ((component_eq_iff G P u v).mp h)
  exact block_of_adjacent G hu hv ⟨hne,e,he,false,(mem_component_iff G _ _ _).mpr (joined_refl G _ _),
    (mem_component_iff G _ _ _).mpr (joined_refl G _ _)⟩

end BoundedWeights.Graph
