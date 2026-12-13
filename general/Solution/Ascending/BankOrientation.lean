module

public import Solution.Ascending.ChainCut
import Solution.Graph.ComponentEdges
import Mathlib.Tactic

/-! If neither child splits, the bank containing the sole purchased
crossing has one whole child on each side. Its union is a proper shore. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem component_side {A : Edges G} {v S : Shore G} (hv : v ∈ G.components A)
    (hcut : G.cut A S = ∅) : v ⊆ S ∨ Disjoint v S := by
  by_cases h : (v ∩ S).Nonempty
  · obtain ⟨u,hu⟩ := h
    have hu := mem_inter.mp hu
    left
    intro w hw
    have hj := G.joined_componentEdges_of_mem hv hu.1 hw
    exact ((G.joined_iff _ _ _).mp
      (G.joined_mono (fun _ he => (G.mem_componentEdges.mp he).1) hj) S hcut).mp hu.2
  · right
    exact disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)

theorem bank_ends {v w : Shore G} (hvw : Disjoint v w) {e : E G}
    (he : e ∈ G.betweenParts v w) :
    ((G.ends e).1 ∈ v ∧ (G.ends e).2 ∈ w) ∨ ((G.ends e).2 ∈ v ∧ (G.ends e).1 ∈ w) := by
  have hv := ((G.mem_cut_iff _ _ _).mp (mem_inter.mp he).1).2
  have hw := ((G.mem_cut_iff _ _ _).mp (mem_inter.mp he).2).2
  have hd := disjoint_left.mp hvw
  by_cases h : (G.ends e).1 ∈ v
  · exact Or.inl ⟨h,by by_contra hn; exact hw (iff_of_false (hd h) hn)⟩
  · have h' : (G.ends e).2 ∈ v := by by_contra hn; exact hv (iff_of_false h hn)
    exact Or.inr ⟨h',by by_contra hn; exact hw (iff_of_false hn (hd h'))⟩

namespace Climb

variable {G : Graph} (a : Climb G)

theorem large_kids_card {i : ℕ} {C : Shore G} (hC : a.large i C) : 3 ≤ (a.kids i C).card := by
  have hL : 3 ≤ largeL := by norm_num [largeL]
  exact hL.trans hC.2.le

theorem kids_disjoint {i : ℕ} {C v w : Shore G} (hv : v ∈ a.kids i C) (hw : w ∈ a.kids i C)
    (hne : v ≠ w) : Disjoint v w :=
  G.components_disjoint _ v (mem_filter.mp hv).1 w (mem_filter.mp hw).1 hne

theorem kids_union_proper {i : ℕ} {C v w : Shore G} (hC : a.large i C)
    (hv : v ∈ a.kids i C) (hw : w ∈ a.kids i C) : G.proper (v ∪ w) := by
  have hvn := G.components_nonempty _ (mem_filter.mp hv).1
  refine ⟨hvn.mono subset_union_left,?_⟩
  have he : ∃ U ∈ a.kids i C, U ∉ ({v,w} : Finset (Shore G)) := by
    by_contra! h
    have hcard := card_le_card h
    have hpair := card_insert_le v ({w} : Finset (Shore G))
    have hcount := a.large_kids_card hC
    rw [card_singleton] at hpair
    omega
  obtain ⟨U,hU,hU'⟩ := he
  obtain ⟨u,hu⟩ := G.components_nonempty _ (mem_filter.mp hU).1
  have hUv : U ≠ v := fun h => hU' (h.symm ▸ mem_insert_self _ _)
  have hUw : U ≠ w := fun h => hU' (h.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  intro hall
  rcases mem_union.mp (hall.symm ▸ mem_univ u) with hm | hm
  · exact disjoint_left.mp (a.kids_disjoint hU hv hUv) hu hm
  · exact disjoint_left.mp (a.kids_disjoint hU hw hUw) hu hm

theorem orient_bank {i : ℕ} {A : Edges G} (hp : a.prefixOK i A) {C S v w : Shore G}
    (hv : v ∈ a.kids i C) (hw : w ∈ a.kids i C) (hne : v ≠ w)
    (hold : G.cut A S = ∅) {f : E G} (hf : f ∈ G.cut univ S) (hb : f ∈ G.betweenParts v w) :
    (v ⊆ S ∧ Disjoint w S) ∨ (w ⊆ S ∧ Disjoint v S) := by
  have hV : v ∈ G.components A := hp.2.2.symm ▸ (mem_filter.mp hv).1
  have hW : w ∈ G.components A := hp.2.2.symm ▸ (mem_filter.mp hw).1
  have hvs := G.component_side hV hold
  have hws := G.component_side hW hold
  have hs := ((G.mem_cut_iff _ _ _).mp hf).2
  have hn := G.bank_ends (a.kids_disjoint hv hw hne) hb
  rcases hvs with hvS | hvS <;> rcases hws with hwS | hwS
  · rcases hn with ⟨hL,hR⟩ | ⟨hR,hL⟩
    · exact (hs (iff_of_true (hvS hL) (hwS hR))).elim
    · exact (hs (iff_of_true (hwS hL) (hvS hR))).elim
  · exact Or.inl ⟨hvS,hwS⟩
  · exact Or.inr ⟨hwS,hvS⟩
  · rcases hn with ⟨hL,hR⟩ | ⟨hR,hL⟩
    · exact (hs (iff_of_false (disjoint_left.mp hvS hL) (disjoint_left.mp hwS hR))).elim
    · exact (hs (iff_of_false (disjoint_left.mp hwS hL) (disjoint_left.mp hvS hR))).elim

end Climb
end WeightedECSS.Graph
