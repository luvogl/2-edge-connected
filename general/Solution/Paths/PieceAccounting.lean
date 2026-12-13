module

public import Solution.Paths.PieceSets
import Solution.Graph.Connectivity
import Solution.Graph.ComponentEdges
import Solution.Graph.CutSums
import Solution.Graph.ForestPaths
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Count the unsplit old children used by each open chain or closed cycle. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def usedOpenPieces (P J : Edges G) : Finset (Shore G) :=
  (G.openPieces P J).filter (fun C => (G.internal J C).Nonempty)

theorem closed_piece_has_connector {F X R J : Edges G} {U : Finset (Shore G)} (h : G.provisional F X R J U)
    {C : Shore G} (hC : C ∈ G.closedPieces (F \ R) J) : (G.internal J C).Nonempty := by
  by_contra hnone
  have hz : G.internal J C = ∅ := not_nonempty_iff_eq_empty.mp hnone
  have hF : G.forest (G.internal ((F \ R) ∪ J) C) := by
    rw [G.internal_union,hz,union_empty]
    exact G.forest_mono h.1 (fun _ hf => (mem_sdiff.mp (mem_filter.mp hf).1).1)
  exact (mem_sdiff.mp hC).2 (mem_filter.mpr ⟨(mem_sdiff.mp hC).1,hF⟩)

theorem closed_piece_connector_count {F X R J : Edges G} {U : Finset (Shore G)} (h : G.provisional F X R J U)
    {C : Shore G} (hC : C ∈ G.closedPieces (F \ R) J) :
    2 ≤ (G.internal J C).card ∧ (G.internal J C).card = (G.pieceChildren F C).card := by
  have hC' := mem_sdiff.mp hC
  rcases G.used_piece_sizes h hC'.1 (G.closed_piece_has_connector h hC) with h | h
  · exact (hC'.2 (mem_filter.mpr ⟨hC'.1,h.1.1⟩)).elim
  · exact ⟨h.1,h.2.1⟩

theorem no_connector_piece_open {F X R J : Edges G} {U : Finset (Shore G)} (h : G.provisional F X R J U)
    {C : Shore G} (hC : C ∈ G.components ((F \ R) ∪ J)) (hn : G.internal J C = ∅) :
    C ∈ G.openPieces (F \ R) J := by
  apply mem_filter.mpr ⟨hC,?_⟩
  rw [G.internal_union,hn,union_empty]
  exact G.forest_mono h.1 (fun _ hf => (mem_sdiff.mp (mem_filter.mp hf).1).1)

private theorem used_children_disjoint {F T : Edges G} {A : Finset (Shore G)} (hA : A ⊆ G.components T) :
    (A : Set (Shore G)).PairwiseDisjoint (G.pieceChildren F) := by
  intro C hC D hD hn
  apply disjoint_left.mpr
  intro B hBC hBD
  obtain ⟨hBF,hsubC⟩ := mem_filter.mp hBC
  have hsubD := (mem_filter.mp hBD).2
  obtain ⟨v,hv⟩ := G.components_nonempty F hBF
  exact disjoint_left.mp (G.components_disjoint T C (hA hC) D (hA hD) hn) (hsubC hv) (hsubD hv)

theorem piece_accounting {F X R J : Edges G} {U : Finset (Shore G)} (h : G.provisional F X R J U) :
    let p := (G.openPieces (F \ R) J).card
    let k := (G.components F).card
    let o := ∑ C ∈ G.usedOpenPieces (F \ R) J, (G.pieceChildren F C).card
    let q := ∑ C ∈ (G.closedPieces (F \ R) J).filter (fun C => (G.internal J C).card ≠ 2), (G.internal J C).card
    let v₂ := G.twoCycleCount (F \ R) J
    k ≤ o+q+v₂+p ∧ o+q+v₂ ≤ k := by
  let P := F \ R
  let T := P ∪ J
  let W := G.openPieces P J
  let A := G.usedOpenPieces P J
  let B := G.closedPieces P J
  let C := G.components F
  let used := (A ∪ B).biUnion (G.pieceChildren F)
  let unused := C \ used
  let o := ∑ D ∈ A, (G.pieceChildren F D).card
  let B₂ := B.filter (fun D => (G.internal J D).card = 2)
  let B₃ := B.filter (fun D => (G.internal J D).card ≠ 2)
  let q := ∑ D ∈ B₃, (G.internal J D).card
  let v₂ := 2*B₂.card
  have hAB : A ∪ B ⊆ G.components T := union_subset ((filter_subset _ _).trans (filter_subset _ _)) sdiff_subset
  have hdis : Disjoint A B := disjoint_left.mpr fun _ hA hB => (mem_sdiff.mp hB).2 (mem_filter.mp hA).1
  have hb : ∑ D ∈ B, (G.pieceChildren F D).card = q+v₂ := by
    have hb' : (∑ D ∈ B, (G.pieceChildren F D).card) = ∑ D ∈ B, (G.internal J D).card :=
      sum_congr rfl fun D hD => (G.closed_piece_connector_count h hD).2.symm
    have hsplit : B₃ ∪ B₂ = B := by ext D; simp [B₂,B₃]; tauto
    have hd : Disjoint B₃ B₂ := disjoint_left.mpr fun _ h₃ h₂ => (mem_filter.mp h₃).2 (mem_filter.mp h₂).2
    have hsum : (∑ D ∈ B₂, (G.internal J D).card) = v₂ := by
      rw [sum_const_nat (fun D hD => (mem_filter.mp hD).2),Nat.mul_comm]
    rw [hb',← hsplit,sum_union hd,hsum]
  have hus : used.card = o+q+v₂ := by
    change ((A ∪ B).biUnion (G.pieceChildren F)).card = o+q+v₂
    rw [card_biUnion (G.used_children_disjoint hAB),sum_union hdis,hb]
    change o+(q+v₂) = o+q+v₂
    omega
  have hsub : used ⊆ C := by
    intro D hD
    obtain ⟨E,_,hD⟩ := mem_biUnion.mp hD
    exact (mem_filter.mp hD).1
  have hU : unused.card ≤ W.card := by
    have hx (D : Shore G) (hD : D ∈ unused) : ∃ E ∈ W, E.Nonempty ∧ E ⊆ D := by
      obtain ⟨hD,hno⟩ := mem_sdiff.mp hD
      obtain ⟨u,hu⟩ := G.components_nonempty _ hD
      let E := G.component T u
      have hE : E ∈ G.components T := (G.mem_components_iff _ _).mpr ⟨u,rfl⟩
      have huE : u ∈ E := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
      have hn : G.internal J E = ∅ := by
        by_contra hc
        have huJ := nonempty_iff_ne_empty.mpr hc
        have hchild := G.used_piece_child h hE (G.used_piece_region h hE huJ) huE
        rw [G.component_eq_of_mem hD hu] at hchild
        have he : E ∈ A ∪ B := by
          by_cases h : E ∈ W
          · exact mem_union_left _ (mem_filter.mpr ⟨h,huJ⟩)
          · exact mem_union_right _ (mem_sdiff.mpr ⟨hE,h⟩)
        exact hno (mem_biUnion.mpr ⟨E,he,hchild⟩)
      refine ⟨E,G.no_connector_piece_open h hE hn,⟨u,huE⟩,?_⟩
      intro v hv
      have hj := G.working_piece_joined hE huE hv
      have hsub : G.internal T E ⊆ F := by
        change G.internal (P ∪ J) E ⊆ F
        rw [G.internal_union,hn,union_empty]
        exact fun f hf => (mem_sdiff.mp (mem_filter.mp hf).1).1
      rw [← G.component_eq_of_mem hD hu]
      exact (G.mem_component_iff _ _ _).mpr (G.joined_mono hsub hj)
    choose E hE using fun D : unused => hx D.val D.property
    let f (D : unused) : W := ⟨E D,(hE D).1⟩
    have hinj : Function.Injective f := by
      intro D D' heq
      apply Subtype.ext
      by_contra hn
      have hd := G.components_disjoint F D.val (mem_sdiff.mp D.property).1 D'.val (mem_sdiff.mp D'.property).1 hn
      obtain ⟨u,hu⟩ := (hE D).2.1
      have he : E D = E D' := congrArg Subtype.val heq
      exact disjoint_left.mp hd ((hE D).2.2 hu) ((hE D').2.2 (he ▸ hu))
    have hc := Fintype.card_le_of_injective f hinj
    simpa only [Fintype.card_coe] using hc
  have heq : unused.card + used.card = C.card := card_sdiff_add_card_eq_card hsub
  change C.card ≤ o+q+v₂+W.card ∧ o+q+v₂ ≤ C.card
  omega

end WeightedECSS.Graph
