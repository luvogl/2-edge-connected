module

public import Model
import Solution.Graph.Connectivity
import Solution.Graph.ComponentEdges
import Solution.Graph.CutSums
import Solution.Graph.DegreeTwoComponents
import Solution.Graph.ForestPaths
import Solution.Graph.SpanningForest
import Mathlib.Tactic

/-! Provisional matching pieces that use a connector contain whole eligible old children. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def pieceChildren (F : Edges G) (C : Shore G) : Finset (Shore G) :=
  (G.components F).filter (· ⊆ C)

theorem eligible_region_closed {F X R J : Edges G} {U : Finset (Shore G)} (h : G.provisional F X R J U) :
    G.cut ((F \ R) ∪ J) (U.biUnion id) = ∅ := by
  have hU := h.2.2.2.2.1
  have hJ := h.2.2.2.2.2.2.1
  rw [G.cut_eq_empty_iff]
  intro e he
  rcases mem_union.mp he with he | he
  · have hf := (mem_sdiff.mp he).1
    have heq := (G.component_eq_iff _ _ _).mpr (G.joined_of_mem hf)
    exact (G.mem_biUnion_components_iff hU _).trans (heq ▸ (G.mem_biUnion_components_iff hU _).symm)
  · obtain ⟨hl,hr⟩ := (mem_filter.mp (hJ he)).2
    exact iff_of_true hl hr

theorem eligible_edges_unsplit {F X R J : Edges G} {U : Finset (Shore G)} (h : G.provisional F X R J U)
    {f : E G} (hf : f ∈ F) (hu : (G.ends f).1 ∈ U.biUnion id) : f ∉ R := by
  have hU := h.2.2.2.2.1
  have hR := h.2.2.2.2.2.1
  let D := G.component F (G.ends f).1
  have hd : D ∈ U := (G.mem_biUnion_components_iff hU _).mp hu
  have hl : (G.ends f).1 ∈ D := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
  have hr : (G.ends f).2 ∈ D := (G.mem_component_iff _ _ _).mpr (G.joined_of_mem hf)
  intro he
  have he' : f ∈ G.internal R D := mem_filter.mpr ⟨he,hl,hr⟩
  exact notMem_empty f (hR D hd ▸ he')

theorem used_piece_region {F X R J : Edges G} {U : Finset (Shore G)} (h : G.provisional F X R J U)
    {C : Shore G} (hC : C ∈ G.components ((F \ R) ∪ J)) (huse : (G.internal J C).Nonempty) : C ⊆ U.biUnion id := by
  obtain ⟨e,he⟩ := huse
  obtain ⟨heJ,heC,_⟩ := mem_filter.mp he
  have heU := ((mem_filter.mp (h.2.2.2.2.2.2.1 heJ)).2).1
  intro v hv
  have hj := G.joined_mono (fun _ hf => (G.mem_componentEdges.mp hf).1) (G.joined_componentEdges_of_mem hC heC hv)
  exact ((G.joined_iff _ _ _).mp hj _ (G.eligible_region_closed h)).mp heU

theorem used_piece_child {F X R J : Edges G} {U : Finset (Shore G)} (h : G.provisional F X R J U)
    {C : Shore G} (hC : C ∈ G.components ((F \ R) ∪ J)) (hreg : C ⊆ U.biUnion id)
    {v : V G} (hv : v ∈ C) : G.component F v ∈ G.pieceChildren F C := by
  have hU := h.2.2.2.2.1
  have hvU := (G.mem_biUnion_components_iff hU v).mp (hreg hv)
  let D := G.component F v
  have hd := hU hvU
  have hvD : v ∈ D := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
  have hsub : G.componentEdges F D ⊆ (F \ R) ∪ J := by
    intro f hf
    obtain ⟨hfF,hfD⟩ := G.mem_componentEdges.mp hf
    exact mem_union_left _ (mem_sdiff.mpr ⟨hfF,G.eligible_edges_unsplit h hfF (mem_biUnion.mpr ⟨D,hvU,hfD⟩)⟩)
  refine mem_filter.mpr ⟨hd,?_⟩
  intro w hw
  have hJ := G.joined_mono hsub (G.joined_componentEdges_of_mem hd hvD hw)
  have hEq := G.component_eq_of_mem hC hv
  exact hEq ▸ (G.mem_component_iff _ _ _).mpr hJ

theorem used_piece_partition {F X R J : Edges G} {U : Finset (Shore G)} (h : G.provisional F X R J U)
    {C : Shore G} (hC : C ∈ G.components ((F \ R) ∪ J)) (huse : (G.internal J C).Nonempty) :
    (G.pieceChildren F C).biUnion id = C ∧ G.pieceChildren F C ⊆ U ∧
      G.internal (F \ R) C = G.internal F C := by
  have hreg := G.used_piece_region h hC huse
  refine ⟨?_,?_,?_⟩
  · ext v
    refine ⟨fun hv => ?_,fun hv => mem_biUnion.mpr ⟨G.component F v,G.used_piece_child h hC hreg hv,?_⟩⟩
    · obtain ⟨D,hD,hv⟩ := mem_biUnion.mp hv
      exact (mem_filter.mp hD).2 hv
    · exact (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
  · intro D hD
    obtain ⟨hDF,hDC⟩ := mem_filter.mp hD
    obtain ⟨v,hv⟩ := G.components_nonempty F hDF
    have hcomp := G.component_eq_of_mem hDF hv
    have hU := h.2.2.2.2.1
    exact hcomp ▸ (G.mem_biUnion_components_iff hU _).mp (hreg (hDC hv))
  · apply Subset.antisymm (filter_subset_filter _ sdiff_subset)
    intro f hf
    obtain ⟨hfF,hfC,hfC'⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hfF,G.eligible_edges_unsplit h hfF (hreg hfC)⟩,hfC,hfC'⟩

theorem used_piece_old_count {F X R J : Edges G} {U : Finset (Shore G)} (h : G.provisional F X R J U)
    {C : Shore G} (hC : C ∈ G.components ((F \ R) ∪ J)) (huse : (G.internal J C).Nonempty) :
    (G.internal (F \ R) C).card + (G.pieceChildren F C).card = C.card := by
  let D := G.pieceChildren F C
  have hs := G.used_piece_partition h hC huse
  have hDC (C' : Shore G) (hC' : C' ∈ D) := mem_filter.mp hC'
  have hCdis : (D : Set (Shore G)).PairwiseDisjoint id :=
    fun _ hu _ hv hn => G.components_disjoint F _ (hDC _ hu).1 _ (hDC _ hv).1 hn
  have hN : C.card = ∑ D' ∈ D, D'.card := by
    rw [← hs.1,card_biUnion hCdis]
    rfl
  have hFdis : (D : Set (Shore G)).PairwiseDisjoint (G.componentEdges F) := by
    intro a ha b hb hn
    exact disjoint_left.mpr fun f hf hg => disjoint_left.mp (hCdis ha hb hn)
      (G.mem_componentEdges.mp hf).2 (G.mem_componentEdges.mp hg).2
  have hF : D.biUnion (G.componentEdges F) = G.internal F C := by
    ext f
    constructor
    · intro he
      obtain ⟨D',hD',hf⟩ := mem_biUnion.mp he
      have hh := hDC D' hD'
      obtain ⟨he,hL⟩ := G.mem_componentEdges.mp hf
      exact mem_filter.mpr ⟨he,hh.2 hL,hh.2 ((G.componentEnds hh.1 he).mp hL)⟩
    · intro hf
      obtain ⟨hf,hfC,_⟩ := mem_filter.mp hf
      let a := (G.ends f).1
      have ha := G.used_piece_child h hC (G.used_piece_region h hC huse) hfC
      exact mem_biUnion.mpr ⟨G.component F a,ha,G.mem_componentEdges.mpr ⟨hf,
        (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)⟩⟩
  have hsum : (∑ D' ∈ D, ((G.componentEdges F D').card+1)) = ∑ D' ∈ D, D'.card :=
    sum_congr rfl fun D' hD' => G.card_componentEdges_add_one h.1 (hDC D' hD').1
  rw [hs.2.2,← hF,card_biUnion hFdis,hN,← hsum,sum_add_distrib]
  simp [D]

end WeightedECSS.Graph
