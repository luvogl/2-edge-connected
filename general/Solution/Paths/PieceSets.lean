module

public import Solution.Paths.PieceStructure
import Solution.Graph.Connectivity
import Solution.Graph.ComponentEdges
import Solution.Graph.CutSums
import Solution.Graph.DegreeTwoComponents
import Solution.Graph.ForestPaths
import Solution.Graph.RobustConnectivity
import Mathlib.Tactic

/-! Partition the working edges into open paths and robust closed cycles. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def closedPieces (P J : Edges G) : Finset (Shore G) := G.components (P ∪ J) \ G.openPieces P J

@[expose] def openPathEdges (P J : Edges G) : Edges G := (G.openPieces P J).biUnion (G.internal (P ∪ J))

@[expose] def closedPathEdges (P J : Edges G) : Edges G := (G.closedPieces P J).biUnion (G.internal (P ∪ J))

@[expose] def betweenPieces (P J X : Edges G) : Edges G :=
  X.filter fun f => ¬ G.joined (P ∪ J) (G.ends f).1 (G.ends f).2

theorem joined_of_restrict_component {A T : Edges G} (hA : A ⊆ T) {C : Shore G} (hC : C ∈ G.components T)
    {u v : V G} (hu : u ∈ C) (hv : v ∈ C) (hj : G.joined A u v) : G.joined (G.internal A C) u v := by
  apply (G.joined_iff _ _ _).mpr
  intro S hs
  have hcut : G.cut A (S ∩ C) = ∅ := by
    rw [G.cut_eq_empty_iff] at hs ⊢
    intro f hf
    have hb := G.componentEnds hC (hA hf)
    by_cases h : (G.ends f).1 ∈ C
    · have h' := hb.mp h
      have hm : f ∈ G.internal A C := mem_filter.mpr ⟨hf,h,h'⟩
      simpa only [mem_inter,h,h',and_true] using hs f hm
    · have h' : (G.ends f).2 ∉ C := fun hf => h (hb.mpr hf)
      simp [h,h']
  simpa only [mem_inter,hu,hv,and_true] using (G.joined_iff _ _ _).mp hj _ hcut

theorem joined_of_internal_component_subset {A T B : Edges G} (hA : A ⊆ T) {C : Shore G}
    (hC : C ∈ G.components T) {u v : V G} (hu : u ∈ C) (hv : v ∈ C)
    (hsub : G.internal A C ⊆ B) (hj : G.joined A u v) : G.joined B u v :=
  G.joined_mono hsub (G.joined_of_restrict_component hA hC hu hv hj)

theorem closed_open_cover (P J : Edges G) : G.closedPathEdges P J ∪ G.openPathEdges P J = P ∪ J := by
  ext e
  constructor
  · intro h
    rcases mem_union.mp h with h | h <;>
      obtain ⟨C,_,hf⟩ := mem_biUnion.mp h <;> exact (mem_filter.mp hf).1
  · intro he
    let C := G.component (P ∪ J) (G.ends e).1
    have hC : C ∈ G.components (P ∪ J) := (G.mem_components_iff _ _).mpr ⟨_,rfl⟩
    have heC : e ∈ G.internal (P ∪ J) C := mem_filter.mpr ⟨he,
      (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _),(G.mem_component_iff _ _ _).mpr (G.joined_of_mem he)⟩
    by_cases ho : C ∈ G.openPieces P J
    · exact mem_union_right _ (mem_biUnion.mpr ⟨C,ho,heC⟩)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨C,mem_sdiff.mpr ⟨hC,ho⟩,heC⟩)

theorem openPathEdges_paths {P J : Edges G} (hdeg : ∀ v, G.degree (P ∪ J) v ≤ 2) : G.paths (G.openPathEdges P J) := by
  let T := P ∪ J
  let A := G.openPathEdges P J
  have hAT : A ⊆ T := by
    change G.openPathEdges P J ⊆ P ∪ J
    rw [← G.closed_open_cover P J]
    exact subset_union_right
  refine ⟨?_,fun v => (G.degree_mono hAT v).trans (hdeg v)⟩
  intro f hf
  refine ⟨hf,?_⟩
  obtain ⟨C,hC,hfC⟩ := mem_biUnion.mp hf
  obtain ⟨hCT,hCF⟩ := mem_filter.mp hC
  obtain ⟨_,hl,hr⟩ := mem_filter.mp hfC
  intro hj
  have hsub : G.internal (A.erase f) C ⊆ (G.internal T C).erase f := by
    intro a ha
    obtain ⟨ha,hends⟩ := mem_filter.mp ha
    obtain ⟨hno,ha⟩ := mem_erase.mp ha
    exact mem_erase.mpr ⟨hno,mem_filter.mpr ⟨hAT ha,hends⟩⟩
  exact (hCF f hfC).2 (G.joined_of_internal_component_subset ((erase_subset _ _).trans hAT) hCT hl hr hsub hj)

theorem closedPathEdges_protected {P J : Edges G} (hdeg : ∀ v, G.degree (P ∪ J) v ≤ 2)
    (hloop : ∀ f ∈ P ∪ J, (G.ends f).1 ≠ (G.ends f).2) :
    ∀ f ∈ G.closedPathEdges P J, G.protectedLabel (G.closedPathEdges P J) f := by
  intro f hf
  obtain ⟨C,hC,hfC⟩ := mem_biUnion.mp hf
  obtain ⟨hCT,hnot⟩ := mem_sdiff.mp hC
  rcases G.degreeTwo_component hCT hdeg hloop with h | h
  · exact (hnot (mem_filter.mpr ⟨hCT,h.1⟩)).elim
  · obtain ⟨_,hl,hr⟩ := mem_filter.mp hfC
    exact G.robust_mono (subset_biUnion_of_mem (G.internal (P ∪ J)) hC) (h.2 _ hl _ hr)

theorem working_closed_piece_protected {P J : Edges G} (hdeg : ∀ v, G.degree (P ∪ J) v ≤ 2)
    (hloop : ∀ f ∈ P ∪ J, (G.ends f).1 ≠ (G.ends f).2) {C : Shore G} (hC : C ∈ G.closedPieces P J)
    {u v : V G} (hu : u ∈ C) (hv : v ∈ C) : G.robust (G.closedPathEdges P J) u v := by
  obtain ⟨hCT,hnot⟩ := mem_sdiff.mp hC
  rcases G.degreeTwo_component hCT hdeg hloop with h | h
  · exact (hnot (mem_filter.mpr ⟨hCT,h.1⟩)).elim
  · exact G.robust_mono (subset_biUnion_of_mem (G.internal (P ∪ J)) hC) (h.2 u hu v hv)

theorem open_piece_disjoint_from_closed_edges {P J : Edges G} {C : Shore G} (hC : C ∈ G.openPieces P J) :
    ∀ f ∈ G.closedPathEdges P J, (G.ends f).1 ∉ C ∧ (G.ends f).2 ∉ C := by
  intro f hf
  obtain ⟨D,hD,hfD⟩ := mem_biUnion.mp hf
  obtain ⟨hd,hno⟩ := mem_sdiff.mp hD
  obtain ⟨_,hl,hr⟩ := mem_filter.mp hfD
  have hdC : D ≠ C := fun h => hno (h.symm ▸ hC)
  have dis := G.components_disjoint (P ∪ J) D hd C (mem_filter.mp hC).1 hdC
  exact ⟨fun h => disjoint_left.mp dis hl h,fun h => disjoint_left.mp dis hr h⟩

theorem open_piece_closed_flat {P J : Edges G} {C : Shore G} (hC : C ∈ G.openPieces P J) {S : Shore G}
    (hS : S ⊆ C) : G.cut (G.closedPathEdges P J) S = ∅ := by
  rw [G.cut_eq_empty_iff]
  intro e he
  obtain ⟨hl,hr⟩ := G.open_piece_disjoint_from_closed_edges hC e he
  exact iff_of_false (fun h => hl (hS h)) (fun h => hr (hS h))

end WeightedECSS.Graph
