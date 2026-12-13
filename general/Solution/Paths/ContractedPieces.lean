module

public import Solution.Paths.PieceSets
public import Solution.Graph.RobustContraction
import Solution.Graph.Connectivity
import Solution.Graph.ComponentEdges
import Solution.Graph.CutSums
import Solution.Graph.ForestPaths
import Solution.Graph.RobustConnectivity
import Mathlib.Tactic

/-! After contracting closed cycles the remaining working graph is a path forest with one isolated vertex per cycle. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def contractedClosedPieces (P J : Edges G) : Finset (Shore (G.collapsedGraph (G.closedPathEdges P J))) :=
  (G.closedPieces P J).image (fun C => C.image (G.collapsedVertex (G.closedPathEdges P J)))

private theorem collapsed_piece_component {P J : Edges G}
    (hZ : ∀ e ∈ G.closedPathEdges P J, G.protectedLabel (G.closedPathEdges P J) e) (u : V G) :
    let Z := G.closedPathEdges P J
    let A := G.openPathEdges P J
    (G.collapsedGraph Z).component A (G.collapsedVertex Z u) = (G.component (P ∪ J) u).image (G.collapsedVertex Z) := by
  let Z := G.closedPathEdges P J
  let A := G.openPathEdges P J
  let p := G.collapsedVertex Z
  let Q := G.collapsedGraph Z
  have hz : Z ∪ A = P ∪ J := G.closed_open_cover _ _
  ext q
  change q ∈ Q.component A (p u) ↔ q ∈ (G.component (P ∪ J) u).image p
  constructor
  · intro h
    obtain ⟨v,rfl⟩ := G.collapsedVertex_surjective Z q
    have hj := (G.quotient_joined hZ A u v).mp ((Q.mem_component_iff _ _ _).mp h)
    rw [hz] at hj
    exact mem_image.mpr ⟨v,(G.mem_component_iff _ _ _).mpr hj,rfl⟩
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    apply (Q.mem_component_iff _ _ _).mpr
    exact (G.quotient_joined hZ A u v).mpr (hz.symm ▸ (G.mem_component_iff _ _ _).mp hv)

theorem collapsed_piece_components {P J : Edges G}
    (hZ : ∀ e ∈ G.closedPathEdges P J, G.protectedLabel (G.closedPathEdges P J) e) :
    let Z := G.closedPathEdges P J
    let A := G.openPathEdges P J
    (G.collapsedGraph Z).components A = (G.components (P ∪ J)).image (fun C => C.image (G.collapsedVertex Z)) := by
  let Z := G.closedPathEdges P J
  let A := G.openPathEdges P J
  let Q := G.collapsedGraph Z
  let p := G.collapsedVertex Z
  ext D
  rw [Q.mem_components_iff,mem_image]
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨v,rfl⟩ := G.collapsedVertex_surjective Z w
    exact ⟨G.component (P ∪ J) v,(G.mem_components_iff _ _).mpr ⟨v,rfl⟩, (G.collapsed_piece_component hZ v).symm⟩
  · rintro ⟨C,hC,rfl⟩
    obtain ⟨v,rfl⟩ := (G.mem_components_iff _ _).mp hC
    exact ⟨p v,G.collapsed_piece_component hZ v⟩

theorem collapsed_piece_injective (P J : Edges G) :
    Set.InjOn (fun C : Shore G => C.image (G.collapsedVertex (G.closedPathEdges P J))) (↑(G.components (P ∪ J)) : Set (Shore G)) := by
  let Z := G.closedPathEdges P J
  let A := G.openPathEdges P J
  have hz : Z ∪ A = P ∪ J := G.closed_open_cover _ _
  intro C hC D hD heq
  change C.image (G.collapsedVertex Z) = D.image (G.collapsedVertex Z) at heq
  obtain ⟨u,hu⟩ := G.components_nonempty _ hC
  obtain ⟨v,hv,hcomp⟩ := mem_image.mp (heq ▸ mem_image_of_mem (G.collapsedVertex Z) hu)
  have hjZ := ((G.robust_iff_erase Z v u).mp ((G.collapsedVertex_eq_iff Z v u).mp hcomp)).1
  have hj := G.joined_mono (hz ▸ (subset_union_left : Z ⊆ Z ∪ A)) hjZ
  rw [← G.component_eq_of_mem hC hu,← G.component_eq_of_mem hD hv]
  exact (G.component_eq_iff _ _ _).mpr (G.joined_symm hj)

theorem collapsed_pieces_budget {P J : Edges G} (hdeg : ∀ v, G.degree (P ∪ J) v ≤ 2)
    (hloop : ∀ f ∈ P ∪ J, (G.ends f).1 ≠ (G.ends f).2) :
    let Q := G.collapsedGraph (G.closedPathEdges P J)
    let A := G.openPathEdges P J
    let I := G.contractedClosedPieces P J
    I ⊆ Q.components A ∧ (∀ D ∈ I, D.card = 1) ∧
      I.card = (G.closedPieces P J).card ∧ (Q.components A \ I).card = (G.openPieces P J).card := by
  let Z := G.closedPathEdges P J
  let A := G.openPathEdges P J
  let Q := G.collapsedGraph Z
  let p := G.collapsedVertex Z
  let I := G.contractedClosedPieces P J
  have hZ := G.closedPathEdges_protected hdeg hloop
  have hAll := G.collapsed_piece_components hZ
  have hinj := G.collapsed_piece_injective P J
  have hsub : I ⊆ Q.components A := by
    change I ⊆ (G.collapsedGraph Z).components A
    rw [hAll]
    exact image_subset_image sdiff_subset
  have hI : I.card = (G.closedPieces P J).card := card_image_of_injOn (hinj.mono sdiff_subset)
  refine ⟨hsub,?_,hI,?_⟩
  · intro D hD
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hD
    obtain ⟨u,hu⟩ := G.components_nonempty _ (mem_sdiff.mp hC).1
    have heq : C.image p = {p u} := by
      apply Subset.antisymm
      · intro w hw
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
        exact mem_singleton.mpr ((G.collapsedVertex_eq_iff _ _ _).mpr (G.working_closed_piece_protected hdeg hloop hC hv hu))
      · exact singleton_subset_iff.mpr (mem_image_of_mem _ hu)
    change (C.image p).card = 1
    rw [heq,card_singleton]
  · change (Q.components A \ I).card = (G.openPieces P J).card
    rw [card_sdiff_of_subset hsub, hAll,card_image_of_injOn hinj,hI]
    have hsplit : (G.closedPieces P J).card + (G.openPieces P J).card = (G.components (P ∪ J)).card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    omega

private theorem collapsed_vertex_open_singleton {P J : Edges G} {C : Shore G} (hC : C ∈ G.openPieces P J)
    {u : V G} (hu : u ∈ C) (v : V G) (h : G.collapsedVertex (G.closedPathEdges P J) u = G.collapsedVertex (G.closedPathEdges P J) v) : v = u := by
  let Z := G.closedPathEdges P J
  have hJ := ((G.robust_iff_erase Z u v).mp ((G.collapsedVertex_eq_iff Z u v).mp h)).1
  have hz := G.open_piece_closed_flat hC (singleton_subset_iff.mpr hu)
  exact mem_singleton.mp (((G.joined_iff _ _ _).mp hJ {u} hz).mp (mem_singleton_self u))

theorem collapsed_open_paths {P J : Edges G} (hdeg : ∀ v, G.degree (P ∪ J) v ≤ 2)
    (hloop : ∀ f ∈ P ∪ J, (G.ends f).1 ≠ (G.ends f).2) :
    (G.collapsedGraph (G.closedPathEdges P J)).paths (G.openPathEdges P J) := by
  let T := P ∪ J
  let Z := G.closedPathEdges P J
  let A := G.openPathEdges P J
  let Q := G.collapsedGraph Z
  let p := G.collapsedVertex Z
  have hz : Z ∪ A = T := G.closed_open_cover _ _
  have hZ := G.closedPathEdges_protected hdeg hloop
  have hA := G.openPathEdges_paths hdeg
  refine ⟨?_,?_⟩
  · intro f hf
    refine ⟨hf,fun h => ?_⟩
    obtain ⟨C,hC,hfC⟩ := mem_biUnion.mp hf
    obtain ⟨_,hu,hv⟩ := mem_filter.mp hfC
    have hj : G.joined (Z ∪ A.erase f) (G.ends f).1 (G.ends f).2 := (G.quotient_joined hZ _ _ _).mp h
    have hZA : Z ∪ A.erase f ⊆ T := hz ▸ union_subset_union Subset.rfl (erase_subset _ _)
    have hsub : G.internal (Z ∪ A.erase f) C ⊆ A.erase f := by
      intro e he
      rcases mem_union.mp (mem_filter.mp he).1 with heZ | heP
      · exact ((G.open_piece_disjoint_from_closed_edges hC e heZ).1 (mem_filter.mp he).2.1).elim
      · exact heP
    exact (hA.1 f hf).2 (G.joined_of_internal_component_subset hZA (mem_filter.mp hC).1 hu hv hsub hj)
  · intro w
    change (Q.cut A {w}).card ≤ 2
    rw [G.quotient_cut]
    have hzero_or_open : G.cut A (G.quotientPreimage Z {w}) = ∅ ∨ ∃ u : V G, G.quotientPreimage Z {w} = {u} := by
      rcases (G.cut A (G.quotientPreimage Z {w})).eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · right
        obtain ⟨f,hf⟩ := h
        obtain ⟨hA,hcross⟩ := (G.mem_cut_iff _ _ _).mp hf
        obtain ⟨C,hC,hf⟩ := mem_biUnion.mp hA
        obtain ⟨_,hl,hr⟩ := mem_filter.mp hf
        have hs : ∃ u ∈ C, p u = w := by
          simp only [G.mem_quotientPreimage,mem_singleton] at hcross
          by_cases h : p (G.ends f).1 = w
          · exact ⟨_,hl,h⟩
          · exact ⟨_,hr,by tauto⟩
        obtain ⟨u,hu,hu'⟩ := hs
        refine ⟨u,?_⟩
        ext v
        rw [G.mem_quotientPreimage,mem_singleton]
        exact ⟨fun h => mem_singleton.mpr (G.collapsed_vertex_open_singleton hC hu v (hu'.trans h.symm)),
          fun h => (mem_singleton.mp h).symm ▸ hu'⟩
    rcases hzero_or_open with h | ⟨u,h⟩
    · simp [h]
    · rw [h]
      exact hA.2 u

theorem collapsed_between_pieces {P J X : Edges G}
    (hZ : ∀ e ∈ G.closedPathEdges P J, G.protectedLabel (G.closedPathEdges P J) e) :
    (G.collapsedGraph (G.closedPathEdges P J)).betweenChildren (G.openPathEdges P J) (G.betweenPieces P J X) := by
  intro e he hj
  have h := (G.quotient_joined hZ (G.openPathEdges P J) (G.ends e).1 (G.ends e).2).mp hj
  rw [G.closed_open_cover P J] at h
  exact (mem_filter.mp he).2 h

end WeightedECSS.Graph
