module

public import Solution.Paths.WorkingPieces
import Solution.Graph.Connectivity
import Solution.Graph.ComponentEdges
import Solution.Graph.CutSums
import Solution.Graph.DegreeTwoComponents
import Solution.Graph.ForestPaths
import Solution.Graph.SpanningForest
import Mathlib.Tactic

/-! Decompose a provisional matching into path and cycle pieces, and identify adjacent old children. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem provisional_loopless {F X R J : Edges G} {U : Finset (Shore G)} (h : G.provisional F X R J U)
    {f : E G} (hf : f ∈ (F \ R) ∪ J) : (G.ends f).1 ≠ (G.ends f).2 := by
  rcases mem_union.mp hf with hF | hJ
  · exact G.forest_ends_ne h.1 (mem_sdiff.mp hF).1
  · have hx : f ∈ X := (mem_filter.mp (h.2.2.2.2.2.2.1 hJ)).1
    intro hEq
    exact h.2.1 f hx (hEq ▸ G.joined_refl F (G.ends f).1)

theorem internal_union (A B : Edges G) (C : Shore G) : G.internal (A ∪ B) C = G.internal A C ∪ G.internal B C :=
  filter_union _ _ _

theorem working_piece_joined {F R J : Edges G} {C : Shore G} (hC : C ∈ G.components ((F \ R) ∪ J))
    {u v : V G} (hu : u ∈ C) (hv : v ∈ C) : G.joined (G.internal ((F \ R) ∪ J) C) u v := by
  rw [G.internal_component_eq hC]
  exact G.joined_componentEdges_of_mem hC hu hv

theorem open_piece_forest_card {A : Edges G} {C : Shore G} (hC : C ∈ G.components A)
    (hF : G.forest (G.internal A C)) : (G.internal A C).card + 1 = C.card := by
  let W := G.internal A C
  have hW : W ⊆ A := filter_subset _ _
  obtain ⟨r,hr⟩ := (G.mem_components_iff _ _).mp hC
  have hrC : r ∈ C := hr ▸ (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
  have hWcomp : C ∈ G.components W := (G.mem_components_iff _ _).mpr ⟨r,by
    ext v
    rw [G.mem_component_iff]
    constructor
    · intro hv
      rw [← hr]
      exact (G.mem_component_iff _ _ _).mpr (G.joined_mono hW hv)
    · intro hv
      change G.joined (G.internal A C) r v
      rw [G.internal_component_eq hC]
      exact G.joined_componentEdges_of_mem hC hrC hv⟩
  have heq : G.componentEdges W C = W := by
    ext f
    exact G.mem_componentEdges.trans ⟨And.left,fun hf => ⟨hf,(mem_filter.mp hf).2.1⟩⟩
  have hn := G.card_componentEdges_add_one hF hWcomp
  rwa [heq] at hn

theorem used_piece_sizes {F X R J : Edges G} {U : Finset (Shore G)} (h : G.provisional F X R J U)
    {C : Shore G} (hC : C ∈ G.components ((F \ R) ∪ J)) (huse : (G.internal J C).Nonempty) :
    let n := (G.pieceChildren F C).card
    let b := (G.internal J C).card
    let W := G.internal ((F \ R) ∪ J) C
    (G.paths W ∧ b+1 = n) ∨ (2 ≤ b ∧ b = n ∧ ∀ u ∈ C, ∀ v ∈ C, G.robust W u v) := by
  let T := (F \ R) ∪ J
  let W := G.internal T C
  let n := (G.pieceChildren F C).card
  let b := (G.internal J C).card
  have hdeg v := h.2.2.2.2.2.2.2 v
  have hparts := G.degreeTwo_component hC hdeg (fun _ hf => G.provisional_loopless h hf)
  have hdis : Disjoint (G.internal (F \ R) C) (G.internal J C) := by
    apply disjoint_left.mpr
    intro f hF hJ
    have hfF := (mem_sdiff.mp (mem_filter.mp hF).1).1
    have hfJ := (mem_filter.mp hJ).1
    have hfX := (mem_filter.mp (h.2.2.2.2.2.2.1 hfJ)).1
    exact h.2.1 f hfX (G.joined_of_mem hfF)
  have hsplit : W.card = (G.internal (F \ R) C).card + b := by
    change (G.internal T C).card = _
    rw [G.internal_union,card_union_of_disjoint hdis]
  have hcount : (G.internal (F \ R) C).card + n = C.card := G.used_piece_old_count h hC huse
  rcases hparts with hP | hB
  · have hf := G.open_piece_forest_card hC hP.1
    change W.card + 1 = C.card at hf
    exact Or.inl ⟨hP,by omega⟩
  · have hsize : W.card = C.card := hB.1
    have hpos : 0 < b := card_pos.mpr huse
    have ht : 2 ≤ b := by
      by_contra! hsmall
      obtain ⟨f,hf⟩ := card_eq_one.mp (show b = 1 by omega)
      have hfJ := (mem_filter.mp (hf.symm ▸ mem_singleton_self f)).1
      have hfX := (mem_filter.mp (h.2.2.2.2.2.2.1 hfJ)).1
      have hF : G.forest (G.internal (F \ R) C) := G.forest_mono h.1
        (fun _ he => (mem_sdiff.mp (mem_filter.mp he).1).1)
      have hn : ¬ G.joined (G.internal (F \ R) C) (G.ends f).1 (G.ends f).2 :=
        fun hj => h.2.1 f hfX (G.joined_mono (fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1) hj)
      have hForest : G.forest W := by
        change G.forest (G.internal T C)
        rw [G.internal_union,hf,union_singleton]
        exact G.forest_insert hF hn
      have ht := G.open_piece_forest_card hC hForest
      change W.card+1 = C.card at ht
      omega
    exact Or.inr ⟨ht,by omega,hB.2⟩

theorem sameLocalBank_of_end_connections {F : Edges G} {a b : E G}
    (h : (G.joined F (G.ends a).1 (G.ends b).1 ∧ G.joined F (G.ends a).2 (G.ends b).2) ∨
      (G.joined F (G.ends a).1 (G.ends b).2 ∧ G.joined F (G.ends a).2 (G.ends b).1)) :
    G.sameLocalBank F a b := by
  intro C hC
  have sides {u v : V G} (h : G.joined F u v) : u ∈ C ↔ v ∈ C := by
    obtain ⟨r,rfl⟩ := (G.mem_components_iff _ _).mp hC
    exact ⟨fun hu => (G.mem_component_iff _ _ _).mpr (G.joined_trans ((G.mem_component_iff _ _ _).mp hu) h),
      fun hv => (G.mem_component_iff _ _ _).mpr (G.joined_trans ((G.mem_component_iff _ _ _).mp hv) (G.joined_symm h))⟩
  simp only [G.mem_cut_iff,mem_univ,true_and]
  rcases h with h | h
  · exact not_congr (iff_congr (sides h.1) (sides h.2))
  · exact not_congr ((iff_congr (sides h.1) (sides h.2)).trans Iff.comm)

theorem consecutive_of_short_route {F J T : Edges G} (hT : G.forest T) (hTJ : T ⊆ F ∪ J)
    {e : E G} (hj : G.joined T (G.ends e).1 (G.ends e).2)
    (hne : ¬ G.joined F (G.ends e).1 (G.ends e).2) (hshort : (G.route T e ∩ J).card < 2) : G.consecutive F J e := by
  let P := G.route T e
  have hjP := (G.path_connected hT hj).1
  have hpos : 0 < (P ∩ J).card := by
    by_contra! h
    have hz : P ∩ J = ∅ := card_eq_zero.mp (by omega)
    have hpF : P ⊆ F := by
      intro f hf
      exact (mem_union.mp (hTJ (G.path_subset _ _ _ hf))).resolve_right
        (fun h => notMem_empty f (hz ▸ mem_inter.mpr ⟨hf,h⟩))
    exact hne (G.joined_mono hpF hjP)
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (P ∩ J).card = 1 by change (P ∩ J).card < 2 at hshort; omega)
  have hjJ : j ∈ J := (mem_inter.mp (hj.symm ▸ mem_singleton_self j)).2
  have hpF : P ⊆ insert j F := by
    intro f hf
    rcases mem_union.mp (hTJ (G.path_subset _ _ _ hf)) with hF | hJ
    · exact mem_insert_of_mem hF
    · exact mem_insert.mpr (Or.inl (mem_singleton.mp (hj ▸ mem_inter.mpr ⟨hf,hJ⟩)))
  have hconn := (G.joined_insert_iff F j (G.ends e).1 (G.ends e).2).mp (G.joined_mono hpF hjP)
  exact ⟨j,hjJ,G.sameLocalBank_of_end_connections ((hconn.resolve_left hne).imp
    (fun h => ⟨h.1,G.joined_symm h.2⟩) (fun h => ⟨h.1,G.joined_symm h.2⟩))⟩

end WeightedECSS.Graph
