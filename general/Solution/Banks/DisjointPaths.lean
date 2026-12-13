module

public import Solution.Banks.WalkMasks
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! A union of paths on disjoint supports is a path forest. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem maskVertices_edge {A : Edges G} {e : E G} (he : e ∈ A) :
    (G.ends e).1 ∈ G.maskVertices A ∧ (G.ends e).2 ∈ G.maskVertices A :=
  ⟨mem_biUnion.mpr ⟨e,he,mem_insert_self _ _⟩,
    mem_biUnion.mpr ⟨e,he,mem_insert_of_mem (mem_singleton_self _)⟩⟩

theorem maskVertices_mono {A B : Edges G} (h : A ⊆ B) : G.maskVertices A ⊆ G.maskVertices B := by
  intro v hv
  obtain ⟨e,he,hv⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨e,h he,hv⟩

theorem joined_of_flat_internal {A B : Edges G} {D : Shore G} (hCut : G.cut A D = ∅)
    (hB : G.internal A D ⊆ B) {u v : V G} (hu : u ∈ D) (hv : v ∈ D)
    (h : G.joined A u v) : G.joined B u v := by
  apply (G.joined_iff _ _ _).mpr
  intro S hS
  have hh : G.cut A (S ∩ D) = ∅ := by
    apply (G.cut_eq_empty_iff _ _).mpr
    intro e he
    have hEnds := (G.cut_eq_empty_iff _ _).mp hCut e he
    by_cases hL : (G.ends e).1 ∈ D
    · have hR := hEnds.mp hL
      have heB := hB (mem_filter.mpr ⟨he,hL,hR⟩)
      simpa only [mem_inter,hL,hR,and_true] using (G.cut_eq_empty_iff _ _).mp hS e heB
    · have hR : (G.ends e).2 ∉ D := fun hh => hL (hEnds.mpr hh)
      simp [hL,hR]
  simpa only [mem_inter,hu,hv,and_true] using (G.joined_iff _ _ _).mp h (S ∩ D) hh

theorem paths_of_disjoint_masks (W : Finset (Edges G))
    (hDis : (W : Set (Edges G)).PairwiseDisjoint G.maskVertices)
    (hW : ∀ B ∈ W, G.paths B) : G.paths (W.biUnion id) := by
  let U := W.biUnion id
  have hBlock (D : Edges G) (hD : D ∈ W) :
      G.cut U (G.maskVertices D) = ∅ ∧ G.internal U (G.maskVertices D) ⊆ D := by
    have hMem (e : E G) (he : e ∈ U) :
        e ∈ D ∨ ((G.ends e).1 ∉ G.maskVertices D ∧ (G.ends e).2 ∉ G.maskVertices D) := by
      obtain ⟨B,hB,heB⟩ := mem_biUnion.mp he
      by_cases hEq : B = D
      · exact Or.inl (hEq ▸ (show e ∈ B from heB))
      · have hb := G.maskVertices_edge (show e ∈ B from heB)
        exact Or.inr ⟨fun h => disjoint_left.mp (hDis hB hD hEq) hb.1 h,
          fun h => disjoint_left.mp (hDis hB hD hEq) hb.2 h⟩
    constructor
    · apply (G.cut_eq_empty_iff _ _).mpr
      intro e he
      rcases hMem e he with h | h
      · exact iff_of_true (G.maskVertices_edge h).1 (G.maskVertices_edge h).2
      · exact iff_of_false h.1 h.2
    · intro e he
      obtain ⟨he,hL,_⟩ := mem_filter.mp he
      exact (hMem e he).resolve_right (fun h => h.1 hL)
  refine ⟨?_,?_⟩
  · intro e he
    obtain ⟨B,hB,hE⟩ := mem_biUnion.mp he
    have hEnds := G.maskVertices_edge (show e ∈ B from hE)
    refine ⟨he,fun h => ((hW B hB).1 e hE).2 ?_⟩
    have hFlat := (hBlock B hB).1
    have hSub := (hBlock B hB).2
    have hC : G.cut (U.erase e) (G.maskVertices B) = ∅ := by
      apply (G.cut_eq_empty_iff _ _).mpr
      exact fun f hf => (G.cut_eq_empty_iff _ _).mp hFlat f (mem_of_mem_erase hf)
    have hSub' : G.internal (U.erase e) (G.maskVertices B) ⊆ B.erase e := by
      intro f hf
      obtain ⟨hf,hL,hR⟩ := mem_filter.mp hf
      exact mem_erase.mpr ⟨(mem_erase.mp hf).1,hSub (mem_filter.mpr ⟨mem_of_mem_erase hf,hL,hR⟩)⟩
    exact G.joined_of_flat_internal hC hSub' hEnds.1 hEnds.2 h
  · intro v
    by_cases hv : ∃ B ∈ W, v ∈ G.maskVertices B
    · obtain ⟨B,hB,hV⟩ := hv
      have hFlat := (hBlock B hB).1
      have hSub := (hBlock B hB).2
      have hCut : G.cut U {v} ⊆ G.cut B {v} := by
        intro e he
        obtain ⟨he,hCross⟩ := (G.mem_cut_iff _ _ _).mp he
        have hSame := (G.cut_eq_empty_iff _ _).mp hFlat e he
        have hIn : (G.ends e).1 ∈ G.maskVertices B ∧ (G.ends e).2 ∈ G.maskVertices B := by
          simp only [mem_singleton] at hCross
          by_cases hL : (G.ends e).1 = v
          · exact ⟨hL ▸ hV,hSame.mp (hL ▸ hV)⟩
          · have hR : (G.ends e).2 = v := by
              by_contra hn
              exact hCross (iff_of_false hL hn)
            exact ⟨hSame.mpr (hR ▸ hV),hR ▸ hV⟩
        exact (G.mem_cut_iff _ _ _).mpr ⟨hSub (mem_filter.mpr ⟨he,hIn⟩),hCross⟩
      exact (card_le_card hCut).trans ((hW B hB).2 v)
    · have hz : G.cut U {v} = ∅ := by
        apply (G.cut_eq_empty_iff _ _).mpr
        intro e he
        obtain ⟨B,hB,heB⟩ := mem_biUnion.mp he
        have hEnds := G.maskVertices_edge (show e ∈ B from heB)
        simp only [mem_singleton]
        exact iff_of_false (fun h => hv ⟨B,hB,h ▸ hEnds.1⟩) (fun h => hv ⟨B,hB,h ▸ hEnds.2⟩)
      simp [degree,U,hz]

end WeightedECSS.Graph
