module

public import Solution.Normalization.Representatives
import Solution.Graph.Connectivity
import Solution.Graph.ForestPaths
import Solution.Graph.RobustConnectivity
import Solution.Paths.PruneConditions
import Mathlib.Tactic

/-! Contract robust classes while keeping all physical edge labels available. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[reducible, expose] def markedFree (Z : Edges G) : Graph where
  n := G.n
  m := G.m
  ends := G.ends
  c e := if e ∈ Z then 0 else 1
  nonneg e := by split <;> norm_num

theorem markedFree_free (Z : Edges G) : (G.markedFree Z).free = Z := by
  ext e
  by_cases h : e ∈ Z <;> simp [free,markedFree,h]

@[expose] def collapsedVertex (Z : Edges G) (v : V G) : Fin (G.markedFree Z).representatives.card :=
  (G.markedFree Z).quotientVertex v

@[reducible, expose] def collapsedGraph (Z : Edges G) : Graph where
  n := (G.markedFree Z).representatives.card
  m := G.m
  ends e := (G.collapsedVertex Z (G.ends e).1,G.collapsedVertex Z (G.ends e).2)
  c := (G.markedFree Z).c
  nonneg := (G.markedFree Z).nonneg

theorem collapsedVertex_eq_iff (Z : Edges G) (u v : V G) :
    G.collapsedVertex Z u = G.collapsedVertex Z v ↔ G.robust Z u v := by
  rw [collapsedVertex,collapsedVertex,(G.markedFree Z).quotientVertex_eq_iff]
  rw [G.markedFree_free Z]
  rfl

theorem collapsedVertex_surjective (Z : Edges G) : Function.Surjective (G.collapsedVertex Z) :=
  (G.markedFree Z).quotientVertex_surjective

@[expose] def quotientPreimage (Z : Edges G) (S : Shore (G.collapsedGraph Z)) : Shore G :=
  univ.filter fun v => G.collapsedVertex Z v ∈ S

theorem mem_quotientPreimage (Z : Edges G) (S : Shore (G.collapsedGraph Z)) (v : V G) :
    v ∈ G.quotientPreimage Z S ↔ G.collapsedVertex Z v ∈ S := by simp [quotientPreimage]

theorem quotient_cut (Z A : Edges G) (S : Shore (G.collapsedGraph Z)) :
    (G.collapsedGraph Z).cut A S = G.cut A (G.quotientPreimage Z S) := by
  ext e
  simp only [Graph.mem_cut_iff,G.mem_quotientPreimage,collapsedGraph]

theorem quotient_preimage_of_flat (Z : Edges G) (S : Shore G) (hS : G.cut Z S = ∅) :
    G.quotientPreimage Z (S.image (G.collapsedVertex Z)) = S := by
  ext u
  rw [G.mem_quotientPreimage,mem_image]
  constructor
  · rintro ⟨v,hv,heq⟩
    have hj := ((G.robust_iff_erase Z v u).mp ((G.collapsedVertex_eq_iff Z v u).mp heq)).1
    exact ((G.joined_iff _ _ _).mp hj S hS).mp hv
  · exact fun h => ⟨u,h,rfl⟩

theorem quotient_flat {Z : Edges G} (hZ : ∀ f ∈ Z, G.protectedLabel Z f) (S : Shore (G.collapsedGraph Z)) :
    G.cut Z (G.quotientPreimage Z S) = ∅ := by
  apply (G.cut_eq_empty_iff _ _).mpr
  intro e he
  have h := (G.collapsedVertex_eq_iff Z (G.ends e).1 (G.ends e).2).mpr (hZ e he)
  simp only [G.mem_quotientPreimage,h]

theorem quotient_joined {Z : Edges G} (hZ : ∀ f ∈ Z, G.protectedLabel Z f) (A : Edges G) (u v : V G) :
    (G.collapsedGraph Z).joined A (G.collapsedVertex Z u) (G.collapsedVertex Z v) ↔ G.joined (Z ∪ A) u v := by
  constructor
  · intro h S hsep
    by_cases hz : G.cut Z S = ∅
    · have heq := G.quotient_preimage_of_flat Z S hz
      have hs : (G.collapsedGraph Z).separates (S.image (G.collapsedVertex Z)) (G.collapsedVertex Z u) (G.collapsedVertex Z v) := by
        simpa only [Graph.separates,← G.mem_quotientPreimage,heq] using hsep
      have hc := h _ hs
      rw [G.quotient_cut,heq] at hc
      rwa [G.cut_union,hz,empty_union]
    · exact (nonempty_iff_ne_empty.mpr hz).mono (G.cut_mono subset_union_left S)
  · intro h S hsep
    have hs : G.separates (G.quotientPreimage Z S) u v := by
      simpa only [Graph.separates,G.mem_quotientPreimage] using hsep
    have hz := G.quotient_flat hZ S
    have hc := h _ hs
    rw [G.cut_union,hz,empty_union] at hc
    rwa [G.quotient_cut]

theorem quotient_robust {Z : Edges G} (hZ : ∀ f ∈ Z, G.protectedLabel Z f) (A : Edges G) (u v : V G) :
    (G.collapsedGraph Z).robust A (G.collapsedVertex Z u) (G.collapsedVertex Z v) ↔ G.robust (Z ∪ A) u v := by
  constructor
  · intro h S hsep
    by_cases hz : G.cut Z S = ∅
    · have heq := G.quotient_preimage_of_flat Z S hz
      have hs : (G.collapsedGraph Z).separates (S.image (G.collapsedVertex Z)) (G.collapsedVertex Z u) (G.collapsedVertex Z v) := by
        simpa only [Graph.separates,← G.mem_quotientPreimage,heq] using hsep
      have hc := h _ hs
      rw [G.quotient_cut,heq] at hc
      rwa [G.cut_union,hz,empty_union]
    · obtain ⟨f,hf⟩ := nonempty_iff_ne_empty.mpr hz
      have hfZ := ((G.mem_cut_iff _ _ _).mp hf).1
      have hfU := G.cut_mono (subset_univ Z) S hf
      exact (G.cut_card_of_protected (hZ f hfZ) hfU).trans (card_le_card (G.cut_mono subset_union_left S))
  · intro h S hsep
    have hs : G.separates (G.quotientPreimage Z S) u v := by
      simpa only [Graph.separates,G.mem_quotientPreimage] using hsep
    have hz := G.quotient_flat hZ S
    have hc := h _ hs
    rw [G.cut_union,hz,empty_union] at hc
    rwa [G.quotient_cut]

end WeightedECSS.Graph
