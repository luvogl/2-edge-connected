module

public import Solution.Graph.Connectivity
public import Solution.Banks.CycleOrder
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

/-! Relate the physical mask operations to simple-graph cycles on the bank quotient. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Sym2
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def unorderedEnds (e : E G) : Sym2 (V G) :=
  s((G.ends e).1,(G.ends e).2)

@[expose] def simpleMask (A : Edges G) : SimpleGraph (V G) where
  Adj u v := u ≠ v ∧ ∃ e ∈ A, G.unorderedEnds e = s(u,v)
  symm := ⟨by
    rintro u v ⟨hne,e,he,hEnds⟩
    exact ⟨hne.symm,e,he,hEnds.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem simpleMask_ends_iff (e : E G) (u v : V G) :
    G.unorderedEnds e = s(u,v) ↔
      ((G.ends e).1 = u ∧ (G.ends e).2 = v) ∨ ((G.ends e).1 = v ∧ (G.ends e).2 = u) := by
  exact (Sym2.mk_eq_mk_iff (p := G.ends e) (q := (u,v))).trans
    (or_congr Prod.ext_iff Prod.ext_iff)

theorem simpleMask_label_adj {A : Edges G} {e : E G} (he : e ∈ A) (hn : (G.ends e).1 ≠ (G.ends e).2) :
    (G.simpleMask A).Adj (G.ends e).1 (G.ends e).2 :=
  ⟨hn,e,he,rfl⟩

theorem simpleMask_joined (A : Edges G) (u v : V G) :
    (G.simpleMask A).Reachable u v ↔ G.joined A u v := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact G.joined_refl _ _
    | cons h _ ih =>
      obtain ⟨_,e,he,hEnds⟩ := h
      rcases (G.simpleMask_ends_iff _ _ _).mp hEnds with ⟨h0,h1⟩ | ⟨h0,h1⟩
      · exact G.joined_trans (h1 ▸ h0 ▸ G.joined_of_mem he) ih
      · exact G.joined_trans (h0 ▸ h1 ▸ G.joined_symm (G.joined_of_mem he)) ih
  · intro h
    by_contra hv
    let B := univ.filter fun w => (G.simpleMask A).Reachable u w
    have huB : u ∈ B := mem_filter.mpr ⟨mem_univ _,SimpleGraph.Reachable.rfl⟩
    have hvB : v ∉ B := fun hvB => hv (mem_filter.mp hvB).2
    obtain ⟨e,he⟩ := h B ⟨huB,hvB⟩
    obtain ⟨heA,hCross⟩ := (G.mem_cut_iff _ _ _).mp he
    have hn : (G.ends e).1 ≠ (G.ends e).2 := fun hEq => hCross (hEq ▸ Iff.rfl)
    have hR := (G.simpleMask_label_adj heA hn).reachable
    exact hCross
      ⟨fun ha => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.trans hR⟩,
       fun hb => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2.trans hR.symm⟩⟩

theorem simpleMask_erase (A : Edges G) (hA : Set.InjOn G.unorderedEnds (A : Set (E G)))
    {e : E G} (he : e ∈ A) :
    G.simpleMask (A.erase e) = (G.simpleMask A).deleteEdges {G.unorderedEnds e} := by
  ext u v
  rw [SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn,f,hf,hEnds⟩
    obtain ⟨hne,hf⟩ := mem_erase.mp hf
    exact ⟨⟨hn,f,hf,hEnds⟩,fun h => hne (hA hf he (hEnds.trans h))⟩
  · rintro ⟨⟨hn,f,hf,hEnds⟩,hne⟩
    exact ⟨hn,f,mem_erase.mpr ⟨fun h => hne (h ▸ hEnds.symm),hf⟩,hEnds⟩

theorem simpleMask_acyclic (A : Edges G) (hA : Set.InjOn G.unorderedEnds (A : Set (E G)))
    (hLoop : ∀ e ∈ A, (G.ends e).1 ≠ (G.ends e).2) :
    (G.simpleMask A).IsAcyclic ↔ G.forest A := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  constructor
  · intro h e he
    have hh : ¬ ((G.simpleMask A).deleteEdges {G.unorderedEnds e}).Reachable (G.ends e).1 (G.ends e).2 :=
      SimpleGraph.isBridge_iff.mp (h (G.simpleMask_label_adj he (hLoop e he)))
    rw [← G.simpleMask_erase A hA he,G.simpleMask_joined] at hh
    exact ⟨he,hh⟩
  · rintro h u v ⟨_,e,he,hEnds⟩
    have hn := (h e he).2
    rw [← G.simpleMask_joined,G.simpleMask_erase A hA he,hEnds] at hn
    rw [SimpleGraph.isBridge_iff]
    rcases (G.simpleMask_ends_iff _ _ _).mp hEnds with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · intro hr
      apply hn
      rwa [h0,h1]
    · intro hr
      apply hn
      rw [h0,h1]
      exact hr.symm

end WeightedECSS.Graph
