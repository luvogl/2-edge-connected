module

public import Solution.Banks.BridgeQuotient
public import Solution.Banks.DisjointPaths
import Solution.Banks.PathProtection
import Solution.Graph.Connectivity
import Solution.Graph.ComponentEdges
import Solution.Graph.RobustConnectivity
import Mathlib.Tactic

/-! A merger which absorbs every child it touches leaves only isolated original bridges. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def absorbsPurchasedChildren (F H : Edges G) : Prop :=
  ∀ e ∈ H,
    ∀ u ∈ G.component F (G.ends e).1 ∪ G.component F (G.ends e).2,
      ∀ v ∈ G.component F (G.ends e).1 ∪ G.component F (G.ends e).2,
        G.robust (F ∪ H) u v

private theorem component_self_mem (F : Edges G) (v : V G) : v ∈ G.component F v :=
  (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)

private theorem child_of_cut_end {F H : Edges G} {D : Shore G} (hD : D ∈ G.components F) {e : E G}
    (he : e ∈ G.cut H D) : D = G.component F (G.ends e).1 ∨ D = G.component F (G.ends e).2 := by
  have hh := ((G.mem_cut_iff _ _ _).mp he).2
  by_cases hl : (G.ends e).1 ∈ D
  · exact Or.inl (G.component_eq_of_mem hD hl).symm
  · have hr : (G.ends e).2 ∈ D := by
      by_contra hn
      exact hh (iff_of_false hl hn)
    exact Or.inr (G.component_eq_of_mem hD hr).symm

theorem absorbed_touched_child {F H : Edges G} (h : G.absorbsPurchasedChildren F H)
    {D : Shore G} (hD : D ∈ G.components F) (hTouch : (G.cut H D).Nonempty) :
    ∀ u ∈ D, ∀ v ∈ D, G.robust (F ∪ H) u v := by
  obtain ⟨e,he⟩ := hTouch
  have heH := (G.mem_cut_iff _ _ _).mp he |>.1
  intro u hu v hv
  rcases G.child_of_cut_end hD he with hc | hc
  · exact h e heH u (mem_union_left _ (hc ▸ hu)) v (mem_union_left _ (hc ▸ hv))
  · exact h e heH u (mem_union_right _ (hc ▸ hu)) v (mem_union_right _ (hc ▸ hv))

private theorem internal_purchased_empty {F H : Edges G} (hH : G.betweenChildren F H)
    {D : Shore G} (hD : D ∈ G.components F) : G.internal H D = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨he,hL,hR⟩ := mem_filter.mp he
  exact hH e he (G.joined_mono (fun _ hf => (G.mem_componentEdges.mp hf).1)
    (G.joined_componentEdges_of_mem hD hL hR))

private theorem flat_child_cut_union {F H : Edges G} {D : Shore G} (hD : D ∈ G.components F)
    (hH : G.cut H D = ∅) : G.cut (F ∪ H) D = ∅ := by
  rw [G.cut_union,hH,union_empty,G.cut_eq_empty_iff]
  exact fun _ he => G.componentEnds hD he

theorem new_join_is_robust {F H : Edges G} (h : G.absorbsPurchasedChildren F H)
    {u v : V G} (hOld : ¬ G.joined F u v) (hNew : G.joined (F ∪ H) u v) :
    G.robust (F ∪ H) u v := by
  let A := F ∪ H
  let D := G.component A u
  have hD : D ∈ G.components A := (G.mem_components_iff _ _).mpr ⟨u,rfl⟩
  have hv : v ∈ D := (G.mem_component_iff _ _ _).mpr hNew
  have hu : u ∈ D := G.component_self_mem A u
  apply G.robust_of_protected_route (G.joined_componentEdges_of_mem hD hu hv)
  intro e he
  obtain ⟨he,hL⟩ := G.mem_componentEdges.mp he
  have hR := (G.componentEnds hD he).mp hL
  rcases mem_union.mp he with he | he
  · let S := G.component F (G.ends e).1
    have hS : S ∈ G.components F := (G.mem_components_iff _ _).mpr ⟨_,rfl⟩
    have ht : (G.ends e).1 ∈ S := G.component_self_mem F _
    have hTouch : (G.cut H S).Nonempty := by
      by_contra hn
      have hFlat := G.flat_child_cut_union hS (not_nonempty_iff_eq_empty.mp hn)
      have hInside (z : V G) (hz : z ∈ D) : z ∈ S := by
        have hConn := G.joined_trans (G.joined_symm ((G.mem_component_iff _ _ _).mp hL))
          ((G.mem_component_iff _ _ _).mp hz)
        exact ((G.joined_iff _ _ _).mp hConn S hFlat).mp ht
      exact hOld (G.joined_mono (fun _ hf => (G.mem_componentEdges.mp hf).1)
        (G.joined_componentEdges_of_mem hS (hInside u hu) (hInside v hv)))
    exact G.absorbed_touched_child h hS hTouch _ ht _ ((G.componentEnds hS he).mp ht)
  · exact h e he _ (mem_union_left _ (G.component_self_mem F _)) _
      (mem_union_right _ (G.component_self_mem F _))

theorem untouched_child_robust_singleton {F H : Edges G} (hF : G.forest F)
    (hH : G.betweenChildren F H) (hAbsorb : G.absorbsPurchasedChildren F H)
    {e : E G} (he : e ∈ F) (hN : ¬ G.protectedLabel (F ∪ H) e)
    {u v : V G} (hU : u = (G.ends e).1 ∨ u = (G.ends e).2)
    (hV : G.robust (F ∪ H) u v) : u = v := by
  let D := G.component F (G.ends e).1
  let A := F ∪ H
  have hD : D ∈ G.components F := (G.mem_components_iff _ _).mpr ⟨_,rfl⟩
  have hl : (G.ends e).1 ∈ D := G.component_self_mem F _
  have hr : (G.ends e).2 ∈ D := (G.componentEnds hD he).mp hl
  have hu : u ∈ D := hU.elim (fun h => h.symm ▸ hl) (fun h => h.symm ▸ hr)
  have hNil : G.cut H D = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    intro hn
    exact hN (G.absorbed_touched_child hAbsorb hD hn _ hl _ hr)
  have hFlat : G.cut A D = ∅ := G.flat_child_cut_union hD hNil
  have hv : v ∈ D := ((G.joined_iff _ _ _).mp ((G.robust_iff_erase A u v).mp hV).1 D hFlat).mp hu
  have hCut : G.cut (G.protectedPart A) D = ∅ := by
    apply (G.cut_eq_empty_iff _ _).mpr
    exact fun f hf => (G.cut_eq_empty_iff _ _).mp hFlat f (mem_filter.mp hf).1
  have hNo : G.internal (G.protectedPart A) D ⊆ (∅ : Edges G) := by
    intro f hf
    obtain ⟨hf,hL,hR⟩ := mem_filter.mp hf
    obtain ⟨hf,hP⟩ := mem_filter.mp hf
    rcases mem_union.mp hf with hf | hf
    · have hJ := ((G.robust_iff_erase A _ _).mp hP).2 f (mem_union_left _ hf)
      have hFlat' : G.cut (A.erase f) D = ∅ := by
        apply (G.cut_eq_empty_iff _ _).mpr
        exact fun g hg => (G.cut_eq_empty_iff _ _).mp hFlat g (mem_of_mem_erase hg)
      have hS : G.internal (A.erase f) D ⊆ F.erase f := by
        intro g hg
        obtain ⟨hg,hgL,hgR⟩ := mem_filter.mp hg
        obtain ⟨hNe,hg⟩ := mem_erase.mp hg
        rcases mem_union.mp hg with hg | hg
        · exact mem_erase.mpr ⟨hNe,hg⟩
        · have hh : g ∈ G.internal H D := mem_filter.mpr ⟨hg,hgL,hgR⟩
          rw [G.internal_purchased_empty hH hD] at hh
          exact (notMem_empty _ hh).elim
      exact (((hF f hf).2) (G.joined_of_flat_internal hFlat' hS hL hR hJ)).elim
    · have hh : f ∈ G.internal H D := mem_filter.mpr ⟨hf,hL,hR⟩
      rwa [G.internal_purchased_empty hH hD] at hh
  have hJ : G.joined ∅ u v := G.joined_of_flat_internal hCut hNo hu hv ((G.protectedPart_joined A u v).mpr hV)
  exact (mem_singleton.mp (((G.joined_iff _ _ _).mp hJ {u} (by simp [cut])).mp (mem_singleton_self _))).symm

end WeightedECSS.Graph
