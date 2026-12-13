module

public import Solution.Banks.ComponentQuotient
import Solution.Graph.Connectivity
import Solution.Graph.SpanningForest
import Mathlib.Tactic

/-! Lift connectivity and acyclicity from the bank quotient to the original forest. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem joined_componentRoot (F : Edges G) (v : V G) : G.joined F v (G.componentRoot F v) :=
  (G.mem_component_iff _ _ _).mp (G.componentRoot_mem F v)

theorem componentGraph_joined (F J : Edges G) (u v : V G) :
    (G.componentGraph F).joined J (G.componentRoot F u) (G.componentRoot F v) ↔ G.joined (F ∪ J) u v := by
  let Q := G.componentGraph F
  rw [Q.joined_iff,G.joined_iff]
  constructor
  · intro h S hS
    have hF : G.cut F S = ∅ := by
      exact le_antisymm (by simpa only [hS] using G.cut_mono (subset_union_left : F ⊆ F ∪ J) S) (empty_subset _)
    have hJ : G.cut J S = ∅ := by
      exact le_antisymm (by simpa only [hS] using G.cut_mono (subset_union_right : J ⊆ F ∪ J) S) (empty_subset _)
    have hFlat (x : V G) : x ∈ S ↔ G.componentRoot F x ∈ S :=
      (G.joined_iff _ _ _).mp (G.joined_componentRoot F x) S hF
    have hQ : Q.cut J S = G.cut J S := by
      ext e
      simp only [Graph.mem_cut_iff,Q,componentGraph,← hFlat]
    exact (hFlat u).trans ((h S (hQ.trans hJ)).trans (hFlat v).symm)
  · intro h S hS
    let T := univ.filter fun x => G.componentRoot F x ∈ S
    have hT (x : V G) : x ∈ T ↔ G.componentRoot F x ∈ S := by simp [T]
    have hJ : G.cut J T = ∅ := (G.componentGraph_cut F J S).symm.trans hS
    have hF : G.cut F T = ∅ := by
      apply (G.cut_eq_empty_iff _ _).mpr
      intro e he
      simp only [hT,(G.componentRoot_eq_iff _ _ _).mpr (G.joined_of_mem he)]
    exact (hT u).symm.trans ((h T (by rw [G.cut_union,hF,hJ,empty_union])).trans (hT v))

theorem componentGraph_cut_singleton (F J : Edges G) (u : V G) :
    (G.componentGraph F).cut J {G.componentRoot F u} = G.cut J (G.component F u) := by
  rw [G.componentGraph_cut]
  congr 1
  ext v
  simp only [mem_filter,mem_univ,true_and,mem_singleton,G.componentRoot_eq_iff,G.mem_component_iff]
  exact ⟨G.joined_symm,G.joined_symm⟩

theorem componentGraph_degree (F J : Edges G) (u : V G) :
    (G.componentGraph F).degree J (G.componentRoot F u) = (G.cut J (G.component F u)).card :=
  congrArg Finset.card (G.componentGraph_cut_singleton F J u)

theorem forest_of_componentGraph (F J : Edges G) (hF : G.forest F)
    (hJ : (G.componentGraph F).forest J) : G.forest (F ∪ J) := by
  let Q := G.componentGraph F
  induction J using Finset.induction_on with
  | empty => simpa only [union_empty] using hF
  | @insert e J he ih =>
    have hS : Q.forest J := Q.forest_mono hJ (subset_insert _ _)
    have hB := (hJ e (mem_insert_self _ _)).2
    rw [erase_insert he] at hB
    have hNew : ¬ G.joined (F ∪ J) (G.ends e).1 (G.ends e).2 := by
      intro hj
      exact hB ((G.componentGraph_joined F J _ _).mpr hj)
    rw [union_insert]
    exact G.forest_insert (ih hS) hNew

theorem joined_by_replacing_labels {F H X : Edges G}
    (hX : ∀ e ∈ X, G.joined (F ∪ H) (G.ends e).1 (G.ends e).2) {u v : V G}
    (h : G.joined (F ∪ X) u v) : G.joined (F ∪ H) u v := by
  apply (G.joined_iff _ _ _).mpr
  intro S hS
  have hh : G.cut (F ∪ X) S = ∅ := by
    apply (G.cut_eq_empty_iff _ _).mpr
    intro e he
    rcases mem_union.mp he with hF | he
    · exact (G.cut_eq_empty_iff _ _).mp hS e (mem_union_left _ hF)
    · exact (G.joined_iff _ _ _).mp (hX e he) S hS
  exact (G.joined_iff _ _ _).mp h S hh

end WeightedECSS.Graph
