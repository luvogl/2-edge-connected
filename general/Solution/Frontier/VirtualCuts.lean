module

public import Solution.Frontier.PartitionCuts
import Mathlib.Tactic

/-! Read the inside endpoints of the prescribed exit labels. Their
membership determines the contribution of the virtual edge to a cut. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

variable {G : Graph}

@[expose] def insideEnd (G : Graph) (C : Shore G) (e : E G) : V G :=
  if (G.ends e).1 ∈ C then (G.ends e).1 else (G.ends e).2

@[expose] def outsideEnd (G : Graph) (C : Shore G) (e : E G) : V G :=
  if (G.ends e).1 ∈ C then (G.ends e).2 else (G.ends e).1

lemma exit_ends {C : Shore G} {e : E G} (he : e ∈ G.cut univ C) :
    insideEnd G C e ∈ C ∧ outsideEnd G C e ∉ C := by
  have h := (G.mem_cut_iff _ _ _).mp he |>.2
  by_cases h₁ : (G.ends e).1 ∈ C
  · have h₂ : (G.ends e).2 ∉ C := fun ht => h (iff_of_true h₁ ht)
    unfold insideEnd outsideEnd
    rw [ite_eq_left h₁,ite_eq_left h₁]
    exact ⟨h₁,h₂⟩
  · have h₂ : (G.ends e).2 ∈ C := not_not.mp (fun hn => h (iff_of_false h₁ hn))
    unfold insideEnd outsideEnd
    rw [ite_eq_right h₁,ite_eq_right h₁]
    exact ⟨h₂,h₁⟩

lemma exit_cross_iff {C S : Shore G} (hS : S ⊆ C) {e : E G} (he : e ∈ G.cut univ C) :
    e ∈ G.cut univ S ↔ insideEnd G C e ∈ S := by
  have hO : outsideEnd G C e ∉ S := fun h => (exit_ends he).2 (hS h)
  rw [G.mem_cut_iff]
  by_cases h₁ : (G.ends e).1 ∈ C
  · simp only [insideEnd,outsideEnd,ite_eq_left h₁] at hO ⊢
    simp [hO]
  · simp only [insideEnd,outsideEnd,ite_eq_right h₁] at hO ⊢
    simp [hO]

lemma exit_cut_filter {C S : Shore G} {X : Edges G} (hX : X ⊆ G.cut univ C) (hS : S ⊆ C) :
    G.cut X S = X.filter fun e => insideEnd G C e ∈ S := by
  ext e
  simp only [mem_filter,G.mem_cut_iff]
  refine and_congr_right (fun he => ?_)
  have he' := exit_cross_iff hS (hX he)
  simpa only [G.mem_cut_iff,mem_univ,true_and] using he'

lemma virtualCross_empty (G : Graph) (S : Shore G) : G.virtualCross ∅ S = 0 := by
  simp [virtualCross,cut]

lemma virtualCross_pair {C S : Shore G} {e f : E G} (hne : e ≠ f) (he : e ∈ G.cut univ C)
    (hf : f ∈ G.cut univ C) (hS : S ⊆ C) :
    G.virtualCross {e,f} S = if ¬ (insideEnd G C e ∈ S ↔ insideEnd G C f ∈ S) then 1 else 0 := by
  unfold virtualCross
  have hX : ({e,f} : Edges G) ⊆ G.cut univ C := insert_subset_iff.mpr ⟨he,singleton_subset_iff.mpr hf⟩
  rw [exit_cut_filter hX hS]
  by_cases h₁ : insideEnd G C e ∈ S <;> by_cases h₂ : insideEnd G C f ∈ S <;>
    simp [filter_insert,filter_singleton,h₁,h₂,hne]


end WeightedECSS.Frontier
