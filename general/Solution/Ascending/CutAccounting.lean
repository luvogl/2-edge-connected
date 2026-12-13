module

public import Solution.Graph.Connectivity
import Mathlib.Tactic.Linarith

/-! The two shifted shores account for the incidence of the old component. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace WeightedECSS
open Graph

theorem Graph.shifted_cut_sum (G : Graph) (S v : Shore G) (y : Point G) :
    G.mass y (G.cut univ (S \ v)) + G.mass y (G.cut univ (S ∪ v)) =
      2 * G.mass y (G.away (G.cut univ S) v) + G.mass y (G.cut univ v) := by
  classical
  have hsum : G.mass y (G.cut univ (S \ v)) + G.mass y (G.cut univ (S ∪ v)) =
      (G.mass y (G.away (G.cut univ S) v) +
        G.mass y (G.away (G.cut univ S) v)) + G.mass y (G.cut univ v) := by
    simp only [mass, cut, away, filter_filter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    simp only [mem_sdiff, mem_union]
    by_cases h₁ : (G.ends e).1 ∈ S <;> by_cases h₂ : (G.ends e).2 ∈ S <;>
      by_cases h₃ : (G.ends e).1 ∈ v <;> by_cases h₄ : (G.ends e).2 ∈ v <;>
      simp [h₁, h₂, h₃, h₄]
  linarith only [hsum]

/-- Summing the two shifted cuts counts an edge outside the old component
twice and an edge leaving the old component once. -/
theorem shift_certificate (G : Graph) (S v : Shore G) (hv : G.proper v)
    (hl : G.proper (S \ v)) (hr : G.proper (S ∪ v)) (y : Point G)
    (hy : ∀ U, G.proper U → 2 ≤ G.mass y (G.cut univ U)) :
    1 ≤ G.mass y (G.away (G.cut univ S) v) + 2 * G.halfSlack y v := by
  rw [halfSlack, ite_eq_right hv.2]
  linarith only [G.shifted_cut_sum S v y,hy _ hl,hy _ hr,hy _ hv]

end WeightedECSS
