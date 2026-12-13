module

public import Model
import Solution.Graph.Connectivity

/-! Degree accounting for the cut relaxation. -/

public section
noncomputable section
open scoped BigOperators
open Finset
set_option autoImplicit false

namespace WeightedECSS

open Graph

variable (G : Graph)

theorem sum_singleton_cut (A : Edges G) (w : E G → ℝ)
    (h : ∀ e ∈ A, (G.ends e).1 ≠ (G.ends e).2) :
    (∑ v : V G, ∑ e ∈ G.cut A {v}, w e) = 2 * ∑ e ∈ A, w e := by
  classical
  have hsum (v : V G) : (∑ e ∈ G.cut A {v}, w e) =
      ∑ e ∈ A, if ¬ ((G.ends e).1 = v ↔ (G.ends e).2 = v) then w e else 0 := by
    simp only [cut, sum_filter, mem_singleton]
  simp only [hsum, sum_comm (s := (univ : Shore G)) (t := A), mul_sum]
  apply sum_congr rfl
  intro e he
  let u := (G.ends e).1
  let v := (G.ends e).2
  have hne : u ≠ v := h e he
  have hfilter : univ.filter (fun a : V G => ¬ (u = a ↔ v = a)) = {u,v} := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    by_cases hu : a = u
    · subst a
      simp [hne.symm]
    · by_cases hv : a = v
      · subst a
        simp [hne]
      · simp [hu, hv, Ne.symm hu, Ne.symm hv]
  change (∑ a : V G, if ¬ (u = a ↔ v = a) then w e else 0) = _
  rw [← sum_filter, hfilter, sum_pair hne, two_mul]

end WeightedECSS
