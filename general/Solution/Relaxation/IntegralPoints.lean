module

public import Solution.Graph.Connectivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Installed, feasible edge sets satisfy the ordinary relaxation. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace WeightedECSS.Graph

variable (G : Graph)

theorem mass_incidence (A B : Edges G) :
    G.mass (G.incidence A) B = ((B ∩ A).card : ℝ) := by
  classical
  unfold mass incidence
  rw [← sum_filter]
  rw [show B.filter (· ∈ A) = B ∩ A by ext e; simp]
  simp

theorem cut_inter (A B : Edges G) (S : Shore G) :
    G.cut (A ∩ B) S = G.cut A S ∩ B := by
  ext e
  simp only [mem_cut_iff, mem_inter]
  tauto

theorem mass_cut_incidence (A : Edges G) (S : Shore G) :
    G.mass (G.incidence A) (G.cut univ S) = ((G.cut A S).card : ℝ) := by
  rw [mass_incidence, ← cut_inter, univ_inter]

theorem ordinary_incidence {A : Edges G} (hA : G.integral A) : G.ordinary (G.incidence A) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e
    unfold incidence
    split <;> simp
  · intro S hS
    rw [mass_cut_incidence]
    exact_mod_cast hA.1 S hS
  · intro e he
    simp [incidence, hA.2 he]

theorem mass_nonneg {x : Point G} (h : ∀ e, 0 ≤ x e) (A : Edges G) :
    0 ≤ G.mass x A :=
  sum_nonneg fun e _ => h e

theorem z_incidence (A : Edges G) : G.z (G.incidence A) = (G.price A : ℝ) := by
  classical
  simp only [z, spend, incidence, mul_ite, mul_one, mul_zero, ← sum_filter, filter_mem_eq_inter,
    univ_inter, price, Rat.cast_sum]

end WeightedECSS.Graph
