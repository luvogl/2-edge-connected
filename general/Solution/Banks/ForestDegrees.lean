module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-! A forest's degree-one vertices pay for all the incidences at branching vertices. -/

public section
noncomputable section
set_option autoImplicit false
open Finset

namespace WeightedECSS.Bank

private theorem branch_degree_budget_on {V : Type} (D : Finset V) (degree : V → ℕ)
    (hPos : ∀ v ∈ D, 0 < degree v) (hSum : ∑ v ∈ D, degree v ≤ 2*D.card) :
    (∑ v ∈ D with 3 ≤ degree v, degree v) ≤ 3*(D.filter (fun v => degree v = 1)).card := by
  have hLocal (v : V) (hv : v ∈ D) :
      (if 3 ≤ degree v then (degree v : ℤ) else 0) ≤
        3*((degree v : ℤ)-2) + if degree v = 1 then 3 else 0 := by
    have := hPos v hv
    split <;> split <;> omega
  have h := sum_le_sum hLocal
  simp only [sum_add_distrib,← sum_filter,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  have hDegree : (∑ v ∈ D, (degree v : ℤ)) ≤ 2*(D.card : ℤ) := by exact_mod_cast hSum
  have hBound : (∑ v ∈ D with 3 ≤ degree v, (degree v : ℤ)) ≤
      3 * ((D.filter (fun v => degree v = 1)).card : ℤ) := by omega
  exact_mod_cast hBound

theorem forest_branch_degree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsAcyclic) :
    (∑ v ∈ univ with 3 ≤ G.degree v, G.degree v) ≤
      3*(univ.filter fun v => G.degree v = 1).card := by
  classical
  let D := G.support.toFinset
  have hMem (v : V) : v ∈ D ↔ 0 < G.degree v :=
    Set.mem_toFinset.trans (G.degree_pos_iff_mem_support (v := v)).symm
  have hd : (∑ v ∈ D, G.degree v) = ∑ v, G.degree v :=
    sum_subset (subset_univ D) (fun v _ hv => Nat.eq_zero_of_not_pos (fun h => hv ((hMem _).mpr h)))
  have hCard := (hG.induce G.support).ncard_edgeSet_add_card_connectedComponent
  have hEdge : (G.induce G.support).edgeSet.ncard = G.edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card']
    exact G.card_edgeFinset_induce_support
  have hLe : G.edgeFinset.card ≤ D.card := calc
    _ = (G.induce G.support).edgeSet.ncard := hEdge.symm
    _ ≤ Nat.card G.support := hCard ▸ Nat.le_add_right _ _
    _ = D.card := Set.ncard_eq_toFinset_card' G.support
  have hTotal : (∑ v ∈ D, G.degree v) ≤ 2*D.card := by
    rw [hd,G.sum_degrees_eq_twice_card_edges]
    exact Nat.mul_le_mul_left 2 hLe
  have hBranch : D.filter (fun v => 3 ≤ G.degree v) = univ.filter (fun v => 3 ≤ G.degree v) := by
    ext v
    simp only [mem_filter,hMem,mem_univ,true_and]
    omega
  have hLeaf : D.filter (fun v => G.degree v = 1) = univ.filter (fun v => G.degree v = 1) := by
    ext v
    simp only [mem_filter,hMem,mem_univ,true_and]
    omega
  simpa only [hBranch,hLeaf] using branch_degree_budget_on D (fun v => G.degree v) (fun v hv => (hMem v).mp hv) hTotal

end WeightedECSS.Bank
