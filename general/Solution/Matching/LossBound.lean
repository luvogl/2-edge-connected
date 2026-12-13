module

public import Solution.Matching.TightCover
import Solution.Optimization.Mean
import Mathlib.Tactic

/-! Charge any decrease from the guide to a disjoint family of tight odd sets. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS.Graph

variable (G : Graph)

theorem odd_guide_loss (x p : Point G) (hp : G.matchingPoint p) (hpx : ∀ e, p e ≤ x e)
    (hx : ∀ v, G.mass x (G.cut univ {v}) ≤ 1) (hn : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    (hcover : ∀ e, p e < x e → ∃ S, G.tightOdd p S ∧ e ∈ G.internal univ S)
    (err : V G → ℝ) (he : ∀ v, 0 ≤ err v)
    (hOdd : ∀ S : Shore G, Odd S.card → 2*G.mass x (G.internal univ S) ≤ (S.card : ℝ)-1+∑ v ∈ S,err v) :
    G.mass x univ - (∑ v,err v)/2 ≤ G.mass p univ := by
  classical
  obtain ⟨F,hF,hT,hDis⟩ := G.disjoint_tight_cover x p hp hpx hx hn hcover
  let d (e : E G) : ℝ := x e - p e
  have hd (e : E G) : 0 ≤ d e := sub_nonneg.mpr (hpx e)
  have heDis : (↑F : Set (Shore G)).PairwiseDisjoint (G.internal univ) := by
    intro A hA B hB hn'
    apply disjoint_left.mpr
    intro e ha hb
    exact disjoint_left.mp (hDis hA hB hn') ((mem_filter.mp ha).2.1) ((mem_filter.mp hb).2.1)
  have hSum : (∑ e, d e) = ∑ S ∈ F, ∑ e ∈ G.internal univ S, d e := by
    rw [← sum_biUnion heDis]
    symm
    apply sum_subset (subset_univ _)
    intro e _ he
    by_contra hn
    have hh : p e < x e := by
      have h := (hd e).lt_of_ne (Ne.symm hn)
      exact sub_pos.mp h
    obtain ⟨S,hS,hE⟩ := hF e hh
    exact he (mem_biUnion.mpr ⟨S,hS,hE⟩)
  have hCharge (S : Shore G) (hS : S ∈ F) :
      2*(∑ e ∈ G.internal univ S, d e) ≤ ∑ v ∈ S, err v := by
    simp only [d,sum_sub_distrib]
    have h := hT S hS
    have ht := hOdd S h.1
    have hh := h.2
    unfold mass at hh ht
    linarith only [hh,ht]
  have hBudget : (∑ S ∈ F, ∑ v ∈ S, err v) ≤ ∑ v,err v := by
    change (∑ S ∈ F, ∑ v ∈ id S, err v) ≤ ∑ v,err v
    rw [← sum_biUnion hDis]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => he v)
  have h := sum_le_sum (s := F) hCharge
  rw [← mul_sum,← hSum] at h
  have hFinal := h.trans hBudget
  simp only [d,sum_sub_distrib] at hFinal
  unfold mass
  linarith only [hFinal]

theorem matching_mean_card (w : Mix (Edges G)) :
    mean w (fun H => (H.card : ℝ)) = ∑ e, mean w (fun H => G.incidence H e) := by
  have h (H : Edges G) : (H.card : ℝ) = ∑ e : E G, G.incidence H e := by
    simp only [incidence,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
  simp_rw [h]
  exact mean_finset_sum w univ (fun e H => G.incidence H e)

end WeightedECSS.Graph
