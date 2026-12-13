module

public import Solution.Assembly.BadPrices
import Mathlib.Tactic

/-! The two priced masses on flagged owners pay every nonsmall join.
The constants are rounded up to the challenge's coefficient. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Assembly.ChargeData
open Graph

variable (c : ChargeData)

@[expose] def flaggedPrice (z : Point c.G) : ℝ := ∑ e ∈ c.activeLabels,(c.d e : ℝ)*z e

lemma parent_mass_bound (z : Point c.G) (hz : c.G.boxed z) :
    c.price univ + (∑ A ∈ c.a.properNodes,c.price (c.G.parent c.d A) * cutSlack c.G z A) +
        ∑ e,c.a.labelGap e * z e ≤ 2/(c.q-1) * c.a.defect z := by
  have hQ : 0 < c.q-1 := sub_pos.mpr c.hq
  have hK : 1 ≤ 2/(c.q-1) := (le_div_iff₀ hQ).mpr (by have := c.hg; linarith)
  have hc : 0 ≤ c.price univ := c.G.cluster_price_nonneg c.d c.a.hD c.a.hRoot
  have hre : 0 ≤ ∑ e,c.a.labelGap e * z e :=
    sum_nonneg fun e _ => mul_nonneg (c.a.label_gap_nonneg e) (hz.1 e).1
  have hGap (A : Shore c.G) (hA : A ∈ c.a.properNodes) :
      c.price (c.G.parent c.d A) * cutSlack c.G z A ≤
        (2/(c.q-1)) * (c.a.nodeGap A * cutSlack c.G z A) := by
    have h := mul_le_mul_of_nonneg_right (c.a.gap_bound c.hq c.hg c.spaced hA).2 (c.a.slack_nonneg hz hA)
    convert h using 1
    ring
  have hSum := sum_le_sum (s := c.a.properNodes) hGap
  rw [← mul_sum] at hSum
  rw [c.a.defect_eq,mul_add,mul_add]
  have h₁ := mul_le_mul_of_nonneg_right hK hc
  have h₂ := mul_le_mul_of_nonneg_right hK hre
  linarith only [hSum,h₁,h₂]

private lemma price_group (z : Point c.G) :
    (∑ e ∈ c.activeLabels,c.price (c.G.labelOwner c.d e) * z e) =
      ∑ A ∈ c.activeNodes,c.price A * ownMass c.G c.d z A := by
  have hI (A : Shore c.G) : c.G.owned c.d A =
      univ.filter (fun e => c.G.labelOwner c.d e = A) := rfl
  simp_rw [ownMass,mass,hI,mul_sum,sum_filter]
  rw [sum_comm]
  unfold activeLabels
  rw [sum_filter]
  apply sum_congr rfl
  intro e _
  rw [sum_ite_eq]

lemma flagged_price_bound (z : Point c.G) (hz : c.G.boxed z) :
    c.flaggedPrice z ≤ c.mergeTotal + 2/(c.q-1) * c.a.defect z := by
  have hD (A : Shore c.G) (hA : A ∈ c.G.clusters c.d) : 0 ≤ c.price A :=
    c.G.cluster_price_nonneg c.d c.a.hD hA
  have hChild (A : Shore c.G) : 0 ≤ (∑ F ∈ c.G.children c.d A,cutSlack c.G z F) := by
    apply sum_nonneg
    intro F hF
    have h := mem_filter.mp hF
    exact c.a.slack_nonneg hz (mem_erase.mpr ⟨(h.2.1.trans_le (subset_univ _)).ne,h.1⟩)
  have hOne (A : Shore c.G) (hA : A ∈ c.activeNodes) :
      c.price A * ownMass c.G c.d z A ≤ c.mergePrice A +
        c.price A * (∑ F ∈ c.G.children c.d A,cutSlack c.G z F) + (if A = univ then c.price univ else 0) := by
    have hCl := (mem_filter.mp hA).1
    rw [c.a.weighted_local z A hCl]
    by_cases h : A = univ
    · simp [mergePrice,h,c.a.root_slack]

    · have hNon := c.a.slack_nonneg hz (mem_erase.mpr ⟨h,hCl⟩)
      simp only [mergePrice,ite_eq_right h,add_zero]
      exact sub_le_self _ (mul_nonneg (hD _ hCl) hNon)
  have hs := sum_le_sum (s := c.activeNodes) hOne
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq'] at hs
  have hChildSum : (∑ A ∈ c.activeNodes,c.price A * (∑ F ∈ c.G.children c.d A,cutSlack c.G z F)) ≤
      ∑ A ∈ c.a.properNodes,c.price (c.G.parent c.d A) * cutSlack c.G z A := by
    rw [← c.a.sum_parent (cutSlack c.G z)]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun A hA _ => mul_nonneg (hD _ hA) (hChild A))
  have hRoot : (if (univ : Shore c.G) ∈ c.activeNodes then c.price univ else 0) ≤ c.price univ := by
    split <;> first | exact le_rfl | exact hD _ c.a.hRoot
  have hErr : (∑ e ∈ c.activeLabels,c.a.labelGap e * z e) ≤ ∑ e,c.a.labelGap e * z e :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => mul_nonneg (c.a.label_gap_nonneg e) (hz.1 e).1)
  have hEq : c.flaggedPrice z =
      (∑ A ∈ c.activeNodes,c.price A * ownMass c.G c.d z A) + ∑ e ∈ c.activeLabels,c.a.labelGap e * z e := by
    rw [← c.price_group z,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    unfold PricedHierarchy.labelGap
    ring
  rw [hEq,mergeTotal]
  have hBudget := c.parent_mass_bound z hz
  linarith only [hs,hChildSum,hRoot,hErr,hBudget]

lemma total_merge_bound :
    c.mergeTotal ≤ c.G.heavyWeight c.d c.L + 800*(c.L : ℝ)/(c.q-1) * (c.a.defect c.u+c.a.defect c.y) := by
  apply c.active_merge_bound.trans
  have h := mul_le_mul_of_nonneg_left c.parent_sum_le (show 0 ≤ 2*(c.L : ℝ) by positivity)
  have he : 2*(c.L : ℝ)*(400/(c.q-1)*(c.a.defect c.u+c.a.defect c.y)) =
      800*(c.L : ℝ)/(c.q-1)*(c.a.defect c.u+c.a.defect c.y) := by ring
  rw [he] at h
  linarith

lemma flagged_budget :
    2500 * c.flaggedPrice c.u + 2502 * c.flaggedPrice c.y ≤
      10^4 * c.G.heavyWeight c.d c.L +
        (10^7 * (c.L : ℝ)/(c.q-1)) * (c.a.defect c.u+c.a.defect c.y) := by
  have hQ : 0 < c.q-1 := sub_pos.mpr c.hq
  have hU := c.flagged_price_bound c.u c.boxed
  have hY := c.flagged_price_bound c.y c.boxed_comparison
  have hM := c.total_merge_bound
  have hnU := c.a.defect_nonneg c.hq c.hg c.spaced c.boxed
  have hnY := c.a.defect_nonneg c.hq c.hg c.spaced c.boxed_comparison
  have hW : 0 ≤ c.G.heavyWeight c.d c.L := by
    unfold heavyWeight
    apply sum_nonneg
    intro A hA
    change 0 ≤ (if c.L < (c.G.children c.d A).card then c.price A * ((c.G.children c.d A).card-1 : ℕ) else 0)
    split
    · exact mul_nonneg (c.G.cluster_price_nonneg c.d c.a.hD hA) (Nat.cast_nonneg _)
    · exact le_rfl
  have hL : (2 : ℝ) ≤ c.L := by exact_mod_cast c.hL
  have h₁ := mul_nonneg (show 0 ≤ 5998400*(c.L : ℝ)-5004 by linarith) (div_nonneg (add_nonneg hnU hnY) hQ.le)
  have h₂ := div_nonneg hnU hQ.le
  linear_combination 2500*hU + 2502*hY + 5002*hM + h₁ + 4*h₂ + 4998*hW

end WeightedECSS.Assembly.ChargeData
