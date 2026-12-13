module

public import Solution.Ascending.MergerWorkingData
public import Solution.Ascending.LargePurchaseBudget
import Solution.Ascending.Hierarchy
import Solution.Graph.Connectivity
import Solution.Parameters
import Mathlib.Tactic

/-! Charge the complementary-bank purchase to the large-merger budget. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb.Merger

variable (c : Merger)

abbrev bankChildren := c.Q.bankChildren c.old c.scope
abbrev complementary := c.Q.complementaryLabels c.old c.X c.eligible
abbrev complementaryMass := c.Q.mass c.a.x c.complementary
abbrev bankSlack := ∑ D ∈ c.bankChildren, c.Q.childSlack c.a.x D

theorem complementary_supported : c.complementary ⊆ c.Q.internal univ c.scope :=
  ((filter_subset _ _).trans (filter_subset _ _) : c.complementary ⊆ c.X).trans c.external_supported

theorem complementary_incidence :
    (∑ D ∈ c.bankChildren, c.Q.mass c.a.x (c.Q.cut c.complementary D)) = 2*c.complementaryMass := by
  have hw := c.a.working_bankChildren_cover c.n_pos c.ready.1 c.pre c.large.1
  have h := c.Q.sum_component_cuts c.old c.complementary c.bankChildren (filter_subset _ _) c.a.x
  change _ = 2*c.Q.mass c.a.x (c.Q.internal (c.Q.crossingLabels c.old ∩ c.complementary) (c.bankChildren.biUnion id)) +
    c.Q.mass c.a.x (c.Q.cut c.complementary (c.bankChildren.biUnion id)) at h
  have hX : c.Q.crossingLabels c.old ∩ c.complementary = c.complementary := by
    apply inter_eq_right.mpr
    intro e he
    exact (c.Q.mem_crossingLabels _ _).mpr (c.external_between e ((filter_subset _ _).trans (filter_subset _ _) he))
  have hI : c.Q.internal c.complementary c.scope = c.complementary := filter_eq_self.mpr fun e he =>
    (mem_filter.mp (c.complementary_supported he)).2
  have hZ : c.Q.cut c.complementary c.scope = ∅ := (c.Q.cut_eq_empty_iff _ _).mpr fun e he =>
    iff_of_true (mem_filter.mp (c.complementary_supported he)).2.1 (mem_filter.mp (c.complementary_supported he)).2.2
  rw [hX,show c.bankChildren.biUnion id = c.scope from hw,hI,hZ] at h
  simpa only [mass,Finset.sum_empty,add_zero] using h

theorem bank_error_bound {R : Edges c.G} (hR : c.Splits R)
    (hMass : (1-(10^12)⁻¹)* (c.kids.card : ℝ) ≤ c.complementaryMass) :
    1 + (∑ D ∈ c.bankChildren, (c.Q.bankDeficit c.complementary c.a.x D + c.Q.childSlack c.a.x D)) + R.card ≤
      1+2*(10^12)⁻¹*(c.kids.card : ℝ)+7*c.a.U c.i c.C := by
  have hI := c.complementary_incidence
  have hS := c.total_slack
  have h2 : (∑ D ∈ c.bankChildren, (c.Q.bankDeficit c.complementary c.a.x D + c.Q.childSlack c.a.x D)) =
      2*(c.kids.card : ℝ)+3*c.bankSlack-2*c.complementaryMass := by
    simp only [bankDeficit]
    rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,c.children_count,hI]
    ring
  rw [h2]
  linarith only [hMass,hS,hR.count]

theorem bank_purchase_budget {R H : Edges c.G} (hR : c.Splits R)
    (hMass : (1-(10^12)⁻¹)* (c.kids.card : ℝ) ≤ c.complementaryMass)
    (hCost : (H.card : ℝ) ≤ (2-25/10^8)*c.bankChildren.card +
      1500*(1+(∑ D ∈ c.bankChildren, (c.Q.bankDeficit c.complementary c.a.x D+c.Q.childSlack c.a.x D))+R.card) +
      2*c.bankSlack/(rho : ℝ)) :
    (H.card : ℝ) ≤ (2-(beta : ℝ))*((c.kids.card : ℝ)-1) + 10^6 * c.a.F c.i c.C := by
  have hU := c.a.total_account_nonnegative c.ready.1 c.i c.C
  have hF : 1 + c.a.U c.i c.C / (rho : ℝ) ≤ c.a.F c.i c.C :=
    le_add_of_nonneg_right (c.a.account_nonnegative c.ready.1 c.large.1)
  have hp : (0 : ℝ) < rho := Rat.cast_pos.mpr rho_pos
  have h1 : (rho : ℝ) ≤ 1 := by exact_mod_cast rho_le_one
  rw [show c.bankChildren.card = c.kids.card from c.children_count] at hCost
  exact WeightedECSS.Climb.large_bank_cost_bound _ _ _ _ _ _ (Nat.cast_nonneg _) hU hp h1 hF
    (c.bank_error_bound hR hMass) c.total_slack hCost

end WeightedECSS.Graph.Climb.Merger
