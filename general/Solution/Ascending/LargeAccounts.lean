module

public import Solution.Ascending.WorkingQuotient
public import Solution.Ascending.Eligibility
import Solution.Ascending.SmallFresh
import Solution.Parameters
import Solution.Relaxation.IntegralPoints
import Mathlib.Tactic

/-! Numerical accounts and terminal incidences before a large purchase. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

theorem account_nonnegative (ha : a.valid) {i : ℕ} {v : Shore G} (hv : v ∈ a.parts i) :
    0 ≤ a.account i v := by
  have hx := ha.1.2.2.2.1.1
  exact add_nonneg (G.halfSlack_nonneg hx v (G.components_nonempty _ hv))
    (G.mass_nonneg (fun e => (hx.1 e).1) _)

theorem total_account_nonnegative (ha : a.valid) (i : ℕ) (C : Shore G) : 0 ≤ a.U i C :=
  sum_nonneg fun _ hv => a.account_nonnegative ha (mem_filter.mp hv).1

theorem total_child_slack_le_account (ha : a.valid) (i : ℕ) (C : Shore G) :
    (∑ v ∈ a.kids i C, G.halfSlack a.x v) ≤ a.U i C :=
  sum_le_sum fun v _ => le_add_of_nonneg_right
    (G.mass_nonneg (fun e => (ha.1.2.2.2.1.1.1 e).1) (G.internal (a.rest i) v))

theorem merger_F_lower (ha : a.valid) {i : ℕ} {C : Shore G} (hC : C ∈ a.parts (i+1)) :
    1 + a.U i C ≤ a.F i C := by
  have hp : (0 : ℝ) < rho := Rat.cast_pos.mpr rho_pos
  have hr : (rho : ℝ) ≤ 1 := by exact_mod_cast rho_le_one
  have hU := a.total_account_nonnegative ha i C
  have hh : a.U i C ≤ a.U i C / (rho : ℝ) := (le_div_iff₀ hp).mpr
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr hU)
  unfold F
  linarith only [hh,a.account_nonnegative ha hC]

theorem large_budget_b_nonnegative (save : Prop) : 0 ≤ penaltyBound periodB (¬ save) :=
  (show (0 : ℝ) < rho from Rat.cast_pos.mpr rho_pos).le.trans (rho_le_penalty _ _)

theorem terminal_incoming_penalty {t : Trace G} {i : ℕ} {C v : Shore G} (h : a.ready t i)
    (hv : v ∈ a.kids i C) (he : a.eligibleChild i v) :
    penaltyBound (age t i) (v ∈ t.flags i) ≤ penaltyBound periodB (C ∉ t.saving i) := by
  have hj : age t i ≤ periodB := age_le_period h.2.2.2.1.1 i
  have hm : (v ∈ t.flags i) → (C ∉ t.saving i) := fun hf hs => (h.2.2.2.2.2.2.2 C hs).2 v hv he hf
  apply (penalty_mono_flag _ hm).trans
  simp only [penaltyBound]
  have hb : (1 : ℝ) ≤ 1 + 4*(largeL : ℝ) := le_add_of_nonneg_right (by positivity)
  apply mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hj)
  have hr : (0 : ℝ) ≤ rho := Rat.cast_nonneg.mpr rho_pos.le
  have ht : (0 : ℝ) ≤ tinyT := Rat.cast_nonneg.mpr tinyT_pos.le
  split <;> positivity

theorem large_exterior_lower {t : Trace G} {i : ℕ} {C : Shore G} (h : a.ready t i) (hC : a.large i C) :
    ((a.kids i C).card : ℝ) - 1 - a.account (i+1) C ≤ G.mass a.x (a.external i C) := by
  have hk : 2 ≤ (a.kids i C).card := by have := hC.2; norm_num [largeL] at this; omega
  have hm := (WeightedECSS.merger_accounting G a h.1 i h.2.2.1).2.2 C hC.1 hk
  have hx := h.1.1.2.2.2.1.1
  have hs : 0 ≤ ∑ v ∈ a.kids i C, G.halfSlack a.x v := sum_nonneg fun v hv =>
    G.halfSlack_nonneg hx v (G.components_nonempty _ (mem_filter.mp hv).1)
  have hc : G.mass a.x (G.cut univ C) ≤ 2 + 2 * G.halfSlack a.x C := by
    by_cases h : C = univ
    · simp [h,cut,mass,halfSlack]
    · rw [G.mass_cut_eq_halfSlack a.x h]
      ring_nf
      rfl
  unfold account
  linarith only [hm,hs,hc]

theorem ineligible_child_incidence {i : ℕ} {C : Shore G} (ha : a.valid) (hi : i < a.p.count)
    (hC : a.large i C) :
    (∑ v ∈ (a.kids i C).filter (fun v => ¬ a.eligibleChild i v), G.mass a.x (G.cut (a.external i C) v)) ≤
      84 * a.F i C := by
  let W := (a.kids i C).filter (fun v => ¬ a.eligibleChild i v)
  have hk : 2 ≤ (a.kids i C).card := by have := hC.2; norm_num [largeL] at this; omega
  have hx := ha.1.2.2.2.1.1
  have hn := WeightedECSS.eligible_children G a ha i hi C hC
  have hh : ∑ v ∈ W, G.halfSlack a.x v ≤ a.U i C :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v hv _ =>
      G.halfSlack_nonneg hx v (G.components_nonempty _ (mem_filter.mp hv).1)).trans
      (a.total_child_slack_le_account ha i C)
  calc
    _ ≤ ∑ v ∈ W, G.mass a.x (G.cut univ v) := sum_le_sum fun v _ =>
      sum_le_sum_of_subset_of_nonneg (G.cut_mono (subset_univ _) _) fun e _ _ => (hx.1 e).1
    _ = 2 * (W.card : ℝ) + 2 * ∑ v ∈ W, G.halfSlack a.x v := by
      rw [mul_sum,← nsmul_eq_mul',← sum_const,← sum_add_distrib]
      exact sum_congr rfl fun v hv => by rw [G.mass_cut_eq_halfSlack a.x (a.kid_proper i C hk v (mem_filter.mp hv).1).2]; ring
    _ ≤ _ := by linarith only [hn,hh,a.merger_F_lower ha hC.1]

theorem working_terminals_of_path {i : ℕ} {A : Edges G} {v : Shore G} (hp : a.prefixOK i A)
    (hv : v ∈ a.parts i) (hPath : a.onPaths i A v ∅) :
    (a.terminals i A v = {v} ∧ G.cut A v = ∅) ∨
      (a.terminals i A v = a.leaves i A v ∧ (a.leaves i A v).card = 2) := by
  let W := a.blocks i A v
  have hcard := a.workingLabels_card hp hv
  have hdeg := a.workingLabels_degree_sum hp hv
  by_cases hn : 1 < W.card
  · right
    have hs : a.terminals i A v = a.leaves i A v := by
      ext B
      simp only [terminals,leaves,mem_filter]
      exact and_congr_right (fun hB => by have h := a.working_block_degree_pos hp hv hB hn; omega)
    have hzero : (∑ B ∈ W, ((G.cut A B).card - 2)) = 0 := by
      apply sum_eq_zero
      intro B hB
      have hb := hPath B hB
      rw [sdiff_empty] at hb
      omega
    rw [a.working_degree_balance hp hv hn,hzero]
    exact ⟨hs,rfl⟩
  · left
    have hW : W.card = 1 := by change _ + 1 = W.card at hcard; omega
    obtain ⟨B,hB⟩ := card_eq_one.mp hW
    change a.blocks i A v = {B} at hB
    have hEq : B = v := by simpa only [hB,singleton_biUnion,id_eq] using a.blocks_cover hp hv
    rw [hEq] at hB
    have hvC := hp.2.2.symm ▸ hv
    have hflat := component_flat (subset_refl A) hvC
    refine ⟨?_,hflat⟩
    simp [terminals,hB,hflat]

end WeightedECSS.Graph.Climb
