module

public import Solution.Ascending.MergerAccounting
import Solution.Relaxation.IntegralPoints
import Solution.Parameters
import Mathlib.Tactic

/-! A child fails the eligibility test only by spending cut slack or
unprocessed incidence. Summing these charges bounds the number of failures. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

private theorem count_gt_le_sum {ι : Type} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) {r : ℝ} (hr : 0 < r) :
    ((S.filter fun i => r < f i).card : ℝ) ≤ (∑ i ∈ S, f i) / r := by
  apply (le_div_iff₀ hr).mpr
  rw [← nsmul_eq_mul, ← sum_const]
  exact (sum_le_sum fun i hi => (mem_filter.mp hi).2.le).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => hf i hi)

/-- Charge ineligible children to either their cut slack or their remaining
incidence in the current and later bands. -/
theorem eligible_children (G : Graph) (a : Climb G) (ha : a.valid) (i : ℕ) (_hi : i < a.p.count)
    (C : Shore G) (hc : a.large i C) :
    (((a.kids i C).filter fun v => ¬ a.eligibleChild i v).card : ℝ) ≤ 41 * a.F i C := by
  let B := a.kids i C
  let sig : Shore G → ℝ := G.halfSlack a.x
  let H : Shore G → ℝ := fun v =>
    2 * a.insideMass i v + G.mass a.x (G.cut (a.rest (i+1)) v)
  have hbox := ha.1.2.2.2.1.1
  have hx : ∀ e, 0 ≤ a.x e := fun e => (hbox.1 e).1
  have hr : 0 < (rho : ℝ) := Rat.cast_pos.mpr rho_pos
  have hr' : (rho : ℝ) ≤ 1 := by exact_mod_cast rho_le_one
  have hv : ∀ v ∈ B, 0 ≤ sig v := fun v hv =>
    G.halfSlack_nonneg hbox v (G.components_nonempty _ (mem_filter.mp hv).1)
  have hinside (j : ℕ) (v : Shore G) : 0 ≤ a.insideMass j v := G.mass_nonneg hx _
  have hU : 0 ≤ a.U i C := sum_nonneg fun v hm => add_nonneg (hv v hm) (hinside i v)
  have hC : 0 ≤ a.account (i+1) C :=
    add_nonneg (G.halfSlack_nonneg hbox C (G.components_nonempty _ hc.1)) (hinside _ _)
  have hsum : (∑ v ∈ B, sig v) ≤ a.U i C := by
    exact sum_le_sum fun v hv => le_add_of_nonneg_right (hinside i v)
  have hU' : a.U i C ≤ a.U i C / rho := (le_div_iff₀ hr).mpr
    (by simpa using mul_le_mul_of_nonneg_left hr' hU)
  have hsig : ((B.filter fun v => (rho : ℝ) < sig v).card : ℝ) ≤ a.F i C := by
    have hh := count_gt_le_sum B sig hv hr
    have ht := (div_le_div_of_nonneg_right hsum hr.le)
    unfold Climb.F
    linarith
  have hHnonneg : ∀ v ∈ B, 0 ≤ H v := fun v _ =>
    add_nonneg (mul_nonneg (by norm_num) (hinside _ _)) (G.mass_nonneg hx _)
  have hcuts := a.sum_kid_cuts ha i C hc.1 (a.rest (i+1))
  have htail : G.mass a.x (G.internal (G.crossingLabels (univ \ a.rest i) ∩ a.rest (i+1)) C) ≤
      a.insideMass (i+1) C := by
    apply sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ inter_subset_right)
    exact fun e _ _ => hx e
  have hcut : G.mass a.x (G.cut (a.rest (i+1)) C) ≤ G.mass a.x (G.cut univ C) :=
    sum_le_sum_of_subset_of_nonneg (cut_mono G (subset_univ _) _) (fun e _ _ => hx e)
  have hCslack : G.mass a.x (G.cut univ C) ≤ 2 + 2 * sig C := by
    by_cases h : C = univ
    · simp [h,cut,mass,sig,halfSlack]
    · rw [G.mass_cut_eq_halfSlack a.x h]
      unfold sig
      linarith
  have hI : (∑ v ∈ B, a.insideMass i v) ≤ a.U i C :=
    sum_le_sum fun v hm => le_add_of_nonneg_left (hv v hm)
  have hHsum : (∑ v ∈ B, H v) ≤ 2 * a.F i C := by
    simp only [H,sum_add_distrib,← mul_sum]
    change (∑ v ∈ B, G.mass a.x (G.cut (a.rest (i+1)) v)) = _ at hcuts
    unfold Climb.F Climb.account
    change 2 * (∑ v ∈ B, a.insideMass i v) + (∑ v ∈ B, G.mass a.x (G.cut (a.rest (i+1)) v)) ≤
      2 * (1 + a.U i C / (rho : ℝ) + (sig C + a.insideMass (i+1) C))
    linarith
  have hH : ((B.filter fun v => (1 : ℝ)/20 < H v).card : ℝ) ≤ 40 * a.F i C := by
    have hh := count_gt_le_sum B H hHnonneg (show (0 : ℝ) < 1 / 20 by norm_num)
    have ht := (div_le_div_of_nonneg_right hHsum (show (0 : ℝ) ≤ 1/20 by norm_num))
    linarith
  have hfail : (B.filter fun v => ¬ a.eligibleChild i v) =
      (B.filter fun v => (rho : ℝ) < sig v) ∪ (B.filter fun v => (1 : ℝ)/20 < H v) := by
    ext v
    simp only [mem_filter, mem_union, Climb.eligibleChild, not_and_or, not_le, H, sig]
    tauto
  rw [hfail]
  have hcard := card_union_le (B.filter fun v => (rho : ℝ) < sig v)
    (B.filter fun v => (1 : ℝ)/20 < H v)
  have hcount : (((B.filter fun v => (rho : ℝ) < sig v) ∪
      (B.filter fun v => (1 : ℝ)/20 < H v)).card : ℝ) ≤
      ((B.filter fun v => (rho : ℝ) < sig v).card : ℝ) +
      ((B.filter fun v => (1 : ℝ)/20 < H v).card : ℝ) := by exact_mod_cast hcard
  linarith

end WeightedECSS
