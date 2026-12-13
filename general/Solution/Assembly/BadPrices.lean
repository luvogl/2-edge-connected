module

public import Solution.Assembly.Defect
public import Solution.Assembly.IntegralStates
import Solution.Relaxation.IntegralPoints
import Mathlib.Tactic

/-! Charge a bad node and its parent to the node's two comparison slacks.
Large arities are charged directly to the heavy weight. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Assembly
open Graph

structure ChargeData where
  a : PricedHierarchy
  q : ℝ
  hq : 1 < q
  hg : q ≤ 2
  spaced : a.G.spaced a.d q
  L : ℕ
  hL : 2 ≤ L
  u : Point a.G
  boxed : a.G.boxed u
  O : Edges a.G
  integral : a.G.integral O

namespace ChargeData
variable (c : ChargeData)

abbrev G := c.a.G
abbrev d := c.a.d
abbrev y := c.G.incidence c.O
abbrev price := c.G.clusterPrice c.d

@[expose] def bad (C : Shore c.G) : Prop := ¬ goodCluster c.G c.u c.O C

@[expose] def badNodes : Finset (Shore c.G) := c.a.properNodes.filter c.bad

@[expose] def flagged (C : Shore c.G) : Prop :=
  c.bad C ∨ (∃ F ∈ c.G.children c.d C,c.bad F) ∨ c.L < (c.G.children c.d C).card

@[expose] def activeNodes : Finset (Shore c.G) := (c.G.clusters c.d).filter c.flagged

@[expose] def activeLabels : Edges c.G := univ.filter (fun e => c.G.labelOwner c.d e ∈ c.activeNodes)

@[expose] def mergePrice (C : Shore c.G) : ℝ := c.price C * ((c.G.children c.d C).card-1 : ℕ)

@[expose] def mergeTotal : ℝ := ∑ C ∈ c.activeNodes,c.mergePrice C

lemma boxed_comparison : c.G.boxed c.y := (c.G.ordinary_incidence c.integral).1

lemma incidence_mass (A : Edges c.G) : c.G.mass c.y A = (A ∩ c.O).card := by
  rw [mass,show A ∩ c.O = A.filter (· ∈ c.O) from by ext e; simp]
  change (∑ e ∈ A,if e ∈ c.O then (1 : ℝ) else 0) = _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma comparison_slack (C : Shore c.G) :
    cutSlack c.G c.y C = (c.G.cut c.O C).card / (2 : ℝ) - 1 := by
  have he : c.G.cut univ C ∩ c.O = c.G.cut c.O C := by
    ext e
    simp only [mem_inter,c.G.mem_cut_iff,mem_univ,true_and,and_comm]
  rw [cutSlack,c.incidence_mass,he]

lemma bad_slack (C : Shore c.G) (hC : C ∈ c.badNodes) :
    (1 : ℝ)/200 ≤ cutSlack c.G c.u C + cutSlack c.G c.y C := by
  obtain ⟨hP,hBad⟩ := mem_filter.mp hC
  have hProper := c.a.proper_node hP
  have hU := c.a.slack_nonneg c.boxed hP
  have hY := c.a.slack_nonneg c.boxed_comparison hP
  by_cases h : (c.G.cut c.O C).card = 2
  · have hn : (201 : ℝ)/100 < c.G.mass c.u (c.G.cut univ C) :=
      lt_of_not_ge (fun hh => hBad (Or.inr ⟨h,hh⟩))
    change (1 : ℝ)/200 ≤ (c.G.mass c.u (c.G.cut univ C)/2-1) + cutSlack c.G c.y C
    linarith only [hn,hY]
  · have hC := c.integral.1 C hProper
    change 2 ≤ (c.G.cut c.O C).card at hC
    have hNat : 3 ≤ (c.G.cut c.O C).card := by omega
    have hR : (3 : ℝ) ≤ (c.G.cut c.O C).card := by exact_mod_cast hNat
    rw [c.comparison_slack]
    linarith

lemma flagged_of_bad (C : Shore c.G) (h : C ∈ c.badNodes) : c.flagged C :=
  Or.inl (mem_filter.mp h).2

lemma bad_or_parent {C : Shore c.G} (hC : C ∈ c.activeNodes)
    (hN : (c.G.children c.d C).card ≤ c.L) :
    ∃ B ∈ c.badNodes, C = B ∨ C = c.G.parent c.d B := by
  obtain ⟨hCl,h⟩ := mem_filter.mp hC
  rcases h with h | h | h
  · exact ⟨C,mem_filter.mpr ⟨mem_erase.mpr ⟨fun hEq => h (Or.inl hEq),hCl⟩,h⟩,Or.inl rfl⟩
  · obtain ⟨D,hD,hBad⟩ := h
    have hP := (mem_filter.mp hD).2.1.trans_le (subset_univ _)
    exact ⟨D,mem_filter.mpr ⟨mem_erase.mpr ⟨hP.ne,(mem_filter.mp hD).1⟩,hBad⟩,
      Or.inr (c.G.parent_of_child c.d hCl c.a.hRoot hD).symm⟩
  · exact (h.not_ge hN).elim

lemma active_merge_bound :
    c.mergeTotal ≤ c.G.heavyWeight c.d c.L +
      2 * (c.L : ℝ) * (∑ B ∈ c.badNodes,c.price (c.G.parent c.d B)) := by
  have hp (A : Shore c.G) (ha : A ∈ c.G.clusters c.d) : 0 ≤ c.price A :=
    c.G.cluster_price_nonneg c.d c.a.hD ha
  have hTerm (A : Shore c.G) (hA : A ∈ c.G.clusters c.d) :
      (if c.flagged A then c.mergePrice A else 0) ≤
        (if c.L < (c.G.children c.d A).card then c.mergePrice A else 0) +
        ∑ B ∈ c.badNodes, ((if A = B then 1 else 0) + (if A = c.G.parent c.d B then 1 else 0)) *
          ((c.L : ℝ) * c.price (c.G.parent c.d B)) := by
    have hBase (B : Shore c.G) (hb : B ∈ c.badNodes) :
        0 ≤ (c.L : ℝ) * c.price (c.G.parent c.d B) :=
      mul_nonneg (by positivity) (hp _ (c.a.parent_node (mem_filter.mp hb).1))
    have hTermN (B : Shore c.G) (hb : B ∈ c.badNodes) :
        0 ≤ ((if A = B then (1 : ℝ) else 0) + (if A = c.G.parent c.d B then 1 else 0)) *
          ((c.L : ℝ) * c.price (c.G.parent c.d B)) :=
      mul_nonneg (add_nonneg (by split <;> norm_num) (by split <;> norm_num)) (hBase _ hb)
    have hAll := sum_nonneg hTermN
    by_cases hLarge : c.L < (c.G.children c.d A).card
    · simp [flagged,Or.inr (Or.inr hLarge),hLarge,hAll]
    · rw [ite_eq_right hLarge,zero_add]
      by_cases hFlag : c.flagged A
      · rw [ite_eq_left hFlag]
        obtain ⟨B,hB,hEq⟩ := c.bad_or_parent (mem_filter.mpr ⟨hA,hFlag⟩) (Nat.le_of_not_gt hLarge)
        have hP : c.price A ≤ c.price (c.G.parent c.d B) := by
          rcases hEq with h | h
          · have hLe := (c.a.gap_bound c.hq c.hg c.spaced (mem_filter.mp hB).1).1
            rw [h]
            exact sub_nonneg.mp hLe
          · rw [h]
        have hArity : (((c.G.children c.d A).card-1 : ℕ) : ℝ) ≤ c.L := by
          exact_mod_cast ((Nat.sub_le _ _).trans (Nat.le_of_not_gt hLarge))
        have hCmp := mul_le_mul hArity hP (hp A hA) (Nat.cast_nonneg _)
        have hOne : (1 : ℝ) ≤ (if A = B then 1 else 0) + (if A = c.G.parent c.d B then 1 else 0) := by
          rcases hEq with h | h <;> simp [h] <;> split <;> norm_num
        exact ((show c.mergePrice A ≤ (c.L : ℝ) * c.price (c.G.parent c.d B) by
          unfold mergePrice
          rw [mul_comm]
          exact hCmp).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hOne (hBase B hB))).trans
            (single_le_sum hTermN hB)
      · simpa only [ite_eq_right hFlag] using hAll
  have hs := sum_le_sum (s := c.G.clusters c.d) hTerm
  rw [← sum_filter,sum_add_distrib] at hs
  have ht : (∑ A ∈ c.G.clusters c.d,∑ B ∈ c.badNodes,
      ((if A = B then (1 : ℝ) else 0) + (if A = c.G.parent c.d B then 1 else 0)) *
        ((c.L : ℝ) * c.price (c.G.parent c.d B))) =
      2*(c.L : ℝ)*(∑ B ∈ c.badNodes,c.price (c.G.parent c.d B)) := by
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro B hB
    rw [← sum_mul,sum_add_distrib,sum_ite_eq',sum_ite_eq',
      ite_eq_left (mem_erase.mp (mem_filter.mp hB).1).2,
      ite_eq_left (c.a.parent_node (mem_filter.mp hB).1)]
    ring
  rwa [ht] at hs

lemma parent_sum_le :
    (∑ B ∈ c.badNodes,c.price (c.G.parent c.d B)) ≤
      400 / (c.q-1) * (c.a.defect c.u + c.a.defect c.y) := by
  have hQ : 0 < c.q-1 := sub_pos.mpr c.hq
  have hL (B : Shore c.G) (hB : B ∈ c.badNodes) :
      c.price (c.G.parent c.d B) ≤ 400/(c.q-1) *
        (c.a.nodeGap B * (cutSlack c.G c.u B + cutSlack c.G c.y B)) := by
    have h := c.a.gap_bound c.hq c.hg c.spaced (mem_filter.mp hB).1
    apply h.2.trans
    have hh := mul_le_mul_of_nonneg_left (c.bad_slack B hB) h.1
    apply (div_le_iff₀ hQ).mpr
    calc
      _ ≤ 400 * (c.a.nodeGap B * (cutSlack c.G c.u B + cutSlack c.G c.y B)) := by linarith only [hh]
      _ = _ := by field_simp
  have hSum := sum_le_sum (s := c.badNodes) hL
  rw [← mul_sum] at hSum
  have hSub : (∑ B ∈ c.badNodes,c.a.nodeGap B * (cutSlack c.G c.u B + cutSlack c.G c.y B)) ≤
      ∑ B ∈ c.a.properNodes,c.a.nodeGap B * (cutSlack c.G c.u B + cutSlack c.G c.y B) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun B hB _ =>
      mul_nonneg (c.a.gap_bound c.hq c.hg c.spaced hB).1
        (add_nonneg (c.a.slack_nonneg c.boxed hB) (c.a.slack_nonneg c.boxed_comparison hB)))
  have hRest :
      (∑ B ∈ c.a.properNodes,c.a.nodeGap B * (cutSlack c.G c.u B + cutSlack c.G c.y B)) ≤
      c.a.defect c.u + c.a.defect c.y := by
    rw [c.a.defect_eq,c.a.defect_eq]
    simp only [mul_add,sum_add_distrib]
    have hRoot := c.G.cluster_price_nonneg c.d c.a.hD c.a.hRoot
    have hp (z : Point c.G) (hz : c.G.boxed z) : 0 ≤ ∑ e,c.a.labelGap e * z e :=
      sum_nonneg fun e _ => mul_nonneg (c.a.label_gap_nonneg e) (hz.1 e).1
    linarith only [hRoot,hp _ c.boxed,hp _ c.boxed_comparison]
  exact hSum.trans (mul_le_mul_of_nonneg_left (hSub.trans hRest) (div_nonneg (show (0 : ℝ) ≤ 400 by norm_num) hQ.le))

end ChargeData
end WeightedECSS.Assembly
