module

public import Solution.Ascending.TerminalMergerBounds
import all Solution.Terminal.Histories
import Solution.Ascending.SmallCertificates
import Solution.Ascending.SmallDeferralBudget
import Solution.Graph.CutSums
import Solution.Graph.Connectivity
import Solution.Optimization.Mean
import Solution.Parameters
import Solution.Relaxation.IntegralPoints
import Solution.Terminal.FreshRows
import Mathlib.Tactic

/-! Bound the total penalty in the terminal matching input. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

theorem terminal_penalty_per_block {t : Trace G} {i : ℕ} {C : Shore G} {T : Terminal G}
    (h : a.ready t i) (hT : a.terminalAt t i C T) {B : Shore G} (hB : B ∈ T.blocks) :
    G.evalPenalty (T.penalty B) a.x ≤ penaltyBound periodB (C ∉ t.saving i) +
      G.mass a.x (G.cut (a.rest i \ T.labels) B) := by
  let A := t.entry i
  let R := a.reserve i A
  let b := penaltyBound periodB (C ∉ t.saving i)
  have hB' := hT.2.2.2 B hB
  have hx (e : E G) : 0 ≤ a.x e := (h.1.1.2.2.2.1.1.1 e).1
  by_cases hb : G.cut A B = ∅
  · rw [ite_eq_left hb] at hB'
    rw [hB'.2,G.evalPenalty_sorted]
    simp only [List.map_nil,List.sum_nil,add_zero]
    linarith only [large_budget_b_nonnegative (C ∈ t.saving i)]
  · rw [ite_eq_right hb] at hB'
    obtain ⟨_,v,hv,helig,hleaf,P,_,hCert,hEq⟩ := hB'
    have hPen := hCert.2.1
    have hR := a.reserve_cut_leaf_small h.1 h.2.2.2.2.2.1 (mem_filter.mp hv).1 hleaf
    have hbound := a.terminal_incoming_penalty h hv helig
    have hsub : G.cut ((R ∪ a.rest i) \ T.labels) B ⊆ G.cut R B ∪ G.cut (a.rest i \ T.labels) B := by
      intro e he
      simp only [mem_cut_iff,mem_sdiff,mem_union] at he ⊢
      tauto
    have hm : G.mass a.x (G.cut ((R ∪ a.rest i) \ T.labels) B) ≤
        G.mass a.x (G.cut R B) + G.mass a.x (G.cut (a.rest i \ T.labels) B) :=
      (sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hx e)).trans (G.mass_union_le hx _ _)
    rw [hEq,G.evalPenalty_append_coords]
    linarith only [hm,hR,hPen,hbound]

theorem terminal_full_budget {t : Trace G} {i : ℕ} {C : Shore G} {T : Terminal G}
    (h : a.ready t i) (hT : a.terminalAt t i C T) :
    (∑ B ∈ T.blocks, G.evalPenalty (T.penalty B) a.x) ≤
      a.terminalError i C (C ∈ t.saving i) + 2 * ((a.kids i C).card - G.mass a.x T.labels) := by
  let A := t.entry i
  let W := a.eligibleKids i C
  let L := G.mass a.x T.labels
  let b := penaltyBound periodB (C ∉ t.saving i)
  let f (B : Shore G) := G.mass a.x (G.cut (a.rest i) B)
  have hp := h.2.2.2.2.2.1
  have hx (e : E G) : 0 ≤ a.x e := (h.1.1.2.2.2.1.1.1 e).1
  have hj : age t i ≤ periodB := age_le_period h.2.2.2.1.1 i
  have hTOK := a.terminalAt_terminalOK hT
  have hwo : T.blocks = W.biUnion (a.terminals i A) := hT.1
  have hd := a.terminals_pairwise_disjoint (C := C) hp
  have hcount : (T.blocks.card : ℝ) ≤ 2*(a.kids i C).card := by
    rw [hwo,card_biUnion hd]
    refine le_trans (b := 2*(W.card : ℝ)) ?_ ?_
    · have hcard : (∑ v ∈ W, (a.terminals i A v).card) ≤ ∑ _ ∈ W, 2 := by
        apply sum_le_sum
        intro v hv
        obtain ⟨hv,he⟩ := mem_filter.mp hv
        have hpath := a.eligible_onPaths h.1 hp hj (fun C hC S hS hc => by
          obtain ⟨P,_,hP⟩ := h.2.2.2.2.2.2.1 C hC S hS hc
          exact ⟨P,trivial,hP⟩) (mem_filter.mp hv).1 he
        exact (a.terminalDemand_sum hp (mem_filter.mp hv).1 hpath).2
      rw [sum_const,nsmul_eq_mul,Nat.mul_comm] at hcard
      exact_mod_cast hcard
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact_mod_cast card_filter_le _ _
  have hf : (∑ B ∈ T.blocks, f B) ≤ 2*(a.kids i C).card + 2*a.U i C := by
    rw [hwo,sum_biUnion hd]
    apply (sum_le_sum (g := fun v => 2+2*a.account i v) ?_).trans
    · have hsum : (∑ v ∈ W, a.account i v) ≤ a.U i C :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v hv _ => a.account_nonnegative h.1 (mem_filter.mp hv).1
      have hW : (W.card : ℝ) ≤ (a.kids i C).card := by exact_mod_cast card_filter_le _ _
      rw [sum_add_distrib,show (∑ v ∈ W, 2*a.account i v) = 2*∑ v ∈ W, a.account i v from (mul_sum ..).symm,
        sum_const,nsmul_eq_mul]
      linarith only [hsum,hW]
    · intro v hv
      have hh := a.blocks_total_incidence h.1 hp (mem_filter.mp (mem_filter.mp hv).1).1
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun B _ _ => G.mass_nonneg hx (G.cut (a.rest i) B))).trans hh
  have hI : G.internal T.labels (T.blocks.biUnion id) = T.labels := filter_eq_self.mpr fun e he => by
    obtain ⟨B,hB,D,hD,_,hL,hR⟩ := hTOK.2.2 e he
    exact ⟨mem_biUnion.mpr ⟨B,hB,hL⟩,mem_biUnion.mpr ⟨D,hD,hR⟩⟩
  have hZ : G.cut T.labels (T.blocks.biUnion id) = ∅ := (G.cut_eq_empty_iff _ _).mpr fun e he => by
    obtain ⟨B,hB,D,hD,_,hL,hR⟩ := hTOK.2.2 e he
    exact iff_of_true (mem_biUnion.mpr ⟨B,hB,hL⟩) (mem_biUnion.mpr ⟨D,hD,hR⟩)
  have hL := G.sum_cut_blocks T.blocks T.labels hTOK.2.1 hTOK.2.2 T.blocks Subset.rfl a.x
  rw [hI,hZ] at hL
  have hpart : (∑ B ∈ T.blocks, (G.mass a.x (G.cut T.labels B) + G.mass a.x (G.cut (a.rest i \ T.labels) B))) =
      ∑ B ∈ T.blocks, f B := sum_congr rfl fun B _ => mass_cut_split a.x (terminalAt_labels_subset a hT) B
  rw [sum_add_distrib] at hpart
  have hP := sum_le_sum fun B hB => a.terminal_penalty_per_block h hT hB
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hP
  have hpb := mul_le_mul_of_nonneg_right hcount (large_budget_b_nonnegative (C ∈ t.saving i))
  simp only [mass,Finset.sum_empty,add_zero] at hL
  change (∑ B ∈ T.blocks, G.mass a.x (G.cut T.labels B)) = 2*L at hL
  unfold terminalError
  change _ ≤ 2*b*(a.kids i C).card + 2*a.U i C + 2*((a.kids i C).card-L)
  change (∑ B ∈ T.blocks, G.evalPenalty (T.penalty B) a.x) ≤
    (T.blocks.card : ℝ)*b + ∑ B ∈ T.blocks, G.mass a.x (G.cut (a.rest i \ T.labels) B) at hP
  change (T.blocks.card : ℝ)*b ≤ 2*(a.kids i C).card*b at hpb
  linarith only [hL,hpart,hP,hpb,hf]

theorem terminal_expected_card {t : Trace G} {i : ℕ} {C : Shore G} {T : Terminal G}
    (h : a.ready t i) (hC : a.large i C) (hT : a.terminalAt t i C T) (w : Mix (Edges G))
    (hM : G.mass a.x T.labels - (∑ B ∈ T.blocks, G.evalPenalty (T.penalty B) a.x) -
      5*(∑ B ∈ T.blocks, max 0 (G.mass a.x (G.cut T.labels B) - T.demand B))/2 ≤ mean w (fun H => H.card)) :
    ((a.kids i C).card : ℝ) - 271*(penaltyBound periodB (C ∉ t.saving i)*(a.kids i C).card+a.F i C) ≤
      mean w (fun H => H.card) := by
  have hR := a.terminal_full_budget h hT
  have hP := a.terminal_overload_bound h hC hT
  have hL := a.candidate_mass_lower h hC
  rw [← hT.2.1] at hL
  have hU := a.merger_F_lower h.1 hC.1
  have hb : 0 ≤ penaltyBound periodB (C ∉ t.saving i) * ((a.kids i C).card : ℝ) :=
    mul_nonneg (large_budget_b_nonnegative (C ∈ t.saving i)) (Nat.cast_nonneg _)
  unfold terminalError at hP hL hR
  linarith only [hR,hP,hL,hU,hb,hM]

end WeightedECSS.Graph.Climb
