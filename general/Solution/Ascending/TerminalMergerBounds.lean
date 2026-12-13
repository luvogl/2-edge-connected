module

public import Solution.Ascending.TerminalIncidence
import all Solution.Terminal.Histories
import Solution.Ascending.SmallDeferralBudget
import Solution.Ascending.LocalCrossings
import Solution.Graph.Connectivity
import Solution.Graph.ComponentEdges
import Solution.Parameters
import Solution.Relaxation.IntegralPoints
import Mathlib.Tactic

/-! Sum the incidence and penalty accounts before calling terminal matching at a large merger. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

@[expose] def eligibleKids (i : ℕ) (C : Shore G) : Finset (Shore G) := (a.kids i C).filter (a.eligibleChild i)

@[expose] def terminalError (i : ℕ) (C : Shore G) (save : Prop) : ℝ :=
  2 * penaltyBound periodB (¬ save) * (a.kids i C).card + 2 * a.U i C

theorem sum_eligible_account {i : ℕ} {C : Shore G} (ha : a.valid) (save : Prop) :
    (∑ v ∈ a.eligibleKids i C, (2 * penaltyBound periodB (¬ save) + 2 * a.account i v)) ≤
      a.terminalError i C save := by
  let W := a.eligibleKids i C
  let b := penaltyBound periodB (¬ save)
  have hU : (∑ v ∈ W, a.account i v) ≤ a.U i C :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v hv _ => a.account_nonnegative ha (mem_filter.mp hv).1
  have hcnt : (W.card : ℝ) ≤ (a.kids i C).card := by exact_mod_cast card_filter_le _ _
  change (∑ v ∈ W, (2*b+2*a.account i v)) ≤ 2*b*(a.kids i C).card+2*a.U i C
  have he : (∑ v ∈ W, 2*a.account i v) = 2*∑ v ∈ W, a.account i v := (mul_sum ..).symm
  rw [sum_add_distrib,he,sum_const,nsmul_eq_mul]
  have hn := mul_le_mul_of_nonneg_left hcnt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (large_budget_b_nonnegative save))
  change (2*b)*(W.card : ℝ) ≤ 2*b*(a.kids i C).card at hn
  linarith only [hn,hU]

theorem external_subset_pending (i : ℕ) (C : Shore G) : a.external i C ⊆ a.rest i := by
  intro e he
  have hn := (mem_filter.mp (mem_filter.mp he).1).1
  rw [a.band_eq_rest_diff] at hn
  exact (mem_sdiff.mp hn).1

theorem missing_candidate_mass {t : Trace G} {i : ℕ} {C : Shore G} (h : a.ready t i) (hC : a.large i C) :
    G.mass a.x (a.external i C \ a.candidates i (t.entry i) C) ≤
      84*a.F i C + a.terminalError i C (C ∈ t.saving i) := by
  let A := t.entry i
  let X := a.external i C
  let K := a.kids i C
  let W := a.eligibleKids i C
  let I := K.filter fun v => ¬ a.eligibleChild i v
  let sites := (a.candidateBlocks i A C).biUnion id
  let it (v : Shore G) := G.cut X v
  let nt (v : Shore G) := (a.nonterminalBlocks i A v).biUnion (G.cut X)
  have hp := h.2.2.2.2.2.1
  have hx (e : E G) : 0 ≤ a.x e := (h.1.1.2.2.2.1.1.1 e).1
  have cover : X \ a.candidates i A C ⊆ I.biUnion it ∪ W.biUnion nt := by
    intro e he
    obtain ⟨heX,heNot⟩ := mem_sdiff.mp he
    obtain ⟨_,hleft,hright⟩ := mem_filter.mp (mem_filter.mp heX).1
    have hn := a.external_crosses_old hp heX
    have hnot : ¬ ((G.ends e).1 ∈ sites ∧ (G.ends e).2 ∈ sites) :=
      fun hs => heNot (mem_filter.mpr ⟨heX,hs⟩)
    have charge (u w : V G) (hu : u ∈ C) (hsite : u ∉ sites) (hJ : ¬ G.joined A u w)
        (hends : ∀ B : Shore G, u ∈ B → w ∉ B → ¬ ((G.ends e).1 ∈ B ↔ (G.ends e).2 ∈ B)) :
        e ∈ I.biUnion it ∪ W.biUnion nt := by
      have hu' : u ∈ (a.kids i C).biUnion id := by rw [a.kids_biUnion h.1 i C hC.1]; exact hu
      obtain ⟨v,hv,huv⟩ := mem_biUnion.mp hu'
      have hv' := (mem_filter.mp hv).1
      have hvA : v ∈ G.components A := hp.2.2.symm ▸ hv'
      have hwv : w ∉ v := by
        intro hw
        exact hJ (G.joined_mono (fun f hf => (G.mem_componentEdges.mp hf).1)
          (G.joined_componentEdges_of_mem hvA huv hw))
      by_cases helig : a.eligibleChild i v
      · have hub : u ∈ (a.blocks i A v).biUnion id := by rw [a.blocks_cover hp hv']; exact huv
        obtain ⟨B,hB,huB⟩ := mem_biUnion.mp hub
        have hBT : B ∉ a.terminals i A v := fun hTerm =>
          hsite (mem_biUnion.mpr ⟨B,mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨hv,helig⟩,hTerm⟩,huB⟩)
        have heB := (G.mem_cut_iff _ _ _).mpr ⟨heX,hends B huB (fun hw => hwv ((mem_filter.mp hB).2 hw))⟩
        exact mem_union_right _ (mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨hv,helig⟩,
          mem_biUnion.mpr ⟨B,mem_sdiff.mpr ⟨hB,hBT⟩,heB⟩⟩)
      · exact mem_union_left _ (mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨hv,helig⟩,
          (G.mem_cut_iff _ _ _).mpr ⟨heX,hends v huv hwv⟩⟩)
    by_cases hL : (G.ends e).1 ∈ sites
    · exact charge _ _ hright (fun hh => hnot ⟨hL,hh⟩) (fun hh => hn (G.joined_symm hh)) (fun _ hu hw hh => hw (hh.mpr hu))
    · exact charge _ _ hleft hL hn (fun _ hu hw hh => hw (hh.mp hu))
  have hi : G.mass a.x (I.biUnion it) ≤ 84*a.F i C :=
    (G.mass_biUnion_le hx I it).trans (a.ineligible_child_incidence h.1 h.2.2.1 hC)
  have hw : G.mass a.x (W.biUnion nt) ≤ a.terminalError i C (C ∈ t.saving i) := by
    apply (G.mass_biUnion_le hx W nt).trans
    apply (sum_le_sum (g := fun v => 2 * penaltyBound periodB (C ∉ t.saving i) + 2 * a.account i v) ?_).trans
      (a.sum_eligible_account h.1 (C ∈ t.saving i))
    intro v hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    exact (G.mass_biUnion_le hx _ _).trans
      (a.eligible_child_terminal_bounds h hC hv he X (a.external_subset_pending i C)).1
  exact (sum_le_sum_of_subset_of_nonneg cover (fun e _ _ => hx e)).trans
    ((G.mass_union_le hx _ _).trans (add_le_add hi hw))

theorem candidate_mass_lower {t : Trace G} {i : ℕ} {C : Shore G} (h : a.ready t i) (hC : a.large i C) :
    ((a.kids i C).card : ℝ) - 86*a.F i C - a.terminalError i C (C ∈ t.saving i) ≤
      G.mass a.x (a.candidates i (t.entry i) C) := by
  have hm := a.large_exterior_lower h hC
  have hf := a.merger_F_lower h.1 hC.1
  have hu := a.total_account_nonnegative h.1 i C
  have hc : a.account (i+1) C + 1 ≤ a.F i C := by
    have hr : (0 : ℝ) < rho := Rat.cast_pos.mpr rho_pos
    have hdiv := div_nonneg hu hr.le
    unfold F
    linarith only [hdiv]
  have hs := sum_sdiff (f := a.x) (filter_subset _ _ : a.candidates i (t.entry i) C ⊆ a.external i C)
  have hl := a.missing_candidate_mass h hC
  change G.mass a.x (a.external i C \ a.candidates i (t.entry i) C) +
    G.mass a.x (a.candidates i (t.entry i) C) = G.mass a.x (a.external i C) at hs
  linarith only [hm,hs,hl,hf,hu,hc]

theorem terminals_pairwise_disjoint {i : ℕ} {A : Edges G} {C : Shore G} (hp : a.prefixOK i A) :
    (↑(a.eligibleKids i C) : Set (Shore G)).PairwiseDisjoint (a.terminals i A) := by
  intro v hv w hw hne
  apply disjoint_left.mpr
  intro B hB hBw
  have hvA : v ∈ G.components A := hp.2.2.symm ▸ (mem_filter.mp (mem_filter.mp hv).1).1
  have hwA : w ∈ G.components A := hp.2.2.symm ▸ (mem_filter.mp (mem_filter.mp hw).1).1
  obtain ⟨u,hu⟩ := G.components_nonempty _ (mem_filter.mp (mem_filter.mp hB).1).1
  exact disjoint_left.mp (G.components_disjoint _ v hvA w hwA hne)
    ((mem_filter.mp (mem_filter.mp hB).1).2 hu) ((mem_filter.mp (mem_filter.mp hBw).1).2 hu)

theorem terminal_overload_bound {t : Trace G} {i : ℕ} {C : Shore G} {T : Terminal G}
    (h : a.ready t i) (hC : a.large i C) (hT : a.terminalAt t i C T) :
    (∑ B ∈ T.blocks, max 0 (G.mass a.x (G.cut T.labels B) - T.demand B)) ≤ a.terminalError i C (C ∈ t.saving i) := by
  let A := t.entry i
  have hp := h.2.2.2.2.2.1
  have hd : (∑ B ∈ T.blocks, max 0 (G.mass a.x (G.cut T.labels B) - T.demand B)) =
      ∑ B ∈ T.blocks, max 0 (G.mass a.x (G.cut T.labels B) - terminalDemandAt A B) := by
    exact sum_congr rfl fun B hB => by rw [a.terminalAt_demand_eq hT hB]
  rw [hd,hT.1]
  change (∑ B ∈ (a.eligibleKids i C).biUnion (a.terminals i A), _) ≤ _
  rw [sum_biUnion (a.terminals_pairwise_disjoint hp)]
  apply (sum_le_sum (g := fun v => 2 * penaltyBound periodB (C ∉ t.saving i) + 2 * a.account i v) ?_).trans
    (a.sum_eligible_account h.1 (C ∈ t.saving i))
  intro v hv
  obtain ⟨hv,he⟩ := mem_filter.mp hv
  exact (a.eligible_child_terminal_bounds h hC hv he T.labels (terminalAt_labels_subset a hT)).2

end WeightedECSS.Graph.Climb
