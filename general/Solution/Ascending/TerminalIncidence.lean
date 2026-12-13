module

public import Solution.Ascending.LargeAccounts
public import Solution.Terminal.Histories
import Solution.Ascending.SmallFresh
import Solution.Ascending.SmallDeferralBudget
import Solution.Graph.Connectivity
import Solution.Parameters
import Solution.Relaxation.IntegralPoints
import Mathlib.Tactic

/-! Account for the terminal, nonterminal, and excluded incidences of a child. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

@[expose] def terminalDemandAt (A : Edges G) (B : Shore G) : ℕ := if G.cut A B = ∅ then 2 else 1

theorem terminalAt_demand_eq {t : Trace G} {i : ℕ} {C : Shore G} {T : Terminal G}
    (hT : a.terminalAt t i C T) {B : Shore G} (hB : B ∈ T.blocks) : T.demand B = terminalDemandAt (t.entry i) B := by
  have h := hT.2.2.2 B hB
  unfold terminalDemandAt
  by_cases he : G.cut (t.entry i) B = ∅ <;> simp only [he,ite_true,ite_false] at h ⊢ <;> exact h.1

theorem terminalDemand_sum {i : ℕ} {A : Edges G} {v : Shore G} (hp : a.prefixOK i A)
    (hv : v ∈ a.parts i) (hPath : a.onPaths i A v ∅) :
    (∑ B ∈ a.terminals i A v, terminalDemandAt A B) = 2 ∧ (a.terminals i A v).card ≤ 2 := by
  rcases a.working_terminals_of_path hp hv hPath with ⟨h,hcut⟩ | ⟨h,hcard⟩
  · simp [h,terminalDemandAt,hcut]
  · have hcut (B : Shore G) (hB : B ∈ a.leaves i A v) : G.cut A B ≠ ∅ := by
      have h := (mem_filter.mp hB).2
      intro he
      rw [he,card_empty] at h
      contradiction
    rw [h]
    refine ⟨?_,hcard.le⟩
    rw [show (∑ B ∈ a.leaves i A v, terminalDemandAt A B) = (∑ _ ∈ a.leaves i A v, 1) from
      sum_congr rfl fun B hB => by simp [terminalDemandAt,hcut B hB]]
    simp [hcard]

theorem part_cut_pending {i : ℕ} {v : Shore G} (hv : v ∈ a.parts i) :
    G.cut (a.rest i) v = G.cut univ v := by
  have hvC : v ∈ G.components (univ \ a.rest i) := hv
  have hflat := component_flat (subset_refl (univ \ a.rest i)) hvC
  ext e
  simp only [mem_cut_iff,mem_univ,true_and]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  by_contra hn
  have hf := (G.mem_cut_iff _ _ _).mpr ⟨mem_sdiff.mpr ⟨mem_univ e,hn⟩,h⟩
  rw [hflat] at hf
  exact notMem_empty e hf

theorem terminal_rest_lower {t : Trace G} {i : ℕ} {C v B : Shore G} (h : a.ready t i)
    (hC : a.large i C) (hv : v ∈ a.kids i C) (he : a.eligibleChild i v) (hB : B ∈ a.terminals i (t.entry i) v) :
    (terminalDemandAt (t.entry i) B : ℝ) - penaltyBound periodB (C ∉ t.saving i) ≤ G.mass a.x (G.cut (a.rest i) B) := by
  let A := t.entry i
  let b := penaltyBound periodB (C ∉ t.saving i)
  have hp := h.2.2.2.2.2.1
  have hv' := (mem_filter.mp hv).1
  have hj : age t i ≤ periodB := age_le_period h.2.2.2.1.1 i
  have hpaths := a.eligible_onPaths h.1 hp hj (fun C hC S hS hcross => by
    obtain ⟨P,_,hP⟩ := h.2.2.2.2.2.2.1 C hC S hS hcross
    exact ⟨P,trivial,hP⟩) hv' he
  rcases a.working_terminals_of_path hp hv' hpaths with ⟨hpoint,hcut⟩ | ⟨hterm,_⟩
  · have hmem : B ∈ a.terminals i A v := hB
    rw [hpoint,mem_singleton] at hmem
    subst B
    have hk : 2 ≤ (a.kids i C).card := by have := hC.2; norm_num [largeL] at this; omega
    have hproper := a.kid_proper i C hk v hv
    have hrest := h.1.1.2.2.2.1.1.2 v hproper
    rw [← a.part_cut_pending hv'] at hrest
    change (terminalDemandAt A v : ℝ) - b ≤ _
    unfold terminalDemandAt
    rw [ite_eq_left hcut,Nat.cast_ofNat]
    linarith only [hrest,large_budget_b_nonnegative (C ∈ t.saving i)]
  · have hleaf : B ∈ a.leaves i A v := hterm ▸ hB
    have hnonempty : G.cut A B ≠ ∅ := by
      have hcard := (mem_filter.mp hleaf).2
      intro hzero
      rw [hzero,card_empty] at hcard
      contradiction
    change (terminalDemandAt A B : ℝ) - b ≤ _
    rw [terminalDemandAt,ite_eq_right hnonempty,Nat.cast_one]
    exact a.leaf_unprocessed_of_bound h.1 hp h.2.2.2.2.2.2.1 hv' hleaf (a.terminal_incoming_penalty h hv he)

theorem eligible_child_terminal_bounds {t : Trace G} {i : ℕ} {C v : Shore G} (h : a.ready t i)
    (hC : a.large i C) (hv : v ∈ a.kids i C) (he : a.eligibleChild i v) (Y : Edges G) (hY : Y ⊆ a.rest i) :
    let b := penaltyBound periodB (C ∉ t.saving i)
    let A := t.entry i
    (∑ B ∈ a.blocks i A v \ a.terminals i A v, G.mass a.x (G.cut Y B)) ≤ 2*b + 2*a.account i v ∧
    (∑ B ∈ a.terminals i A v, max 0 (G.mass a.x (G.cut Y B) - terminalDemandAt A B)) ≤ 2*b + 2*a.account i v := by
  let b := penaltyBound periodB (C ∉ t.saving i)
  let A := t.entry i
  let term := a.terminals i A v
  let blocks := a.blocks i A v
  let restMass (B : Shore G) := G.mass a.x (G.cut (a.rest i) B)
  have hp := h.2.2.2.2.2.1
  have hv' := (mem_filter.mp hv).1
  have hj : age t i ≤ periodB := age_le_period h.2.2.2.1.1 i
  have hs : term ⊆ blocks := filter_subset _ _
  have hpaths := a.eligible_onPaths h.1 hp hj (fun C hC S hS hcross => by
    obtain ⟨P,_,hP⟩ := h.2.2.2.2.2.2.1 C hC S hS hcross
    exact ⟨P,trivial,hP⟩) hv' he
  obtain ⟨hd,hcnt⟩ := a.terminalDemand_sum hp hv' hpaths
  have hd' : ∑ B ∈ term, (terminalDemandAt A B : ℝ) = 2 := by exact_mod_cast hd
  have hterm (B : Shore G) (hB : B ∈ term) : (terminalDemandAt A B : ℝ) - b ≤ restMass B :=
    a.terminal_rest_lower h hC hv he hB
  have hbc : (term.card : ℝ)*b ≤ 2*b := mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt)
    (large_budget_b_nonnegative (C ∈ t.saving i))
  have hrest : (∑ B ∈ blocks, restMass B) ≤ 2 + 2 * a.account i v := a.blocks_total_incidence h.1 hp hv'
  have hYT (B : Shore G) : G.mass a.x (G.cut Y B) ≤ restMass B :=
    sum_le_sum_of_subset_of_nonneg (G.cut_mono hY B) (fun e _ _ => (h.1.1.2.2.2.1.1.1 e).1)
  constructor
  · apply (sum_le_sum fun B _ => hYT B).trans
    exact a.nonterminal_incidence h.1 hp h.2.2.2.2.2.2.1 hv' (a.terminal_incoming_penalty h hv he)
      (large_budget_b_nonnegative (C ∈ t.saving i))
      ((penalty_le_maximal le_rfl _).trans (maximal_penalty_small.trans (by norm_num)))
  · have hm (B : Shore G) (hB : B ∈ term) :
        max 0 (G.mass a.x (G.cut Y B) - terminalDemandAt A B) ≤ restMass B - terminalDemandAt A B + b :=
      max_le (by linarith only [hterm B hB]) (by linarith only [hYT B,large_budget_b_nonnegative (C ∈ t.saving i)])
    apply (sum_le_sum hm).trans
    have ht : ∑ B ∈ term, restMass B ≤ ∑ B ∈ blocks, restMass B :=
      sum_le_sum_of_subset_of_nonneg hs (fun B _ _ => G.mass_nonneg (fun e => (h.1.1.2.2.2.1.1.1 e).1) _)
    rw [sum_add_distrib,sum_sub_distrib,hd',sum_const,nsmul_eq_mul]
    linarith only [hrest,ht,hbc]

end WeightedECSS.Graph.Climb
