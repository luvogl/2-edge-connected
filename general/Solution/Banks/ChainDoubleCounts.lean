module

public import Solution.Banks.ChainTriplePlan
import all Solution.Banks.ChainTriplePlan
import all Solution.Banks.PathPurchaseData
import all Solution.Banks.ChainCertificate
import all Solution.Banks.ResidualBudget
import all Solution.Banks.BankScope
import all Solution.Banks.BankWeights
import all Solution.Banks.PathConnectors
import all Solution.Banks.QuotientEncoding
import all Solution.Banks.BankLeaders
import all Solution.Banks.ComplementaryLabels
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import Solution.Banks.QuotientConnectivity
import Solution.Banks.ScopedCertificate
import Solution.Graph.Connectivity
import Solution.Graph.PathComponents
import Mathlib.Tactic

/-! Charge the doubled end banks to the chains, and the high-slack banks to the slack budget. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private def ChainPurchaseInput.nontrivialParts (c : ChainPurchaseInput) : Finset (Shore c.p.Q) :=
  (c.p.Q.components c.banks).filter fun A => (c.p.Q.componentEdges c.banks A).Nonempty

private theorem ChainPurchaseInput.nontrivial_parts_count (c : ChainPurchaseInput) :
    c.nontrivialParts.card ≤ (c.p.G.bankChildren (workingChains c.p c.J) c.p.C).card := by
  let p := c.p
  let G := p.G
  let Q := p.Q
  let B := c.banks
  let T := c.nontrivialParts
  let J := c.J
  have hSupp : B ⊆ Q.internal univ p.roots :=
    fun e he => mem_filter.mpr ⟨mem_univ _,p.candidate_ends (p.data.leader_candidate (c.banks_leaders he))⟩
  have hRoots (D : Shore Q) (hD : D ∈ T) : D ⊆ p.roots := by
    obtain ⟨hDC,hN⟩ := mem_filter.mp hD
    obtain ⟨e,he⟩ := hN
    obtain ⟨he,hL⟩ := Q.mem_componentEdges.mp he
    have hRoot := (mem_filter.mp (hSupp he)).2.1
    have hh := Q.component_eq_of_mem hDC hL
    exact hh ▸ Q.supported_component_subset hSupp hRoot
  let rep (x : {D // D ∈ T}) : V Q :=
    x.val.min' (Q.components_nonempty B (mem_filter.mp x.property).1)
  have hRep (x : {D // D ∈ T}) : rep x ∈ x.val := min'_mem _ _
  let target (x : {D // D ∈ T}) : Shore G := G.component (p.F ∪ J) (rep x)
  have hIn (x : {D // D ∈ T}) :
      target x ∈ G.bankChildren (p.F ∪ J) p.C := by
    have hh := p.root_child (hRoots x.val x.property (hRep x))
    have hMem : rep x ∈ G.component p.F (rep x) := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
    have hC : rep x ∈ p.C := (mem_filter.mp hh).2 hMem
    have hJ : p.F ∪ J ⊆ p.F ∪ p.X := union_subset_union Subset.rfl c.chains.connectors_candidates
    exact mem_filter.mpr ⟨(G.mem_components_iff _ _).mpr ⟨rep x,rfl⟩,
      G.component_subset_of_mem hJ p.scope_component hC⟩
  have hInj : Function.Injective target := by
    intro x y he
    have hEq : Q.joined J (rep x) (rep y) := by
      have hh := (G.component_eq_iff _ _ _).mp he
      have hj := (G.componentGraph_joined p.F J (rep x) (rep y)).mpr hh
      have hx := p.root_fixed (hRoots x.val x.property (hRep x))
      have hy := p.root_fixed (hRoots y.val y.property (hRep y))
      rw [hx,hy] at hj
      exact hj
    have hGraph : Q.simpleMask J = Q.simpleMask B := c.chains.connector_graph
    have hj : Q.joined B (rep x) (rep y) := by rw [← Q.simpleMask_joined,← hGraph,Q.simpleMask_joined]; exact hEq
    apply Subtype.ext
    have hX := Q.component_eq_of_mem (mem_filter.mp x.property).1 (hRep x)
    have hY := Q.component_eq_of_mem (mem_filter.mp y.property).1 (hRep y)
    exact hX.symm.trans (((Q.component_eq_iff _ _ _).mpr hj).trans hY)
  have hCount : T.attach.card ≤ (G.bankChildren (p.F ∪ J) p.C).card :=
    card_le_card_of_injOn target (fun x _ => hIn x) hInj.injOn
  rw [card_attach] at hCount
  have hAB : workingChains p J ⊆ p.F ∪ J := union_subset_union sdiff_subset Subset.rfl
  exact hCount.trans (p.scoped_count_antitone hAB (union_subset_union Subset.rfl c.chains.connectors_candidates))

private theorem ChainPurchaseInput.end_banks_count (c : ChainPurchaseInput) :
    c.endBanks.card ≤ 2*(c.p.G.bankChildren (workingChains c.p c.J) c.p.C).card := by
  let Q := c.p.Q
  let B := c.banks
  let T := c.nontrivialParts
  let fibre (D : Shore Q) := c.endBanks.filter fun e => (Q.ends e).1 ∈ D
  have hCover : c.endBanks ⊆ T.biUnion fibre := by
    intro e he
    let D := Q.component B (Q.ends e).1
    have hD : D ∈ Q.components B := (Q.mem_components_iff _ _).mpr ⟨_,rfl⟩
    have hL : (Q.ends e).1 ∈ D := (Q.mem_component_iff _ _ _).mpr (Q.joined_refl _ _)
    have heB := (mem_filter.mp he).1
    refine mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨hD,⟨e,Q.mem_componentEdges.mpr ⟨heB,hL⟩⟩⟩,
      mem_filter.mpr ⟨he,hL⟩⟩
  have hPer (D : Shore Q) (hD : D ∈ T) : (fibre D).card ≤ 2 := by
    obtain ⟨hDC,hN⟩ := mem_filter.mp hD
    let leaf (e : E Q) := if Q.degree B (Q.ends e).1 ≤ 1 then (Q.ends e).1 else (Q.ends e).2
    have hMaps (e : E Q) (he : e ∈ fibre D) :
        leaf e ∈ D.filter (fun v => Q.degree B v = 1) ∧ e ∈ Q.cut B {leaf e} := by
      obtain ⟨he,hL⟩ := mem_filter.mp he
      obtain ⟨he,hDeg⟩ := mem_filter.mp he
      change Q.degree B (Q.ends e).1 ≤ 1 ∨ Q.degree B (Q.ends e).2 ≤ 1 at hDeg
      have hR := (Q.componentEnds hDC he).mp hL
      have hPair :
          e ∈ Q.cut B {(Q.ends e).1} ∧ e ∈ Q.cut B {(Q.ends e).2} :=
        Q.forest_label_cuts_ends c.chains.paths.1 he
      by_cases h : Q.degree B (Q.ends e).1 ≤ 1
      · have hPos : 0 < Q.degree B (Q.ends e).1 := card_pos.mpr ⟨e,hPair.1⟩
        simp only [leaf,h,ite_true]
        exact ⟨mem_filter.mpr ⟨hL,by omega⟩,hPair.1⟩
      · have hPos : 0 < Q.degree B (Q.ends e).2 := card_pos.mpr ⟨e,hPair.2⟩
        have hLow := hDeg.resolve_left h
        simp only [leaf,h,ite_false]
        exact ⟨mem_filter.mpr ⟨hR,by omega⟩,hPair.2⟩
    have hInj : Set.InjOn leaf (fibre D : Set (E Q)) := by
      intro e he f hf h
      have hk := (mem_filter.mp (hMaps e he).1).2
      change (Q.cut B {leaf e}).card = 1 at hk
      have hC := (hMaps e he).2
      have hF : f ∈ Q.cut B {leaf e} := h.symm ▸ (hMaps f hf).2
      exact (card_le_one_iff.mp hk.le) hC hF
    calc
      _ ≤ (D.filter (fun v => Q.degree B v = 1)).card :=
        card_le_card_of_injOn leaf (fun e he => (hMaps e he).1) hInj
      _ = 2 := Q.component_degree_one_count c.chains.paths hDC hN
  calc
    _ ≤ (T.biUnion fibre).card := card_le_card hCover
    _ ≤ 2*T.card := by
      simpa only [Nat.mul_comm] using card_biUnion_le_card_mul T fibre 2 hPer
    _ ≤ _ := Nat.mul_le_mul_left _ c.nontrivial_parts_count

private theorem ChainPurchaseInput.high_banks_bound (c : ChainPurchaseInput) (hr : 0 < c.p.data.input.ratio) :
    (c.highBanks.card : ℝ) ≤ 2*c.p.totalSlack/(c.p.data.input.ratio : ℝ) := by
  let p := c.p
  let Q := p.Q
  let r : ℝ := p.data.input.ratio
  let Z := univ.filter fun v : V Q => r < p.slack v
  have hr' : 0 < r := by
    change (0 : ℝ) < (c.p.data.input.ratio : ℝ)
    exact_mod_cast hr
  have hSub : c.highBanks ⊆ Z.biUnion (fun v => Q.cut c.banks {v}) := by
    intro e he
    obtain ⟨he,h⟩ := mem_filter.mp he
    have hBoth := Q.forest_label_cuts_ends c.chains.paths.1 he
    rcases h with h | h
    · exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,h⟩,hBoth.1⟩
    · exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,h⟩,hBoth.2⟩
  have hCard : c.highBanks.card ≤ 2*Z.card :=
    (card_le_card hSub).trans (by
      simpa only [Nat.mul_comm] using card_biUnion_le_card_mul Z
        (fun v => Q.cut c.banks {v}) 2 (fun v _ => c.chains.paths.2 v))
  have hCount : (c.highBanks.card : ℝ) ≤ 2*Z.card := by exact_mod_cast hCard
  have hSlack : (Z.card : ℝ)*r ≤ p.totalSlack := by
    have h1 := sum_le_sum (s := Z) (f := fun _ => r) (g := p.slack) fun v hv =>
      le_of_lt (mem_filter.mp hv).2
    rw [sum_const,nsmul_eq_mul] at h1
    have h2 := sum_le_sum_of_subset_of_nonneg (f := p.slack) (subset_univ Z) (fun v _ _ => p.slack_nonneg v)
    rw [p.sum_slack] at h2
    exact h1.trans h2
  change _ ≤ 2*p.totalSlack/r
  apply (le_div_iff₀ hr').mpr
  exact (mul_le_mul_of_nonneg_right hCount hr'.le).trans (by nlinarith only [hSlack])

end WeightedECSS.Bank
