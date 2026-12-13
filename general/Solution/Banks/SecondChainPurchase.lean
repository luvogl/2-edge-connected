module

public import Solution.Banks.ChainOutcome
public import Solution.Banks.ChainDoubleCounts
import all Solution.Banks.ChainOutcome
import all Solution.Banks.ChainRouteProtection
import all Solution.Banks.ChainTriplePlan
import all Solution.Banks.ChainDoubleCounts
import all Solution.Banks.PathPurchaseData
import all Solution.Banks.ChainCertificate
import all Solution.Banks.ResidualBudget
import all Solution.Banks.Doubling
import all Solution.Banks.PathConnectors
import all Solution.Banks.ChildRoutes
import all Solution.Banks.OptionSemantics
import all Solution.Banks.BankWeights
import all Solution.Banks.BankLeaders
import all Solution.Banks.QuotientEncoding
import all Solution.Banks.ComplementaryLabels
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import Solution.Graph.Connectivity
import Solution.Graph.ForestPaths
import Mathlib.Tactic

/-! Double all spanned banks, end banks, and banks incident to a high-slack child. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private structure ChainCertificateResult (c : ChainPurchaseInput) where
  bought : Edges c.p.G
  exterior : bought ⊆ c.p.G.componentCandidates (scopedChains c.p c.J) c.p.X
  cost : bought.card ≤ 4*(c.p.G.bankChildren (workingChains c.p c.J) c.p.C).card
  absorbed : ∀ e ∈ c.p.G.componentCandidates (scopedChains c.p c.J) c.p.X \ bought,
    c.p.G.protectedLabel ((c.p.F ∪ c.J) ∪ bought) e

private structure ChainResult (c : ChainPurchaseInput) (H : Edges c.p.G) : Prop where
  candidates : H ⊆ c.p.X
  connects : ∀ u ∈ c.p.C, ∀ v ∈ c.p.C, c.p.G.joined (c.p.F ∪ H) u v
  chains : c.p.G.bankChains c.p.F c.p.X H c.J c.p.U
  deferrals : ∀ e ∈ c.p.G.localDeferrals c.p.F c.p.X H, ∃ j ∈ c.J,
    H.filter (c.p.G.sameLocalBank c.p.F e) = {j} ∧
    ∀ D ∈ c.p.children, e ∈ c.p.G.cut c.p.X D →
      D ∈ c.p.U ∧ c.p.G.childSlack c.p.x D ≤ c.p.data.input.ratio

private theorem ChainCertificateResult.subset_candidates {c : ChainPurchaseInput} (b : ChainCertificateResult c) :
    b.bought ⊆ c.p.X :=
  b.exterior.trans (filter_subset _ _)

private theorem ChainCertificateResult.lift_protection {c : ChainPurchaseInput} (b : ChainCertificateResult c)
    {H : Edges c.p.G} (hJ : c.J ⊆ H) (hB : b.bought ⊆ H) :
    ∀ e ∈ c.p.G.componentCandidates (scopedChains c.p c.J) c.p.X \ H, c.p.G.protectedLabel (c.p.F ∪ H) e := by
  intro e he
  obtain ⟨he,hNo⟩ := mem_sdiff.mp he
  exact c.p.G.robust_mono (union_subset (union_subset_union Subset.rfl hJ) (hB.trans subset_union_right))
    (b.absorbed e (mem_sdiff.mpr ⟨he,fun h => hNo (hB h)⟩))

private def ChainPurchaseInput.secondPurchase (c : ChainPurchaseInput) (b : ChainCertificateResult c) : Edges c.p.G :=
  (c.J ∪ c.p.data.doubleBanks c.secondDoubles) ∪ b.bought

private theorem ChainPurchaseInput.second_budget (c : ChainPurchaseInput) (b : ChainCertificateResult c)
    (hr : 0 < c.p.data.input.ratio) :
    (c.secondPurchase b).card ≤ (c.p.children.card : ℝ) + 18*c.centers.card +
      6*(c.p.G.bankChildren (workingChains c.p c.J) c.p.C).card +
      2*c.p.totalSlack/(c.p.data.input.ratio : ℝ) := by
  have hOne := c.chains.augmented_double_cost c.secondDoubles_subset
  have hSub : (c.secondPurchase b).card ≤ c.banks.card + c.secondDoubles.card + b.bought.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right hOne _)
  have hNat : (c.secondPurchase b).card ≤ c.p.children.card + 6*c.centers.card +
      6*(c.p.G.bankChildren (workingChains c.p c.J) c.p.C).card + c.highBanks.card := by
    have hc := c.intrachain_card_banks
    have hd := card_union_le (c.spanDoubles ∪ c.endBanks) c.highBanks
    have he := card_union_le c.spanDoubles c.endBanks
    have hf := c.spanDoubles_count
    have hg := c.end_banks_count
    have hh := b.cost
    change c.secondDoubles.card ≤ _ at hd
    omega
  have hReal : ((c.secondPurchase b).card : ℝ) ≤ (c.p.children.card : ℝ) + 6*c.centers.card +
      6*(c.p.G.bankChildren (workingChains c.p c.J) c.p.C).card + c.highBanks.card := by exact_mod_cast hNat
  have hp := c.high_banks_bound hr
  linarith only [hReal,hp,Nat.cast_nonneg (α := ℝ) c.centers.card]

private theorem ChainPurchaseInput.long_label_absorbed (c : ChainPurchaseInput) (b : ChainCertificateResult c)
    {e : E c.p.G} (he : e ∈ c.intrachain) (hLong : c.lo e+1 < c.hi e) :
    c.p.G.protectedLabel (c.p.F ∪ c.secondPurchase b) e := by
  let G := c.p.G
  apply c.route_absorbed he
  intro f hf u hu v hv
  have hX := (mem_filter.mp he).1
  have hJ := (mem_filter.mp he).2
  have hP := (c.p.Q.bank_path_route_iff c.chains.paths hJ (c.p.label_ends_ne hX) f).mp hf
  have hF : f ∈ c.spanDoubles := by
    refine mem_filter.mpr ⟨c.p.Q.path_subset _ _ _ hf,mem_biUnion.mpr
      ⟨e,mem_filter.mpr ⟨he,hLong⟩,mem_Ioc.mpr ⟨hP.2.1,hP.2.2⟩⟩⟩
  have hD : f ∈ c.secondDoubles := mem_union_left _ (mem_union_left _ hF)
  have hSub : c.p.data.doubleBanks c.secondDoubles ⊆ c.secondPurchase b :=
    subset_union_right.trans subset_union_left
  exact G.robust_mono (union_subset_union Subset.rfl hSub)
    (c.p.doubled_robust (c.secondDoubles_subset.trans c.banks_leaders) hD u hu v hv)

private theorem ChainPurchaseInput.child_slack_of_undoubled (c : ChainPurchaseInput) {e f : E c.p.G}
    (_hX : e ∈ c.p.X) (hf : f ∈ c.banks) (hn : f ∉ c.secondDoubles)
    (hEnds : c.p.Q.unorderedEnds e = c.p.Q.unorderedEnds f)
    {D : Shore c.p.G} (hD : D ∈ c.p.children) (heD : e ∈ c.p.G.cut c.p.X D) :
    D ∈ c.p.U ∧ c.p.G.childSlack c.p.x D ≤ c.p.data.input.ratio := by
  let p := c.p
  let G := p.G
  let Q := p.Q
  let F := p.F
  have hDF : D ∈ G.components F := (mem_filter.mp hD).1
  have hfX := p.data.leader_candidate (c.banks_leaders hf)
  have hSame := p.data.same_oriented_bank_of_quotient_ends hEnds
  have heU : e ∈ G.cut univ D := G.cut_mono (subset_univ _) _ heD
  have hfU := (hSame D hDF).mp heU
  have hCut := (G.bankEndpoint_cut_iff hDF (p.data.between f hfX)).mp hfU
  have hNo : f ∉ c.highBanks := fun h => hn (mem_union_right _ h)
  have hU : p.U ⊆ G.components F := fun _ h => (mem_filter.mp (p.eligible_children h)).1
  have hElig := mem_filter.mp (leader_eligible p.data (c.banks_leaders hf))
  have hRoot := p.candidate_ends hfX
  rcases hCut with h | h
  · have hComp : G.component F (Q.ends f).1 = D :=
      ((G.component_eq_iff _ _ _).mpr (G.joined_componentRoot F (G.ends f).1)).symm.trans h.symm
    have hLow : p.slack (Q.ends f).1 ≤ (p.data.input.ratio : ℝ) :=
      le_of_not_gt (fun hl => hNo (mem_filter.mpr ⟨hf,Or.inl hl⟩))
    refine ⟨h.symm ▸ (G.mem_biUnion_components_iff hU _).mp hElig.2.1,?_⟩
    unfold Problem.slack at hLow
    rwa [ite_eq_left hRoot.1,hComp] at hLow
  · have hComp : G.component F (Q.ends f).2 = D :=
      ((G.component_eq_iff _ _ _).mpr (G.joined_componentRoot F (G.ends f).2)).symm.trans h.symm
    have hLow : p.slack (Q.ends f).2 ≤ (p.data.input.ratio : ℝ) :=
      le_of_not_gt (fun hl => hNo (mem_filter.mpr ⟨hf,Or.inr hl⟩))
    refine ⟨h.symm ▸ (G.mem_biUnion_components_iff hU _).mp hElig.2.2,?_⟩
    unfold Problem.slack at hLow
    rwa [ite_eq_left hRoot.2,hComp] at hLow

private theorem ChainPurchaseInput.second_result (c : ChainPurchaseInput) (b : ChainCertificateResult c) :
    ChainResult c (c.secondPurchase b) := by
  let p := c.p
  let G := p.G
  let Q := p.Q
  let H := c.secondPurchase b
  let S := c.secondDoubles
  have hSL := c.secondDoubles_subset.trans c.banks_leaders
  have hJ : c.J ⊆ H := subset_union_left.trans subset_union_left
  have hD : p.data.doubleBanks S ⊆ H := subset_union_right.trans subset_union_left
  have hB : b.bought ⊆ H := subset_union_right
  have hX : H ⊆ p.X := union_subset (union_subset c.chains.connectors_candidates (p.data.bank_double_candidates hSL))
    b.subset_candidates
  have hExt := b.lift_protection hJ hB
  refine ⟨hX,c.connects_after_certificate hJ hExt,
    c.bankChains_after_doubles c.secondDoubles_subset (subset_union_right.trans subset_union_left) hJ hD,?_⟩
  intro e he
  obtain ⟨heX,heNo⟩ := mem_sdiff.mp (mem_filter.mp he).1
  have hProt := (mem_filter.mp he).2
  have hLocal : e ∈ c.intrachain := by
    by_contra hn
    exact hProt (hExt e (mem_sdiff.mpr ⟨c.exterior_of_nonchain heX hn,heNo⟩))
  have hShort : c.lo e+1 = c.hi e := by
    have h : ¬ (c.lo e+1 < c.hi e) := fun h => hProt (c.long_label_absorbed b hLocal h)
    let a := c.rank (c.p.Q.ends e).1
    let b := c.rank (c.p.Q.ends e).2
    have hNe : a ≠ b := (c.p.Q.bank_path_rank_injective c.chains.paths).ne (c.p.label_ends_ne heX)
    change ¬ (min a b + 1 < max a b) at h
    change min a b+1 = max a b
    omega
  obtain ⟨f,hf,hEnds⟩ := c.consecutive_bank hLocal hShort
  have hfX := p.data.leader_candidate (c.banks_leaders hf)
  have hNotDouble : f ∉ S := by
    intro hF
    have hh := p.doubled_robust hSL hF
    have hSet : c.bankShore e = c.bankShore f := p.bank_shore_eq_of_ends hEnds
    have hu : (G.ends e).1 ∈ c.bankShore e := mem_union_left _ ((G.mem_component_iff _ _ _).mpr (G.joined_refl _ _))
    have hv : (G.ends e).2 ∈ c.bankShore e := mem_union_right _ ((G.mem_component_iff _ _ _).mpr (G.joined_refl _ _))
    rw [hSet] at hu hv
    exact hProt (G.robust_mono (union_subset_union Subset.rfl hD) (hh _ hu _ hv))
  let f' : {e // e ∈ c.banks} := ⟨f,hf⟩
  let j := c.chains.choice f'
  have hj : j ∈ c.J := c.chains.connectors_mem.mpr ⟨f',rfl⟩
  have hJE : Q.unorderedEnds e = Q.unorderedEnds j := hEnds.trans (c.chains.choice_ends f').symm
  have hBank := p.data.same_oriented_bank_of_quotient_ends hJE
  refine ⟨j,hj,?_,fun D hD heD => c.child_slack_of_undoubled heX hf hNotDouble hEnds hD heD⟩
  ext g
  constructor
  · intro hg
    obtain ⟨hg,hSame⟩ := mem_filter.mp hg
    have hGE := p.data.same_bank_quotient_ends heX (hX hg) hSame
    rcases mem_union.mp hg with hg | hg
    · rcases mem_union.mp hg with hg | hg
      · obtain ⟨x,hEq⟩ := c.chains.connectors_mem.mp hg
        have hXE : Q.unorderedEnds x.val = Q.unorderedEnds f := by
          exact (c.chains.choice_ends x).symm.trans ((congrArg Q.unorderedEnds hEq).trans (hGE.symm.trans hEnds))
        have hX := p.data.quotient_leaders_injective (c.banks_leaders x.property) (c.banks_leaders hf) hXE
        exact mem_singleton.mpr (hEq.symm.trans (congrArg c.chains.choice (Subtype.ext hX)))
      · obtain ⟨x,hx,hBank'⟩ := p.data.bank_double_owns hSL hg
        have h' := p.data.same_bank_quotient_ends (p.data.leader_candidate (hSL hx)) (hX (hD hg)) hBank'
        have hEq := p.data.quotient_leaders_injective (hSL hx) (c.banks_leaders hf) (h'.trans (hGE.symm.trans hEnds))
        exact (hNotDouble (hEq ▸ hx)).elim
    · have hG := c.same_bank_intrachain hLocal (b.subset_candidates hg) hSame
      exact ((mem_filter.mp (b.exterior hg)).2 (c.intrachain_stays_after_split hG)).elim
  · rintro hg
    obtain rfl := mem_singleton.mp hg
    exact mem_filter.mpr ⟨hJ hj,hBank⟩

end WeightedECSS.Bank
