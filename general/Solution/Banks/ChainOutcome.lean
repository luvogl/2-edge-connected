module

public import Solution.Banks.ChainRouteProtection
public import Solution.Banks.Doubling
import all Solution.Banks.ChainRouteProtection
import all Solution.Banks.ChainTriplePlan
import all Solution.Banks.PathPurchaseData
import all Solution.Banks.ChainCertificate
import all Solution.Banks.CyclePurchaseCore
import all Solution.Banks.Doubling
import all Solution.Banks.ChildRoutes
import all Solution.Banks.PathConnectors
import all Solution.Banks.OptionSemantics
import all Solution.Banks.OptionEncoding
import all Solution.Banks.BankWeights
import all Solution.Banks.BankLeaders
import all Solution.Banks.QuotientEncoding
import all Solution.Banks.ComplementaryLabels
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import Solution.Banks.QuotientConnectivity
import Solution.Banks.PathProtection
import Solution.Graph.Connectivity
import Solution.Graph.ForestPaths
import Mathlib.Tactic

/-! Any chain purchase includes its connectors and both choices on its end banks. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private theorem ChainPurchaseInput.exterior_of_nonchain (c : ChainPurchaseInput) {e : E c.p.G}
    (he : e ∈ c.p.X) (heL : e ∉ c.intrachain) :
    e ∈ c.p.G.componentCandidates (scopedChains c.p c.J) c.p.X := by
  let G := c.p.G
  refine mem_filter.mpr ⟨he,fun hj => heL (mem_filter.mpr ⟨he,?_⟩)⟩
  have hSub : scopedChains c.p c.J ⊆ c.p.F ∪ c.J :=
    (filter_subset _ _).trans (union_subset_union sdiff_subset Subset.rfl)
  have heJ := (G.componentGraph_joined c.p.F c.J (G.ends e).1 (G.ends e).2).mpr (G.joined_mono hSub hj)
  have hGraph : c.p.Q.simpleMask c.J = c.p.Q.simpleMask c.banks := c.chains.connector_graph
  exact (c.p.Q.simpleMask_joined _ _ _).mp (hGraph ▸ (c.p.Q.simpleMask_joined _ _ _).mpr heJ)

private theorem ChainPurchaseInput.connects_after_certificate (c : ChainPurchaseInput) {H : Edges c.p.G}
    (hJ : c.J ⊆ H)
    (hExt : ∀ e ∈ c.p.G.componentCandidates (scopedChains c.p c.J) c.p.X \ H,
      c.p.G.protectedLabel (c.p.F ∪ H) e) :
    ∀ u ∈ c.p.C, ∀ v ∈ c.p.C, c.p.G.joined (c.p.F ∪ H) u v := by
  let G := c.p.G
  intro u hu v hv
  apply G.joined_by_replacing_labels _ (c.p.valid.2.2.2.2.2.1 u hu v hv)
  intro e he
  by_cases hh : e ∈ c.intrachain
  · exact G.joined_mono (union_subset_union Subset.rfl hJ) (c.intrachain_joined hh)
  · by_cases h : e ∈ H
    · exact G.joined_of_mem (mem_union_right _ h)
    · exact ((G.robust_iff_erase _ _ _).mp (hExt e (mem_sdiff.mpr ⟨c.exterior_of_nonchain he hh,h⟩))).1

private theorem ChainPurchaseInput.owned_opposite (c : ChainPurchaseInput)
    {S : Edges c.p.Q} (hS : S ⊆ c.banks) {e : {e // e ∈ c.banks}} (he : e.val ∈ S) :
    ∃ f ∈ c.p.data.doubleBanks S, c.p.G.oppositeChoices c.p.F (c.chains.choice e) f := by
  let p := c.p
  let P := c.chains
  let opt := P.optionAt e
  let g := p.data.mate e.val opt.property
  have hL : S ⊆ p.data.leaders := hS.trans c.banks_leaders
  have hPair : ({e.val,g} : Edges p.G) ⊆ p.data.doubleBanks S := p.data.owns_pair hL he
  have h := (p.data.mate_ok e.val opt.property).2.2
  have hReverse : p.G.oppositeChoices p.F g e.val := by
    refine ⟨h.1.symm,bank_equiv_symm h.2.1,fun v hv => ?_⟩
    rw [pair_comm g e.val] at hv ⊢
    exact h.2.2 v hv
  change ∃ f ∈ p.data.doubleBanks S,
    p.G.oppositeChoices p.F (physicalOption opt (p.Q.connectorChoice P.paths P.sign e.val)) f
  cases p.Q.connectorChoice P.paths P.sign e.val
  · exact ⟨g,hPair (mem_insert_of_mem (mem_singleton_self _)),h⟩
  · exact ⟨e.val,hPair (mem_insert_self _ _),hReverse⟩

private theorem ChainPurchaseInput.bankChains_after_doubles (c : ChainPurchaseInput) {S : Edges c.p.Q} {H : Edges c.p.G}
    (hS : S ⊆ c.banks) (hEnd : c.endBanks ⊆ S) (hJ : c.J ⊆ H) (hDouble : c.p.data.doubleBanks S ⊆ H) :
    c.p.G.bankChains c.p.F c.p.X H c.J c.p.U := by
  let p := c.p
  let G := p.G
  let Q := p.Q
  let P := c.chains
  refine ⟨hJ,c.J_eligible,c.J_forest,c.J_degree,fun e he => P.connectors_opposite he,?_⟩
  intro D hD j hj hSingle
  have hDF : D ∈ G.components p.F := (mem_filter.mp (p.eligible_children hD)).1
  obtain ⟨v,hv⟩ := G.components_nonempty _ hDF
  have hDv := G.component_eq_of_mem hDF hv
  obtain ⟨e,hEq⟩ := P.connectors_mem.mp hj
  let w := G.componentRoot p.F v
  have hJCut : P.choice e ∈ G.cut c.J (G.component p.F v) := by
    rw [hDv,hSingle,hEq]
    exact mem_singleton_self _
  have heCut : (e.val : E Q) ∈ Q.cut c.banks {w} := (P.choice_crosses_child e v).mp hJCut
  have hQCut : Q.cut c.banks {w} = {(e.val : E Q)} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr heCut)
    intro f hf
    let x : {e // e ∈ c.banks} := ⟨f,((Q.mem_cut_iff _ _ _).mp hf).1⟩
    have hh := (P.choice_crosses_child x v).mpr hf
    change P.choice x ∈ G.cut c.J (G.component p.F v) at hh
    rw [hDv,hSingle] at hh
    exact mem_singleton.mpr (congrArg Subtype.val (P.choice_injective ((mem_singleton.mp hh).trans hEq.symm)))
  have hw : Q.degree c.banks w = 1 := by
    change (Q.cut c.banks {w}).card = 1
    rw [hQCut]
    exact card_singleton (e.val : E Q)
  have hSide := ((Q.mem_cut_iff _ _ _).mp heCut).2
  change ¬ ((Q.ends e.val).1 ∈ ({w} : Shore Q) ↔ (Q.ends e.val).2 ∈ ({w} : Shore Q)) at hSide
  rw [mem_singleton,mem_singleton] at hSide
  have heEnd : e.val ∈ c.endBanks := by
    refine mem_filter.mpr ⟨e.property,?_⟩
    change ¬ ((Q.ends e.val).1 = w ↔ (Q.ends e.val).2 = w) at hSide
    by_cases hL : (Q.ends e.val).1 = w
    · exact Or.inl (hL.symm ▸ hw.le)
    · have hR : (Q.ends e.val).2 = w := by by_contra hn; exact hSide (iff_of_false hL hn)
      exact Or.inr (hR.symm ▸ hw.le)
  obtain ⟨f,hf,hOpp⟩ := c.owned_opposite hS (hEnd heEnd)
  exact ⟨f,hDouble hf,hEq ▸ hOpp⟩

private theorem ChainPurchaseInput.position_ends_equal (c : ChainPurchaseInput) {e f : E c.p.Q}
    (hlo : c.lo e = c.lo f) (hhi : c.hi e = c.hi f) :
    c.p.Q.unorderedEnds e = c.p.Q.unorderedEnds f := by
  let Q := c.p.Q
  let r := c.rank
  have inj := Q.bank_path_rank_injective c.chains.paths
  change min (r (Q.ends e).1) (r (Q.ends e).2) = min (r (Q.ends f).1) (r (Q.ends f).2) at hlo
  change max (r (Q.ends e).1) (r (Q.ends e).2) = max (r (Q.ends f).1) (r (Q.ends f).2) at hhi
  apply (Q.simpleMask_ends_iff _ _ _).mpr
  rcases le_total (r (Q.ends e).1) (r (Q.ends e).2) with h | h <;>
    rcases le_total (r (Q.ends f).1) (r (Q.ends f).2) with j | j
  · rw [min_eq_left h,min_eq_left j] at hlo
    rw [max_eq_right h,max_eq_right j] at hhi
    exact Or.inl ⟨inj hlo,inj hhi⟩
  · rw [min_eq_left h,min_eq_right j] at hlo
    rw [max_eq_right h,max_eq_left j] at hhi
    exact Or.inr ⟨inj hlo,inj hhi⟩
  · rw [min_eq_right h,min_eq_left j] at hlo
    rw [max_eq_left h,max_eq_right j] at hhi
    exact Or.inr ⟨inj hhi,inj hlo⟩
  · rw [min_eq_right h,min_eq_right j] at hlo
    rw [max_eq_left h,max_eq_left j] at hhi
    exact Or.inl ⟨inj hhi,inj hlo⟩

private theorem ChainPurchaseInput.consecutive_bank (c : ChainPurchaseInput) {e : E c.p.G}
    (he : e ∈ c.intrachain) (hEq : c.lo e+1 = c.hi e) :
    ∃ f ∈ c.banks, c.p.Q.unorderedEnds e = c.p.Q.unorderedEnds f := by
  have hJ := (mem_filter.mp he).2
  have hX := (mem_filter.mp he).1
  have hL : c.lo e < c.hi e := by omega
  obtain ⟨f,hf,hPos⟩ := c.p.Q.chain_bank_at_position c.chains.paths hJ (c.p.label_ends_ne hX) hL (le_refl _)
  have hfB := c.p.Q.path_subset _ _ _ hf
  have hl := c.p.Q.bank_path_edge_step c.chains.paths hfB
  change c.lo f+1 = c.hi f at hl
  change c.hi f = c.hi e at hPos
  exact ⟨f,hfB,c.position_ends_equal (by omega) hPos.symm⟩

private theorem ChainPurchaseInput.same_bank_intrachain (c : ChainPurchaseInput) {e f : E c.p.G}
    (he : e ∈ c.intrachain) (hf : f ∈ c.p.X) (hEq : c.p.G.sameLocalBank c.p.F e f) :
    f ∈ c.intrachain := by
  have heX := (mem_filter.mp he).1
  have heJ := (mem_filter.mp he).2
  have hEnds := c.p.data.same_bank_quotient_ends heX hf hEq
  refine mem_filter.mpr ⟨hf,?_⟩
  rcases (c.p.Q.simpleMask_ends_iff _ _ _).mp hEnds with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact ha ▸ hb ▸ heJ
  · exact ha ▸ hb ▸ c.p.Q.joined_symm heJ

end WeightedECSS.Bank
