module

public import Solution.Banks.SecondChainPurchase
import all Solution.Banks.SecondChainPurchase
import all Solution.Banks.ChainOutcome
import all Solution.Banks.ChainRouteProtection
import all Solution.Banks.ChainTriplePlan
import all Solution.Banks.ChainDoubleCounts
import all Solution.Banks.PathPurchaseData
import all Solution.Banks.ChainCertificate
import all Solution.Banks.ResidualBudget
import all Solution.Banks.Doubling
import all Solution.Banks.ChildRoutes
import all Solution.Banks.ConnectorRoutes
import all Solution.Banks.PathConnectors
import all Solution.Banks.OptionSemantics
import all Solution.Banks.BankWeights
import all Solution.Banks.BankLeaders
import all Solution.Banks.QuotientEncoding
import all Solution.Banks.ComplementaryLabels
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import Solution.Banks.PathProtection
import Solution.Graph.Connectivity
import Solution.Graph.ForestPaths
import Mathlib.Tactic

/-! A witness closes each selected triple, allowing its two boundary banks to stay single. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private def ChainPurchaseInput.firstPurchase (c : ChainPurchaseInput) (b : ChainCertificateResult c) : Edges c.p.G :=
  ((c.J ∪ c.p.data.doubleBanks c.firstDoubles) ∪ c.witnesses) ∪ b.bought

private theorem ChainPurchaseInput.first_budget (c : ChainPurchaseInput) (b : ChainCertificateResult c) :
    ((c.firstPurchase b).card : ℝ) ≤ 2*c.p.children.card - c.centers.card +
      6*(c.p.G.bankChildren (workingChains c.p c.J) c.p.C).card := by
  let d := (c.p.G.bankChildren (workingChains c.p c.J) c.p.C).card
  have hOne := c.chains.augmented_double_cost c.firstDoubles_subset
  have hCore : ((c.J ∪ c.p.data.doubleBanks c.firstDoubles) ∪ c.witnesses).card ≤
      c.banks.card + c.firstDoubles.card + c.centers.card :=
    (card_union_le _ _).trans (Nat.add_le_add hOne c.witnesses_bound)
  have hSub : (c.firstPurchase b).card ≤ c.banks.card + c.firstDoubles.card + c.centers.card + b.bought.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right hCore _)
  have hSaved : c.savedBanks ⊆ c.banks := filter_subset _ _
  have hSplit := card_sdiff_add_card_eq_card hSaved
  rw [c.savedBanks_count] at hSplit
  have hd : c.firstDoubles.card ≤ (c.banks \ c.savedBanks).card + c.endBanks.card := card_union_le _ _
  have hEnd : c.endBanks.card ≤ 2*d := c.end_banks_count
  have hb : b.bought.card ≤ 4*d := b.cost
  have hB := c.intrachain_card_banks
  have hNat : (c.firstPurchase b).card + c.centers.card ≤ 2*c.p.children.card+6*d := by omega
  have hReal : ((c.firstPurchase b).card : ℝ) + c.centers.card ≤ 2*c.p.children.card + 6*(d : ℝ) := by
    exact_mod_cast hNat
  change _ ≤ 2*c.p.children.card - c.centers.card + 6*(d : ℝ)
  linarith only [hReal]

private theorem ChainPurchaseInput.witness_off_chain (c : ChainPurchaseInput) (s : {s // s ∈ c.centers}) :
    c.witness s ∉ c.oldPaths := by
  let e := c.witness s
  intro he
  have hv := c.witness_valid s
  rcases mem_union.mp he with he | he
  · exact c.p.data.between e (mem_filter.mp hv.1).1 (c.p.G.joined_of_mem he)
  · obtain ⟨f,hEq⟩ := c.chains.connectors_mem.mp he
    change c.chains.choice f = c.witness s at hEq
    rw [← hEq] at hv
    have hEnds := c.chains.choice_ends f
    have hPos : c.lo (c.chains.choice f) = c.lo f.val ∧ c.hi (c.chains.choice f) = c.hi f.val := by
      rcases (c.p.Q.simpleMask_ends_iff _ _ _).mp hEnds with ⟨h0,h1⟩ | ⟨h0,h1⟩
      · exact ⟨congrArg₂ min (congrArg c.rank h0) (congrArg c.rank h1),
          congrArg₂ max (congrArg c.rank h0) (congrArg c.rank h1)⟩
      · exact ⟨(congrArg₂ min (congrArg c.rank h0) (congrArg c.rank h1)).trans (min_comm _ _),
          (congrArg₂ max (congrArg c.rank h0) (congrArg c.rank h1)).trans (max_comm _ _)⟩
    have hStep := c.p.Q.bank_path_edge_step c.chains.paths f.property
    change c.lo f.val+1 = c.hi f.val at hStep
    rw [hPos.1,hPos.2] at hv
    have hh := hv.2
    omega

private theorem ChainPurchaseInput.bank_in_witness_route (c : ChainPurchaseInput) (s : {s // s ∈ c.centers})
    {e : E c.p.Q} (he : e ∈ c.banks) (hPos : c.position e ∈ tripleBoundary s.val) :
    e ∈ c.p.Q.path c.banks (c.p.Q.ends (c.witness s)).1 (c.p.Q.ends (c.witness s)).2 := by
  have hW := c.witness_valid s
  have hWJ := (mem_filter.mp hW.1).2
  have hWX := (mem_filter.mp hW.1).1
  simp only [tripleBoundary,mem_insert,mem_singleton] at hPos
  have hLow : c.lo (c.witness s) < c.position e := by omega
  have hHigh : c.position e ≤ c.hi (c.witness s) := by omega
  obtain ⟨f,hf,hEq⟩ := c.p.Q.chain_bank_at_position c.chains.paths hWJ (c.p.label_ends_ne hWX) hLow hHigh
  have hfB := c.p.Q.path_subset _ _ _ hf
  have hE := c.p.Q.bank_path_position_injective c.chains.paths hfB he hEq
  exact hE ▸ hf

private theorem ChainPurchaseInput.witness_robust (c : ChainPurchaseInput) (b : ChainCertificateResult c)
    (s : {s // s ∈ c.centers}) : c.p.G.protectedLabel (c.p.F ∪ c.firstPurchase b) (c.witness s) := by
  let G := c.p.G
  let H := c.firstPurchase b
  let e := c.witness s
  have heH : e ∈ H := mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨s,mem_attach _ _,rfl⟩))
  have hJ : c.J ⊆ H := subset_union_left.trans (subset_union_left.trans subset_union_left)
  have hP : c.oldPaths ⊆ (c.p.F ∪ H).erase e := by
    intro f hf
    refine mem_erase.mpr ⟨fun h => c.witness_off_chain s ?_,(union_subset_union Subset.rfl hJ) hf⟩
    change f = c.witness s at h
    rwa [← h]
  apply (G.robust_ends_iff_not_bridge (mem_union_right _ heH)).mpr
  exact fun h => h.2 (G.joined_mono hP (c.intrachain_joined (c.witness_valid s).1))

private theorem ChainPurchaseInput.child_covered_first (c : ChainPurchaseInput) (b : ChainCertificateResult c)
    {v : V c.p.G} (hN : (c.p.Q.cut c.banks {c.p.G.componentRoot c.p.F v}).Nonempty) :
    ∀ x ∈ c.p.G.component c.p.F v, ∀ y ∈ c.p.G.component c.p.F v,
      c.p.G.robust (c.p.F ∪ c.firstPurchase b) x y := by
  let p := c.p
  let G := p.G
  let Q := p.Q
  let w := G.componentRoot p.F v
  let D := G.component p.F v
  let H := c.firstPurchase b
  let A := p.F ∪ H
  let S := c.firstDoubles
  let I := Q.cut c.banks {w}
  have hSub : p.data.doubleBanks S ⊆ H := subset_union_right.trans
    (subset_union_left.trans subset_union_left)
  by_cases hd : ∃ e ∈ I, e ∈ S
  · obtain ⟨e,he,hS⟩ := hd
    let i : {e // e ∈ c.banks} := ⟨e,(Q.mem_cut_iff _ _ _).mp he |>.1⟩
    have hh := (c.chains.choice_crosses_child i v).mpr he
    have hD : D ∈ G.components p.F := (G.mem_components_iff _ _).mpr ⟨v,rfl⟩
    have hShore := c.child_subset_connector_shore hD i hh
    exact fun x hx y hy => G.robust_mono (union_subset_union Subset.rfl hSub)
      (p.doubled_robust (c.firstDoubles_subset.trans c.banks_leaders) hS x (hShore hx) y (hShore hy))
  · have hNo (e : E Q) (he : e ∈ I) : e ∉ S := fun h => hd ⟨e,he,h⟩
    obtain ⟨e,he⟩ := hN
    have hDeg : 1 < I.card := by
      by_contra hn
      have hh := (Q.bank_path_position_incident c.chains.paths ((Q.mem_cut_iff _ _ _).mp he).1 w).mp he
      have hCross := ((Q.mem_cut_iff _ _ _).mp he).2
      have hLeft : (Q.ends e).1 = w ∨ (Q.ends e).2 = w := by
        change ¬ ((Q.ends e).1 ∈ ({w} : Shore Q) ↔ (Q.ends e).2 ∈ ({w} : Shore Q)) at hCross
        simp only [mem_singleton] at hCross
        by_contra! h
        exact hCross (iff_of_false h.1 h.2)
      have hDeg : Q.degree c.banks w ≤ 1 := Nat.le_of_not_gt hn
      have hEnd : e ∈ c.endBanks := mem_filter.mpr ⟨((Q.mem_cut_iff _ _ _).mp he).1,
        hLeft.elim (fun h => Or.inl (h.symm ▸ hDeg)) (fun h => Or.inr (h.symm ▸ hDeg))⟩
      exact hNo e he (mem_union_right _ hEnd)
    obtain ⟨e,f,he,hf,hNe⟩ := one_lt_card_iff.mp hDeg
    have heB := (Q.mem_cut_iff _ _ _).mp he |>.1
    have hfB := (Q.mem_cut_iff _ _ _).mp hf |>.1
    have hSaved (g : E Q) (hg : g ∈ I) : g ∈ c.savedBanks := by
      by_contra hn
      exact hNo g hg (mem_union_left _ (mem_sdiff.mpr ⟨(Q.mem_cut_iff _ _ _).mp hg |>.1,hn⟩))
    obtain ⟨s,hs,hsPos⟩ := mem_biUnion.mp (mem_filter.mp (hSaved e he)).2
    obtain ⟨t,ht,htPos⟩ := mem_biUnion.mp (mem_filter.mp (hSaved f hf)).2
    have hEq : s = t := by
      by_contra hn
      apply c.centers_separated hs ht hn
      have h1 := (Q.bank_path_position_incident c.chains.paths heB w).mp he
      have h2 := (Q.bank_path_position_incident c.chains.paths hfB w).mp hf
      change c.position e = c.rank w ∨ c.position e = c.rank w+1 at h1
      change c.position f = c.rank w ∨ c.position f = c.rank w+1 at h2
      simp only [tripleBoundary,mem_insert,mem_singleton] at hsPos htPos
      exact ⟨by omega,by omega⟩
    let s' : {s // s ∈ c.centers} := ⟨s,hs⟩
    let g := c.witness s'
    let r := (G.ends g).1
    let q := (G.ends g).2
    let i : {e // e ∈ c.banks} := ⟨e,heB⟩
    let j : {e // e ∈ c.banks} := ⟨f,hfB⟩
    have hei := (c.chains.connector_route i r q).mpr (c.bank_in_witness_route s' heB hsPos)
    have hPosF : c.position f ∈ tripleBoundary s'.val := by
      change c.position f ∈ tripleBoundary s
      rwa [hEq]
    have hfj := (c.chains.connector_route j r q).mpr (c.bank_in_witness_route s' hfB hPosF)
    have hCover := c.chains.child_on_route p.valid (v := v) (e := i) (f := j) he hf hNe hei hfj
    have hRob := c.witness_robust b s'
    have hJ : c.J ⊆ H := subset_union_left.trans (subset_union_left.trans subset_union_left)
    have hPA : c.oldPaths ⊆ A := union_subset_union Subset.rfl hJ
    have har (x : V G) (hx : x ∈ D) := G.robust_along_forest_path hPA hRob (hCover x hx)
    exact fun x hx y hy => G.robust_trans (G.robust_symm (har x hx)) (har y hy)

private theorem ChainPurchaseInput.bank_completed_first (c : ChainPurchaseInput) (b : ChainCertificateResult c)
    {e : E c.p.Q} (he : e ∈ c.banks) : c.absorbedBank (c.p.F ∪ c.firstPurchase b) e := by
  let p := c.p
  let G := p.G
  let Q := p.Q
  let H := c.firstPurchase b
  let A := p.F ∪ H
  by_cases heD : e ∈ c.firstDoubles
  · exact fun u hu v hv => G.robust_mono
      (union_subset_union Subset.rfl (subset_union_right.trans (subset_union_left.trans subset_union_left)))
      (p.doubled_robust (c.firstDoubles_subset.trans c.banks_leaders) heD u hu v hv)
  have hSave : e ∈ c.savedBanks := by
    by_contra hn
    exact heD (mem_union_left _ (mem_sdiff.mpr ⟨he,hn⟩))
  obtain ⟨s,hs,hPos⟩ := mem_biUnion.mp (mem_filter.mp hSave).2
  let s' : {s // s ∈ c.centers} := ⟨s,hs⟩
  let g := c.witness s'
  let i : {e // e ∈ c.banks} := ⟨e,he⟩
  let f := c.chains.choice i
  have hRoute := c.bank_in_witness_route s' he hPos
  have hf := (c.chains.connector_route i (G.ends g).1 (G.ends g).2).mpr hRoute
  have hJ : c.J ⊆ H := subset_union_left.trans (subset_union_left.trans subset_union_left)
  have hFC : G.protectedLabel A f :=
    G.protected_forest_path (union_subset_union Subset.rfl hJ) (c.witness_robust b s') hf
  have hBoth := Q.forest_label_cuts_ends c.chains.paths.1 he
  have hfCov :
      (Q.cut c.banks {(Q.ends f).1}).Nonempty ∧ (Q.cut c.banks {(Q.ends f).2}).Nonempty := by
    rcases (Q.simpleMask_ends_iff _ _ _).mp (c.chains.choice_ends i) with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · exact ⟨⟨e,h0.symm ▸ hBoth.1⟩,⟨e,h1.symm ▸ hBoth.2⟩⟩
    · exact ⟨⟨e,h0.symm ▸ hBoth.2⟩,⟨e,h1.symm ▸ hBoth.1⟩⟩
  have hLeft := c.child_covered_first b hfCov.1
  have hRight := c.child_covered_first b hfCov.2
  have hAt (v : V G) : v ∈ G.component p.F v := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
  have hVia (u : V G) (hu : u ∈ c.bankShore f) : G.robust A (G.ends f).1 u := by
    rcases mem_union.mp hu with hu | hu
    · exact hLeft _ (hAt _) u hu
    · exact G.robust_trans hFC (hRight _ (hAt _) u hu)
  have hShore := c.connector_shore i
  exact fun u hu v hv => G.robust_trans (G.robust_symm (hVia u (hShore.symm ▸ hu))) (hVia v (hShore.symm ▸ hv))

private theorem ChainPurchaseInput.first_result (c : ChainPurchaseInput) (b : ChainCertificateResult c) :
    ChainResult c (c.firstPurchase b) := by
  let H := c.firstPurchase b
  let S := c.firstDoubles
  have hSL := c.firstDoubles_subset.trans c.banks_leaders
  have hJ : c.J ⊆ H := subset_union_left.trans (subset_union_left.trans subset_union_left)
  have hD : c.p.data.doubleBanks S ⊆ H := subset_union_right.trans (subset_union_left.trans subset_union_left)
  have hB : b.bought ⊆ H := subset_union_right
  have hX : H ⊆ c.p.X :=
    union_subset (union_subset (union_subset c.chains.connectors_candidates (c.p.data.bank_double_candidates hSL))
      (c.witnesses_intrachain.trans (filter_subset _ _))) b.subset_candidates
  have hExt := b.lift_protection hJ hB
  refine ⟨hX,c.connects_after_certificate hJ hExt,
    c.bankChains_after_doubles c.firstDoubles_subset subset_union_right hJ hD,?_⟩
  intro e he
  obtain ⟨heX,heNo⟩ := mem_sdiff.mp (mem_filter.mp he).1
  have hProt := (mem_filter.mp he).2
  by_cases h : e ∈ c.intrachain
  · exact (hProt (c.route_absorbed h (fun f hf =>
      c.bank_completed_first b (c.p.Q.path_subset _ _ _ hf)))).elim
  · exact (hProt (hExt e (mem_sdiff.mpr ⟨c.exterior_of_nonchain heX h,heNo⟩))).elim

end WeightedECSS.Bank
