module

public import Solution.Banks.CycleSeams
public import Solution.Banks.Doubling
public import Solution.Banks.ResidualBudget
import all Solution.Banks.CycleSeams
import all Solution.Banks.Doubling
import all Solution.Banks.BankWeights
import all Solution.Banks.PathConnectors
import all Solution.Banks.OptionSemantics
import all Solution.Banks.BankLeaders
import all Solution.Banks.QuotientEncoding
import all Solution.Banks.ComplementaryLabels
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import all Solution.Banks.ChildRoutes
import all Solution.Banks.ConnectorRoutes
import Solution.Banks.QuotientConnectivity
import Solution.Graph.Connectivity
import Solution.Graph.ForestScan
import Solution.Graph.RobustConnectivity
import Solution.Graph.ShoreGraph
import Mathlib.Tactic

/-! Complete the chosen cycles and double a spanning forest between their components. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private structure CyclePurchaseInput where
  problem : Problem
  unused : Shore problem.Q
  cycleLabels : Edges problem.Q
  opened : OpenedCycles problem.Q problem.data.leaders unused cycleLabels

private abbrev CyclePurchaseInput.p (c : CyclePurchaseInput) := c.problem

private def CyclePurchaseInput.seams (c : CyclePurchaseInput) : Edges c.p.Q :=
  cycleSeams c.p.Q c.cycleLabels

private def CyclePurchaseInput.openLabels (c : CyclePurchaseInput) : Edges c.p.Q :=
  c.cycleLabels \ c.seams

private def CyclePurchaseInput.chains (c : CyclePurchaseInput) : PathChoices :=
  ⟨c.p.data,c.openLabels,sdiff_subset.trans c.opened.cycle_subset,c.opened.paths⟩

private def CyclePurchaseInput.forest (c : CyclePurchaseInput) : Edges c.p.Q :=
  c.p.Q.forestScan c.p.data.leaders c.openLabels

private def CyclePurchaseInput.doubled (c : CyclePurchaseInput) : Edges c.p.Q :=
  c.seams ∪ (c.forest \ c.openLabels)

private def CyclePurchaseInput.core (c : CyclePurchaseInput) : Edges c.p.G :=
  c.chains.connectors ∪ c.p.data.doubleBanks c.doubled

private def CyclePurchaseInput.installed (c : CyclePurchaseInput) : Edges c.p.G :=
  c.p.F ∪ c.core

private theorem CyclePurchaseInput.forest_spec (c : CyclePurchaseInput) :
    c.openLabels ⊆ c.forest ∧ c.forest ⊆ c.p.data.leaders ∧ c.p.Q.forest c.forest ∧
      ∀ e ∈ c.p.data.leaders, c.p.Q.joined c.forest (c.p.Q.ends e).1 (c.p.Q.ends e).2 := by
  obtain ⟨hO,hSub,hF,hSpan⟩ := c.p.Q.forestScan_spec c.p.data.leaders c.openLabels c.opened.paths.1
  refine ⟨hO,hSub.trans (union_subset c.chains.leaders Subset.rfl),hF,hSpan⟩

private theorem CyclePurchaseInput.doubled_leaders (c : CyclePurchaseInput) : c.doubled ⊆ c.p.data.leaders :=
  union_subset (c.opened.seams_subset.trans c.opened.cycle_subset)
    (sdiff_subset.trans c.forest_spec.2.1)

private theorem CyclePurchaseInput.core_candidates (c : CyclePurchaseInput) : c.core ⊆ c.p.X :=
  union_subset c.chains.connectors_candidates (c.p.data.bank_double_candidates c.doubled_leaders)

private theorem CyclePurchaseInput.forest_card_bound (c : CyclePurchaseInput) : c.forest.card ≤ c.p.children.card := by
  let p := c.p
  have hn : 0 < p.roots.card := by
    rw [p.roots_card]
    have h : 4 ≤ p.children.card := p.valid.2.2.1
    omega
  have hS : c.forest ⊆ p.Q.internal univ p.roots := by
    intro e he
    exact mem_filter.mpr ⟨mem_univ _,p.candidate_ends (p.data.leader_candidate (c.forest_spec.2.1 he))⟩
  let Q := p.Q.shoreGraph p.roots hn
  have hF : Q.forest c.forest := (p.Q.shoreGraph_forest p.roots hn hS).mpr c.forest_spec.2.2.1
  have hc := Q.forest_card c.forest hF
  change _ + _ = p.roots.card at hc
  rw [← p.roots_card]
  omega

private theorem CyclePurchaseInput.core_card_bound (c : CyclePurchaseInput) :
    (c.core.card : ℝ) ≤ 2*c.p.children.card - (c.unusedᶜ : Shore c.p.Q).card/4 := by
  have hJ := c.chains.connectors_card
  have hCost := c.p.data.bank_double_cost c.doubled
  have hAdd := card_union_le c.chains.connectors (c.p.data.doubleBanks c.doubled)
  have hD := card_union_le c.seams (c.forest \ c.openLabels)
  have hSplit := card_sdiff_add_card_eq_card c.forest_spec.1
  have hCycles := card_sdiff_add_card_eq_card c.opened.seams_subset
  have hLen := c.opened.seam_count
  have hEq := c.opened.mask_count
  have hF := c.forest_card_bound
  change c.chains.connectors.card = c.openLabels.card at hJ
  change c.core.card ≤ _ at hAdd
  change (c.p.data.doubleBanks c.doubled).card ≤ 2*c.doubled.card at hCost
  change c.doubled.card ≤ _ at hD
  change c.openLabels.card + c.seams.card = c.cycleLabels.card at hCycles
  change 4*c.seams.card ≤ (c.unusedᶜ : Shore c.p.Q).card at hLen
  have hH : c.core.card ≤ c.openLabels.card + 2*c.doubled.card :=
    hAdd.trans (Nat.add_le_add hJ.le hCost)
  clear hAdd hCost
  have hh : 4*c.core.card + (c.unusedᶜ : Shore c.p.Q).card ≤ 8*c.p.children.card := by omega
  have hr : 4*(c.core.card : ℝ) + ((c.unusedᶜ : Shore c.p.Q).card : ℝ) ≤ 8*c.p.children.card := by exact_mod_cast hh
  linarith

private theorem root_child_eq_of_eq (p : Problem) {u v : V p.G} (h : p.G.componentRoot p.F u = p.G.componentRoot p.F v) :
    p.G.component p.F u = p.G.component p.F v :=
  (p.G.component_eq_iff _ _ _).mpr ((p.G.componentRoot_eq_iff _ _ _).mp h)

private theorem CyclePurchaseInput.robust_from_seam (c : CyclePurchaseInput)
    {s : E c.p.Q} (hs : s ∈ c.seams) {v : V c.p.G}
    (hCov : coveredByRoute c.p.Q c.openLabels s (c.p.G.componentRoot c.p.F v)) :
    ∀ z ∈ c.p.G.component c.p.F v, c.p.G.robust c.installed (c.p.G.ends s).1 z := by
  let p := c.p
  let G := p.G
  let P := c.chains
  let r := (G.ends s).1
  let w := (G.ends s).2
  have hsD : s ∈ c.doubled := mem_union_left _ hs
  have hRob := p.doubled_robust c.doubled_leaders hsD
  have hSub : p.F ∪ p.data.doubleBanks c.doubled ⊆ c.installed :=
    union_subset_union Subset.rfl subset_union_right
  have hr : r ∈ G.component p.F r := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
  have hw : w ∈ G.component p.F w := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
  intro z hz
  rcases hCov with h0 | h1 | ⟨e,f,hne,he,hf,heRoute,hfRoute⟩
  · have hEq := root_child_eq_of_eq p (show G.componentRoot p.F v = G.componentRoot p.F r from h0)
    exact G.robust_mono hSub (hRob r (mem_union_left _ hr) z (mem_union_left _ (hEq ▸ hz)))
  · have hEq := root_child_eq_of_eq p (show G.componentRoot p.F v = G.componentRoot p.F w from h1)
    exact G.robust_mono hSub (hRob r (mem_union_left _ hr) z (mem_union_right _ (hEq ▸ hz)))
  · have hBridge : G.robust c.installed r w :=
      G.robust_mono hSub (hRob r (mem_union_left _ hr) w (mem_union_right _ hw))
    let i : {e // e ∈ P.labels} := ⟨e,(p.Q.mem_cut_iff _ _ _).mp he |>.1⟩
    let j : {e // e ∈ P.labels} := ⟨f,(p.Q.mem_cut_iff _ _ _).mp hf |>.1⟩
    have hei := (P.connector_route i r w).mpr heRoute
    have hfj := (P.connector_route j r w).mpr hfRoute
    have hZ := P.child_on_route p.valid (v := v) (e := i) (f := j) he hf hne hei hfj z hz
    exact G.robust_along_forest_path (union_subset_union Subset.rfl subset_union_left) hBridge hZ

private theorem CyclePurchaseInput.robust_on_open_bank (c : CyclePurchaseInput) {e : E c.p.Q} (he : e ∈ c.openLabels) :
    ∀ u ∈ c.p.G.component c.p.F (c.p.G.ends e).1 ∪ c.p.G.component c.p.F (c.p.G.ends e).2,
      ∀ v ∈ c.p.G.component c.p.F (c.p.G.ends e).1 ∪ c.p.G.component c.p.F (c.p.G.ends e).2,
        c.p.G.robust c.installed u v := by
  obtain ⟨s,hs,hL,hR⟩ := c.opened.coverage e he
  have h (x : V c.p.G) (hx : x ∈ c.p.G.component c.p.F (c.p.G.ends e).1 ∪ c.p.G.component c.p.F (c.p.G.ends e).2) :
      c.p.G.robust c.installed (c.p.G.ends s).1 x :=
    (mem_union.mp hx).elim (c.robust_from_seam hs hL x) (c.robust_from_seam hs hR x)
  intro u hu v hv
  exact c.p.G.robust_trans (c.p.G.robust_symm (h u hu)) (h v hv)

private theorem CyclePurchaseInput.robust_on_double_bank (c : CyclePurchaseInput) {e : E c.p.Q} (he : e ∈ c.doubled) :
    ∀ u ∈ c.p.G.component c.p.F (c.p.G.ends e).1 ∪ c.p.G.component c.p.F (c.p.G.ends e).2,
      ∀ v ∈ c.p.G.component c.p.F (c.p.G.ends e).1 ∪ c.p.G.component c.p.F (c.p.G.ends e).2,
        c.p.G.robust c.installed u v :=
  fun u hu v hv => c.p.G.robust_mono (union_subset_union Subset.rfl subset_union_right)
    (c.p.doubled_robust c.doubled_leaders he u hu v hv)

private theorem CyclePurchaseInput.robust_on_forest_bank (c : CyclePurchaseInput) {e : E c.p.Q} (he : e ∈ c.forest) :
    ∀ u ∈ c.p.G.component c.p.F (c.p.G.ends e).1 ∪ c.p.G.component c.p.F (c.p.G.ends e).2,
      ∀ v ∈ c.p.G.component c.p.F (c.p.G.ends e).1 ∪ c.p.G.component c.p.F (c.p.G.ends e).2,
        c.p.G.robust c.installed u v := by
  by_cases hh : e ∈ c.openLabels
  · exact c.robust_on_open_bank hh
  · exact c.robust_on_double_bank (mem_union_right _ (mem_sdiff.mpr ⟨he,hh⟩))

private theorem Problem.bank_shore_eq_of_ends (p : Problem) {e f : E p.G}
    (h : p.Q.unorderedEnds e = p.Q.unorderedEnds f) :
    p.G.component p.F (p.G.ends e).1 ∪ p.G.component p.F (p.G.ends e).2 =
      p.G.component p.F (p.G.ends f).1 ∪ p.G.component p.F (p.G.ends f).2 := by
  rcases (p.Q.simpleMask_ends_iff _ _ _).mp h with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · rw [root_child_eq_of_eq p h0,root_child_eq_of_eq p h1]
  · rw [root_child_eq_of_eq p h0,root_child_eq_of_eq p h1,union_comm]

private theorem CyclePurchaseInput.robust_on_purchase (c : CyclePurchaseInput) {e : E c.p.G} (he : e ∈ c.core) :
    ∀ u ∈ c.p.G.component c.p.F (c.p.G.ends e).1 ∪ c.p.G.component c.p.F (c.p.G.ends e).2,
      ∀ v ∈ c.p.G.component c.p.F (c.p.G.ends e).1 ∪ c.p.G.component c.p.F (c.p.G.ends e).2,
        c.p.G.robust c.installed u v := by
  rcases mem_union.mp he with hj | hd
  · obtain ⟨f,rfl⟩ := c.chains.connectors_mem.mp hj
    rw [c.p.bank_shore_eq_of_ends (c.chains.choice_ends f)]
    exact c.robust_on_open_bank f.property
  · obtain ⟨f,hf,hBank⟩ := c.p.data.bank_double_owns c.doubled_leaders hd
    have hEnds := c.p.data.same_bank_quotient_ends (c.p.data.leader_candidate (c.doubled_leaders hf))
      (c.core_candidates he) hBank
    rw [← c.p.bank_shore_eq_of_ends hEnds]
    exact c.robust_on_double_bank hf


private theorem CyclePurchaseInput.core_joined_iff (c : CyclePurchaseInput) (u v : V c.p.G) :
    c.p.G.joined c.installed u v ↔ c.p.G.joined (c.p.F ∪ c.p.data.complementary) u v := by
  let p := c.p
  let G := p.G
  let Q := p.Q
  let A := p.data.leaders
  have hGraph : Q.simpleMask p.data.complementary = Q.simpleMask A := by
    have hY : Q.induceEdges p.data.complementary univ = p.data.complementary := by simp [induceEdges]
    have hA : Q.induceEdges A univ = A := by simp [induceEdges]
    have hh := p.retained_complementary_graph univ
    rwa [hY,hA] at hh
  have hBankJoin (i j : V G) : G.joined (p.F ∪ p.data.complementary) i j ↔ G.joined (p.F ∪ A) i j := by
    rw [← G.componentGraph_joined,← G.componentGraph_joined]
    change Q.joined p.data.complementary _ _ ↔ Q.joined A _ _
    rw [← Q.simpleMask_joined,← Q.simpleMask_joined,hGraph]
  have hReverse : ∀ f ∈ c.core, G.joined (p.F ∪ A) (G.ends f).1 (G.ends f).2 := by
    intro f hf
    have hf' : ∃ e ∈ A, Q.unorderedEnds f = Q.unorderedEnds e := by
      rcases mem_union.mp hf with h | h
      · obtain ⟨e,rfl⟩ := c.chains.connectors_mem.mp h
        exact ⟨e.val,c.chains.leaders e.property,c.chains.choice_ends e⟩
      · obtain ⟨e,he,hBank⟩ := p.data.bank_double_owns c.doubled_leaders h
        have hEA := c.doubled_leaders he
        exact ⟨e,hEA,(p.data.same_bank_quotient_ends (p.data.leader_candidate hEA)
          (c.core_candidates hf) hBank).symm⟩
    obtain ⟨e,he,hEnds⟩ := hf'
    apply (G.componentGraph_joined p.F A _ _).mp
    have hJ : Q.joined A (Q.ends e).1 (Q.ends e).2 := Q.joined_of_mem he
    change Q.joined A (Q.ends f).1 (Q.ends f).2
    rcases (Q.simpleMask_ends_iff _ _ _).mp hEnds with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · exact h0.symm ▸ h1.symm ▸ hJ
    · exact h0.symm ▸ h1.symm ▸ Q.joined_symm hJ
  refine ⟨fun h => (hBankJoin u v).mpr (G.joined_by_replacing_labels hReverse h),fun h => ?_⟩
  have hQ : Q.joined A (G.componentRoot p.F u) (G.componentRoot p.F v) :=
    (G.componentGraph_joined p.F A u v).mpr ((hBankJoin u v).mp h)
  have hw := (G.componentGraph_joined p.F c.forest u v).mp (Q.joined_of_spans c.forest_spec.2.2.2 hQ)
  apply G.joined_by_replacing_labels _ hw
  intro e he
  have hL : (G.ends e).1 ∈ G.component p.F (G.ends e).1 := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
  have hR : (G.ends e).2 ∈ G.component p.F (G.ends e).2 := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
  exact ((G.robust_iff_erase c.installed _ _).mp (c.robust_on_forest_bank he _ (mem_union_left _ hL)
    _ (mem_union_right _ hR))).1

end WeightedECSS.Bank
