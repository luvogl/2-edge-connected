module

public import Solution.Banks.ChainCertificate
public import Solution.Banks.PathCoordinates
public import Solution.Banks.ChainWitnesses
import all Solution.Banks.ChainCertificate
import all Solution.Banks.ResidualBudget
import all Solution.Banks.BankScope
import all Solution.Banks.BankWeights
import all Solution.Banks.OptionSemantics
import all Solution.Banks.PathConnectors
import all Solution.Banks.QuotientEncoding
import all Solution.Banks.BankLeaders
import all Solution.Banks.ComplementaryLabels
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import Solution.Banks.DisjointPaths
import Solution.Banks.QuotientConnectivity
import Solution.Graph.Connectivity
import Solution.Graph.ShoreGraph
import Solution.Paths.InducedMask
import Mathlib.Tactic

/-! Form the residual chains and distinguish their internal labels from the interchain certificate. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private structure ChainPurchaseInput where
  problem : Problem
  unused : Shore problem.Q
  noLong : NoLongCycles (problem.Q.simpleMask (problem.Q.induceEdges problem.data.leaders unused))

private abbrev ChainPurchaseInput.p (c : ChainPurchaseInput) := c.problem

private def ChainPurchaseInput.residual (c : ChainPurchaseInput) : Edges c.p.Q :=
  c.p.Q.induceEdges c.p.data.leaders c.unused

private def ChainPurchaseInput.banks (c : ChainPurchaseInput) : Edges c.p.Q :=
  c.p.Q.prunedBanks c.residual

private theorem ChainPurchaseInput.residual_leaders (c : ChainPurchaseInput) : c.residual ⊆ c.p.data.leaders :=
  filter_subset _ _

private theorem ChainPurchaseInput.banks_leaders (c : ChainPurchaseInput) : c.banks ⊆ c.p.data.leaders :=
  (filter_subset _ _).trans c.residual_leaders

private def ChainPurchaseInput.chains (c : ChainPurchaseInput) : PathChoices := by
  refine ⟨c.p.data,c.banks,c.banks_leaders,?_⟩
  exact c.p.Q.pruned_banks_paths c.residual (c.p.data.quotient_leaders_injective.mono c.residual_leaders)
    c.noLong (fun e he => c.p.label_ends_ne (c.p.data.leader_candidate (c.residual_leaders he)))

private def ChainPurchaseInput.J (c : ChainPurchaseInput) : Edges c.p.G := c.chains.connectors

private def ChainPurchaseInput.oldPaths (c : ChainPurchaseInput) : Edges c.p.G := c.p.F ∪ c.J

private theorem ChainPurchaseInput.J_eligible (c : ChainPurchaseInput) :
    c.J ⊆ c.p.G.internal c.p.X (c.p.U.biUnion id) :=
  c.chains.connectors_eligible (fun _ h => (mem_filter.mp (c.p.eligible_children h)).1)

private theorem ChainPurchaseInput.J_forest (c : ChainPurchaseInput) : c.p.G.forest c.oldPaths :=
  c.chains.connectors_forest c.p.valid.1

private theorem ChainPurchaseInput.J_degree (c : ChainPurchaseInput) (v : V c.p.G) (hv : v ∈ c.p.U.biUnion id) :
    c.p.G.degree c.oldPaths v ≤ 2 :=
  c.chains.connectors_degree c.p.valid hv

private theorem ChainPurchaseInput.chain_count (c : ChainPurchaseInput) :
    ((c.p.G.bankChildren (workingChains c.p c.J) c.p.C).card : ℝ) ≤
      250 * (c.p.error + (c.unusedᶜ : Shore c.p.Q).card) :=
  c.p.residual_chain_bound c.unused c.noLong c.J c.chains.connectors_candidates c.chains.connector_graph

private def ChainPurchaseInput.intrachain (c : ChainPurchaseInput) : Edges c.p.G :=
  c.p.X.filter fun e => c.p.Q.joined c.banks (c.p.Q.ends e).1 (c.p.Q.ends e).2

private def ChainPurchaseInput.lo (c : ChainPurchaseInput) (e : E c.p.G) : ℕ :=
  min (c.p.Q.bankPathRank c.chains.paths (c.p.Q.ends e).1) (c.p.Q.bankPathRank c.chains.paths (c.p.Q.ends e).2)

private def ChainPurchaseInput.hi (c : ChainPurchaseInput) (e : E c.p.G) : ℕ :=
  c.p.Q.bankPathPosition c.chains.paths e

private def ChainPurchaseInput.available (c : ChainPurchaseInput) : Finset ℕ :=
  tripleCenters c.lo c.hi c.intrachain

private theorem ChainPurchaseInput.intrachain_joined (c : ChainPurchaseInput) {e : E c.p.G} (he : e ∈ c.intrachain) :
    c.p.G.joined c.oldPaths (c.p.G.ends e).1 (c.p.G.ends e).2 := by
  have hh := (mem_filter.mp he).2
  have hGraph : c.p.Q.simpleMask c.J = c.p.Q.simpleMask c.banks := c.chains.connector_graph
  rw [← c.p.Q.simpleMask_joined,← hGraph,c.p.Q.simpleMask_joined] at hh
  exact (c.p.G.componentGraph_joined c.p.F c.J _ _).mp hh

private theorem ChainPurchaseInput.intrachain_stays_after_split (c : ChainPurchaseInput) {e : E c.p.G}
    (he : e ∈ c.intrachain) : c.p.G.joined (scopedChains c.p c.J) (c.p.G.ends e).1 (c.p.G.ends e).2 := by
  let p := c.p
  let G := p.G
  let F := p.F
  let U := p.U.biUnion id
  let P := c.oldPaths
  have hU : p.U ⊆ G.components F := fun _ h => (mem_filter.mp (p.eligible_children h)).1
  have hScope : U ⊆ p.C := by
    intro w hw
    obtain ⟨D,hD,hw⟩ := mem_biUnion.mp hw
    exact (mem_filter.mp (p.eligible_children hD)).2 hw
  have hFC (f : E G) (hf : f ∈ F) : G.component F (G.ends f).1 = G.component F (G.ends f).2 :=
    (G.component_eq_iff _ _ _).mpr (G.joined_of_mem hf)
  have hFlat : G.cut P U = ∅ := by
    apply (G.cut_eq_empty_iff _ _).mpr
    intro f hf
    rcases mem_union.mp hf with hf | hf
    · rw [G.mem_biUnion_components_iff hU,G.mem_biUnion_components_iff hU,hFC f hf]
    · have hJ := mem_filter.mp (c.J_eligible hf)
      exact iff_of_true hJ.2.1 hJ.2.2
  have hSub : G.internal P U ⊆ scopedChains p c.J := by
    intro f hf
    obtain ⟨hf,hL,hR⟩ := mem_filter.mp hf
    refine mem_filter.mpr ⟨?_,hScope hL,hScope hR⟩
    rcases mem_union.mp hf with hf | hf
    · apply mem_union_left
      refine mem_sdiff.mpr ⟨hf,fun hR' => ?_⟩
      obtain ⟨D,hD,hm⟩ := mem_biUnion.mp hL
      have hh := (G.componentEnds (hU hD) hf).mp hm
      have hBad : f ∈ G.internal p.R D := mem_filter.mpr ⟨hR',hm,hh⟩
      rw [p.valid.2.2.2.2.2.2.2.2.2.1 D hD] at hBad
      exact notMem_empty _ hBad
    · exact mem_union_right _ hf
  let u := (G.ends e).1
  let v := (G.ends e).2
  have hJoin := c.intrachain_joined he
  have hNe := p.data.between e (mem_filter.mp he).1
  have hEnds (a b : V G) (hh : G.joined P a b) (hN : ¬ G.joined F a b) : a ∈ U := by
    let D := G.component F a
    have hD : D ∈ G.components F := (G.mem_components_iff _ _).mpr ⟨a,rfl⟩
    have ha : a ∈ D := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
    have hb : b ∉ D := fun h => hN ((G.mem_component_iff _ _ _).mp h)
    obtain ⟨f,hf⟩ := hh D ⟨ha,hb⟩
    have hfB := (G.mem_cut_iff _ _ _).mp hf
    have hfJ := (mem_union.mp hfB.1).resolve_left (fun h => hfB.2 (G.componentEnds hD h))
    have hj := mem_filter.mp (c.J_eligible hfJ)
    have hU' : D ∈ p.U := by
      by_cases hl : (G.ends f).1 ∈ D
      · exact (G.component_eq_of_mem hD hl) ▸ (G.mem_biUnion_components_iff hU _).mp hj.2.1
      · have hr : (G.ends f).2 ∈ D := by
          by_contra hn
          exact hfB.2 (iff_of_false hl hn)
        exact (G.component_eq_of_mem hD hr) ▸ (G.mem_biUnion_components_iff hU _).mp hj.2.2
    exact mem_biUnion.mpr ⟨D,hU',ha⟩
  exact G.joined_of_flat_internal hFlat hSub (hEnds u v hJoin hNe)
    (hEnds v u (G.joined_symm hJoin) (fun h => hNe (G.joined_symm h))) hJoin

private theorem ChainPurchaseInput.intrachain_card_banks (c : ChainPurchaseInput) :
    c.banks.card ≤ c.p.children.card := by
  let p := c.p
  have hn : 0 < p.roots.card := by
    rw [p.roots_card]
    have h : 4 ≤ p.children.card := p.valid.2.2.1
    omega
  have hS : c.banks ⊆ p.Q.internal univ p.roots := fun e he =>
    mem_filter.mpr ⟨mem_univ _,p.candidate_ends (p.data.leader_candidate (c.banks_leaders he))⟩
  let Q := p.Q.shoreGraph p.roots hn
  have hF : Q.forest c.banks := (p.Q.shoreGraph_forest p.roots hn hS).mpr c.chains.paths.1
  have h := Q.forest_card c.banks hF
  change _ + _ = p.roots.card at h
  rw [← p.roots_card]
  omega

end WeightedECSS.Bank
