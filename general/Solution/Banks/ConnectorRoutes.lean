module

public import Solution.Banks.PathConnectors
public import Solution.Banks.PathProtection
import all Solution.Banks.PathConnectors
import all Solution.Banks.OptionSemantics
import all Solution.Banks.OptionEncoding
import all Solution.Banks.BankLeaders
import all Solution.Banks.QuotientEncoding
import all Solution.Banks.ComplementaryLabels
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import all Solution.Banks.TerminalChoices
import Solution.Banks.DoubledBank
import Solution.Graph.Connectivity
import Solution.Graph.ForestPaths
import Solution.Paths.PieceStructure
import Mathlib.Tactic

/-! A route on an opened bank chain uses the same connectors before and after projection. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private theorem PathChoices.connectors_disjoint_old (p : PathChoices) : Disjoint p.data.input.F p.connectors := by
  apply disjoint_left.mpr
  intro e he hf
  exact p.data.between e (p.connectors_candidates hf) (p.data.input.G.joined_of_mem he)

private theorem PathChoices.erased_connector_graph (p : PathChoices) (e : {e // e ∈ p.labels}) :
    p.data.quotient.simpleMask (p.connectors.erase (p.choice e)) =
      p.data.quotient.simpleMask (p.labels.erase e.val) := by
  ext u v
  constructor
  · rintro ⟨hne,f,hf,hEnds⟩
    obtain ⟨hNe,hf⟩ := mem_erase.mp hf
    obtain ⟨g,rfl⟩ := p.connectors_mem.mp hf
    exact ⟨hne,g.val,mem_erase.mpr ⟨fun h => hNe (congrArg p.choice (Subtype.ext h)),g.property⟩,
      (p.choice_ends g).symm.trans hEnds⟩
  · rintro ⟨hne,f,hf,hEnds⟩
    obtain ⟨hNe,hf⟩ := mem_erase.mp hf
    let g : {f // f ∈ p.labels} := ⟨f,hf⟩
    exact ⟨hne,p.choice g,mem_erase.mpr ⟨fun h => hNe (congrArg Subtype.val (p.choice_injective h)),
      p.connectors_mem.mpr ⟨g,rfl⟩⟩,(p.choice_ends g).trans hEnds⟩

private theorem PathChoices.connector_route (p : PathChoices) (e : {e // e ∈ p.labels}) (u v : V p.data.input.G) :
    p.choice e ∈ p.data.input.G.path (p.data.input.F ∪ p.connectors) u v ↔
      e.val ∈ p.data.quotient.path p.labels
        (p.data.input.G.componentRoot p.data.input.F u) (p.data.input.G.componentRoot p.data.input.F v) := by
  let G := p.data.input.G
  let F := p.data.input.F
  let Q := p.data.quotient
  let r := G.componentRoot F u
  let s := G.componentRoot F v
  have he : p.choice e ∈ p.connectors := p.connectors_mem.mpr ⟨e,rfl⟩
  have hF : p.choice e ∉ F := fun hf => disjoint_left.mp p.connectors_disjoint_old hf he
  have hErase : (F ∪ p.connectors).erase (p.choice e) = F ∪ (p.connectors.erase (p.choice e)) := by
    ext f
    simp only [mem_erase,mem_union]
    by_cases h : f = p.choice e <;> simp [h,hF]
  have hQ : G.joined (F ∪ p.connectors) u v ↔ Q.joined p.labels r s := by
    rw [← G.componentGraph_joined,← Q.simpleMask_joined,← Q.simpleMask_joined,p.connector_graph]
  have hQ' : G.joined ((F ∪ p.connectors).erase (p.choice e)) u v ↔ Q.joined (p.labels.erase e.val) r s := by
    rw [hErase,← G.componentGraph_joined,← Q.simpleMask_joined,← Q.simpleMask_joined,p.erased_connector_graph]
  change p.choice e ∈ G.path (F ∪ p.connectors) u v ↔ e.val ∈ Q.path p.labels r s
  rw [path,path,mem_filter,mem_filter,hQ,hQ']
  simp only [e.property,mem_union_right F he,true_and]

private theorem PathChoices.two_terminals_used (p : PathChoices)
    (h : p.data.input.G.bankInstance p.data.input.F p.data.input.X p.data.input.R
      p.data.input.C p.data.input.U (realPoint p.data.input.x))
    {v : V p.data.input.G} {e f : {e // e ∈ p.labels}}
    (he : e.val ∈ p.data.quotient.cut p.labels {p.data.input.G.componentRoot p.data.input.F v})
    (hf : f.val ∈ p.data.quotient.cut p.labels {p.data.input.G.componentRoot p.data.input.F v})
    (hn : e.val ≠ f.val) (hNon : 1 < (p.data.input.G.component p.data.input.F v).card) :
    let G := p.data.input.G
    let F := p.data.input.F
    let D := G.component F v
    let u := G.insideBankEnd D (p.choice e)
    let w := G.insideBankEnd D (p.choice f)
    u ∈ D ∧ w ∈ D ∧ u ≠ w ∧ G.degree F u ≤ 1 ∧ G.degree F w ≤ 1 := by
  let G := p.data.input.G
  let F := p.data.input.F
  let Q := p.data.quotient
  let D := G.component F v
  have hD : D ∈ G.components F := (G.mem_components_iff _ _).mpr ⟨v,rfl⟩
  have hU : p.data.input.U ⊆ G.components F := fun _ hU => (mem_filter.mp (h.2.2.2.2.2.2.2.2.1 hU)).1
  have hCross (g : {g // g ∈ p.labels})
      (hg : g.val ∈ Q.cut p.labels {G.componentRoot F v}) :
      g.val ∈ G.cut univ D ∧ p.choice g ∈ G.cut univ D := by
    refine ⟨?_,G.cut_mono (subset_univ _) _ ((p.choice_crosses_child g v).mpr hg)⟩
    rw [← G.componentGraph_cut_singleton]
    exact Q.cut_mono (subset_univ _) _ hg
  have heC := hCross e he
  have hfC := hCross f hf
  have hU' : D ∈ p.data.input.U := by
    have hh := p.connectors_eligible hU (p.connectors_mem.mpr ⟨e,rfl⟩)
    have hPos := G.insideBankEnd_mem heC.2
    have hEligible : G.insideBankEnd D (p.choice e) ∈ p.data.input.U.biUnion id := by
      have hh := mem_filter.mp hh
      unfold insideBankEnd
      split <;> first | exact hh.2.1 | exact hh.2.2
    have hh := (G.mem_biUnion_components_iff hU _).mp hEligible
    exact (G.component_eq_of_mem hD hPos) ▸ hh
  have hDP := G.bank_instance_paths h hU'
  have heSig := physical_option_sign (p.optionAt e) (Q.connectorChoice p.paths p.sign e.val) hNon hDP heC.1
  have hfSig := physical_option_sign (p.optionAt f) (Q.connectorChoice p.paths p.sign f.val) hNon hDP hfC.1
  have hNe := Q.internal_connector_signs p.paths p.sign he hf hn
  have hPosNe : G.insideBankEnd D (p.choice e) ≠ G.insideBankEnd D (p.choice f) := by
    intro hEq
    change positionSign G F D (G.insideBankEnd D (p.choice e)) =
      (p.sign e.val (Q.connectorSideAt e.val (G.componentRoot F v)) ^^ Q.connectorChoice p.paths p.sign e.val) at heSig
    change positionSign G F D (G.insideBankEnd D (p.choice f)) =
      (p.sign f.val (Q.connectorSideAt f.val (G.componentRoot F v)) ^^ Q.connectorChoice p.paths p.sign f.val) at hfSig
    rw [hEq] at heSig
    exact hNe (heSig.symm.trans hfSig)
  exact ⟨G.insideBankEnd_mem heC.2,G.insideBankEnd_mem hfC.2,hPosNe,
    physical_option_local_terminals (p.optionAt e) _ hD heC.1,
    physical_option_local_terminals (p.optionAt f) _ hD hfC.1⟩

end WeightedECSS.Bank
