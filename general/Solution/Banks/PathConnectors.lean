module

public import Solution.Banks.OptionSemantics
public import Solution.Banks.QuotientConnectivity
import all Solution.Banks.OptionSemantics
import all Solution.Banks.OptionEncoding
import all Solution.Banks.BankLeaders
import all Solution.Banks.QuotientEncoding
import all Solution.Banks.ComplementaryLabels
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import all Solution.Banks.TerminalChoices
import Solution.Banks.DoubledBank
import Solution.Graph.ComponentEdges
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! Lift the quotient path choices to physical connectors in the old forest. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private structure PathChoices where
  data : Data
  labels : Edges data.quotient
  leaders : labels ⊆ data.leaders
  paths : data.quotient.paths labels

private def PathChoices.sign (p : PathChoices) (e : E p.data.quotient) (s : Bool) : Bool :=
  sideSign ⟨p.data,e⟩ s

private def PathChoices.optionAt (p : PathChoices) (e : {e // e ∈ p.labels}) : OptionIndex :=
  ⟨⟨p.data,e.val⟩,p.data.leader_option (p.leaders e.property)⟩

private def PathChoices.choice (p : PathChoices) (e : {e // e ∈ p.labels}) : E p.data.input.G :=
  physicalOption (p.optionAt e) (p.data.quotient.connectorChoice p.paths p.sign e.val)

private def PathChoices.connectors (p : PathChoices) : Edges p.data.input.G :=
  p.labels.attach.image p.choice

private theorem PathChoices.choice_ends (p : PathChoices) (e : {e // e ∈ p.labels}) :
    p.data.quotient.unorderedEnds (p.choice e) = p.data.quotient.unorderedEnds e.val :=
  physical_option_quotient (p.optionAt e) _

private theorem PathChoices.choice_injective (p : PathChoices) : Function.Injective p.choice := by
  intro e f h
  apply Subtype.ext
  exact p.data.quotient_leaders_injective (p.leaders e.property) (p.leaders f.property)
    ((p.choice_ends e).symm.trans ((congrArg p.data.quotient.unorderedEnds h).trans (p.choice_ends f)))

private theorem PathChoices.connectors_card (p : PathChoices) : p.connectors.card = p.labels.card := by
  unfold connectors
  rw [card_image_of_injective _ p.choice_injective,card_attach]

private theorem PathChoices.connectors_mem (p : PathChoices) {f : E p.data.input.G} :
    f ∈ p.connectors ↔ ∃ e : {e // e ∈ p.labels}, p.choice e = f := by
  simp only [connectors,mem_image,mem_attach,true_and]

private theorem PathChoices.connectors_candidates (p : PathChoices) : p.connectors ⊆ p.data.input.X := by
  intro f hf
  obtain ⟨e,rfl⟩ := p.connectors_mem.mp hf
  exact physical_option_mem (p.optionAt e) _

private theorem PathChoices.connectors_eligible (p : PathChoices) (hU : p.data.input.U ⊆ p.data.input.G.components p.data.input.F) :
    p.connectors ⊆ p.data.input.G.internal p.data.input.X (p.data.input.U.biUnion id) := by
  intro f hf
  obtain ⟨e,rfl⟩ := p.connectors_mem.mp hf
  exact bank_equiv_preserves_eligible p.data hU (leader_eligible p.data (p.leaders e.property))
    (physical_option_mem (p.optionAt e) _) (physical_option_bank (p.optionAt e) _)

private theorem PathChoices.connectors_opposite (p : PathChoices) {f : E p.data.input.G} (hf : f ∈ p.connectors) :
    ∃ g ∈ p.data.input.X, p.data.input.G.oppositeChoices p.data.input.F f g := by
  obtain ⟨e,rfl⟩ := p.connectors_mem.mp hf
  have h := p.data.mate_ok e.val (p.optionAt e).property
  have hFlip : ∀ b : Bool, ∃ g ∈ p.data.input.X,
      p.data.input.G.oppositeChoices p.data.input.F (physicalOption (p.optionAt e) b) g := by
    intro b
    cases b
    · exact ⟨_,h.2.1,h.2.2⟩
    · refine ⟨_,h.1,h.2.2.1.symm,bank_equiv_symm h.2.2.2.1,?_⟩
      intro v hv
      let f := p.data.mate e.val (p.optionAt e).property
      change p.data.input.G.degree (p.data.input.F ∪ {f,e.val}) v ≤ 2
      change 0 < p.data.input.G.degree {f,e.val} v at hv
      rw [pair_comm f (e.val : E p.data.input.G)] at hv ⊢
      exact h.2.2.2.2 v hv
  exact hFlip _

private theorem PathChoices.connector_graph (p : PathChoices) :
    p.data.quotient.simpleMask p.connectors = p.data.quotient.simpleMask p.labels := by
  ext u v
  constructor
  · rintro ⟨hne,f,hf,hEnds⟩
    obtain ⟨e,rfl⟩ := p.connectors_mem.mp hf
    exact ⟨hne,e.val,e.property,(p.choice_ends e).symm.trans hEnds⟩
  · rintro ⟨hne,e,he,hEnds⟩
    exact ⟨hne,p.choice ⟨e,he⟩,p.connectors_mem.mpr ⟨⟨e,he⟩,rfl⟩,(p.choice_ends ⟨e,he⟩).trans hEnds⟩

private theorem PathChoices.connectors_forest (p : PathChoices) (hF : p.data.input.G.forest p.data.input.F) :
    p.data.input.G.forest (p.data.input.F ∪ p.connectors) := by
  let Q := p.data.quotient
  have hB := p.data.quotient_leaders_injective.mono p.leaders
  have hLB : ∀ e ∈ p.labels, (Q.ends e).1 ≠ (Q.ends e).2 :=
    fun e he => p.data.quotient_candidate_loopless (p.data.leader_candidate (p.leaders he))
  have hJ : Set.InjOn p.data.quotient.unorderedEnds (p.connectors : Set (E p.data.input.G)) := by
    intro e he f hf h
    obtain ⟨e,rfl⟩ := p.connectors_mem.mp he
    obtain ⟨f,rfl⟩ := p.connectors_mem.mp hf
    have hh := hB e.property f.property ((p.choice_ends e).symm.trans (h.trans (p.choice_ends f)))
    exact congrArg p.choice (Subtype.ext hh)
  have hLJ : ∀ e ∈ p.connectors, (Q.ends e).1 ≠ (Q.ends e).2 :=
    fun _ he => p.data.quotient_candidate_loopless (p.connectors_candidates he)
  apply p.data.input.G.forest_of_componentGraph _ _ hF
  change Q.forest p.connectors
  exact (Q.simpleMask_acyclic _ hJ hLJ).mp
    (p.connector_graph.symm ▸ (Q.simpleMask_acyclic _ hB hLB).mpr p.paths.1)

private theorem ends_eq_cross_iff (G : Graph) {e f : E G} (h : G.unorderedEnds e = G.unorderedEnds f) (S : Shore G) :
    (¬ ((G.ends e).1 ∈ S ↔ (G.ends e).2 ∈ S)) ↔ (¬ ((G.ends f).1 ∈ S ↔ (G.ends f).2 ∈ S)) := by
  rcases (G.simpleMask_ends_iff _ _ _).mp h with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · rw [hl,hr]
  · rw [hl,hr]
    exact not_congr ⟨Iff.symm,Iff.symm⟩

private theorem PathChoices.choice_crosses_child (p : PathChoices)
    (e : {e // e ∈ p.labels}) (v : V p.data.input.G) :
    p.choice e ∈ p.data.input.G.cut p.connectors (p.data.input.G.component p.data.input.F v) ↔
      e.val ∈ p.data.quotient.cut p.labels {p.data.input.G.componentRoot p.data.input.F v} := by
  rw [← p.data.input.G.componentGraph_cut_singleton]
  let Q := p.data.quotient
  change p.choice e ∈ Q.cut p.connectors _ ↔ e.val ∈ Q.cut p.labels _
  have hC : p.choice e ∈ p.connectors := p.connectors_mem.mpr ⟨e,rfl⟩
  refine ⟨fun h => (Q.mem_cut_iff _ _ _).mpr ⟨e.property,?_⟩,
    fun h => (Q.mem_cut_iff _ _ _).mpr ⟨hC,?_⟩⟩
  · exact (ends_eq_cross_iff Q (p.choice_ends e) _).mp ((Q.mem_cut_iff _ _ _).mp h).2
  · exact (ends_eq_cross_iff Q (p.choice_ends e) _).mpr ((Q.mem_cut_iff _ _ _).mp h).2

private theorem PathChoices.connector_cut_le_two (p : PathChoices) (v : V p.data.input.G) :
    (p.data.input.G.cut p.connectors (p.data.input.G.component p.data.input.F v)).card ≤ 2 := by
  let Q := p.data.quotient
  let S : Edges Q := Q.cut p.labels {p.data.input.G.componentRoot p.data.input.F v}
  let source := p.labels.attach.filter fun e => e.val ∈ S
  have hEq : source.image p.choice = p.data.input.G.cut p.connectors (p.data.input.G.component p.data.input.F v) := by
    ext f
    constructor
    · rintro hf
      obtain ⟨e,he,rfl⟩ := mem_image.mp hf
      exact (p.choice_crosses_child e v).mpr (mem_filter.mp he).2
    · intro hf
      obtain ⟨e,rfl⟩ := p.connectors_mem.mp ((p.data.input.G.mem_cut_iff _ _ _).mp hf).1
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_attach _ _,(p.choice_crosses_child e v).mp hf⟩,rfl⟩
  have hCard : source.card ≤ S.card :=
    card_le_card_of_injOn Subtype.val (fun _ he => (mem_filter.mp he).2)
      (fun _ _ _ _ h => Subtype.ext h)
  rw [← hEq,card_image_of_injective _ p.choice_injective]
  exact hCard.trans (p.paths.2 _)

private theorem inside_end_eq_of_incident (G : Graph) {F : Edges G} {e : E G} {v : V G}
    (h : e ∈ G.cut univ (G.component F v)) (hv : e ∈ G.cut univ {v}) :
    G.insideBankEnd (G.component F v) e = v := by
  have vv : v ∈ G.component F v := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
  have hh := ((G.mem_cut_iff _ _ _).mp hv).2
  have hc := ((G.mem_cut_iff _ _ _).mp h).2
  simp only [mem_singleton] at hh
  by_cases hl : (G.ends e).1 = v
  · simp [insideBankEnd,hl,vv]
  · have hr : (G.ends e).2 = v := by
      by_contra hn
      exact hh (iff_of_false hl hn)
    have hNo : (G.ends e).1 ∉ G.component F v := fun h => hc (iff_of_true h (hr ▸ vv))
    simp [insideBankEnd,hNo,hr]

private theorem cut_component_of_incident (G : Graph) {F J : Edges G} {f : E G} {v : V G}
    (hb : ¬ G.joined F (G.ends f).1 (G.ends f).2) (hf : f ∈ G.cut J {v}) :
    f ∈ G.cut J (G.component F v) := by
  have vv : v ∈ G.component F v := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
  obtain ⟨hf,hh⟩ := (G.mem_cut_iff _ _ _).mp hf
  simp only [mem_singleton] at hh
  refine (G.mem_cut_iff _ _ _).mpr ⟨hf,fun h => ?_⟩
  by_cases hl : (G.ends f).1 = v
  · rw [hl] at hb
    exact hb ((G.mem_component_iff _ _ _).mp (h.mp (hl ▸ vv)))
  · have hr : (G.ends f).2 = v := by
      by_contra hn
      exact hh (iff_of_false hl hn)
    rw [hr] at hb
    exact hb (G.joined_symm ((G.mem_component_iff _ _ _).mp (h.mpr (hr ▸ vv))))

private theorem PathChoices.connectors_degree (p : PathChoices)
    (h : p.data.input.G.bankInstance p.data.input.F p.data.input.X p.data.input.R
      p.data.input.C p.data.input.U (realPoint p.data.input.x))
    {v : V p.data.input.G} (hv : v ∈ p.data.input.U.biUnion id) :
    p.data.input.G.degree (p.data.input.F ∪ p.connectors) v ≤ 2 := by
  let G := p.data.input.G
  let F := p.data.input.F
  let Q := p.data.quotient
  let D := G.component F v
  let J := p.connectors
  have hD : D ∈ G.components F := (G.mem_components_iff _ _).mpr ⟨v,rfl⟩
  have hU : p.data.input.U ⊆ G.components F := fun _ hU => (mem_filter.mp (h.2.2.2.2.2.2.2.2.1 hU)).1
  have hDU : D ∈ p.data.input.U := (G.mem_biUnion_components_iff hU v).mp hv
  have hDPath := G.bank_instance_paths h hDU
  have hvD : v ∈ D := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
  have hOld : G.cut F {v} = G.cut (G.internal F D) {v} := by
    ext e
    simp only [G.mem_cut_iff,internal,mem_filter,mem_singleton]
    refine ⟨fun ⟨he,hc⟩ => ⟨⟨he,?_,?_⟩,hc⟩,fun h => ⟨h.1.1,h.2⟩⟩
    · by_cases hl : (G.ends e).1 = v
      · exact hl ▸ hvD
      · have hr : (G.ends e).2 = v := by
          by_contra hn
          exact hc (iff_of_false hl hn)
        exact (G.componentEnds hD he).mpr (hr ▸ hvD)
    · by_cases hr : (G.ends e).2 = v
      · exact hr ▸ hvD
      · have hl : (G.ends e).1 = v := by
          by_contra hn
          exact hc (iff_of_false hn hr)
        exact (G.componentEnds hD he).mp (hl ▸ hvD)
  have hLift {f : E G} (hf : f ∈ G.cut J {v}) : f ∈ G.cut J D :=
    cut_component_of_incident G (p.data.between f (p.connectors_candidates ((G.mem_cut_iff _ _ _).mp hf).1)) hf
  have hDeg : G.degree F v ≤ 2 := by
    rw [degree,hOld]
    exact hDPath.2 v
  change G.degree (F ∪ J) v ≤ 2
  rw [degree,G.cut_union]
  by_cases hCard : 1 < D.card
  · by_cases hInc : (G.cut J {v}).Nonempty
    · have hAux (f : E G) (hf : f ∈ G.cut J {v}) :
          ∃ e : {e // e ∈ p.labels}, p.choice e = f ∧
            e.val ∈ Q.cut p.labels {G.componentRoot F v} ∧
            (p.sign e.val (Q.connectorSideAt e.val (G.componentRoot F v)) ^^ Q.connectorChoice p.paths p.sign e.val) =
              positionSign G F D v ∧ G.degree F v ≤ 1 := by
        obtain ⟨e,hEq⟩ := p.connectors_mem.mp ((G.mem_cut_iff _ _ _).mp hf).1
        have hCross := (p.choice_crosses_child e v).mp (hEq.symm ▸ hLift hf)
        have hRep : e.val ∈ G.cut univ D := by
          rw [← G.componentGraph_cut_singleton]
          exact Q.cut_mono (subset_univ _) _ hCross
        have hEnd := inside_end_eq_of_incident G (G.cut_mono (subset_univ _) _ (hLift hf))
          (G.cut_mono (subset_univ _) _ hf)
        have hSig := physical_option_sign (p.optionAt e) (Q.connectorChoice p.paths p.sign e.val) hCard hDPath hRep
        have hDegree := physical_option_local_terminals (p.optionAt e) (Q.connectorChoice p.paths p.sign e.val) hD hRep
        change G.insideBankEnd D f = v at hEnd
        change positionSign G F D (G.insideBankEnd D (p.choice e)) =
          (p.sign e.val (Q.connectorSideAt e.val (G.componentRoot F v)) ^^ Q.connectorChoice p.paths p.sign e.val) at hSig
        change G.degree F (G.insideBankEnd D (p.choice e)) ≤ 1 at hDegree
        rw [hEq,hEnd] at hSig hDegree
        exact ⟨e,hEq,hCross,hSig.symm,hDegree⟩
      have hOne : (G.cut J {v}).card ≤ 1 := by
        apply card_le_one.mpr
        intro f hf g hg
        obtain ⟨e,hfEq,he,heSign,_⟩ := hAux f hf
        obtain ⟨e',hgEq,he',he'Sign,_⟩ := hAux g hg
        have hEq : e.val = e'.val := by
          by_contra hNe
          exact Q.internal_connector_signs p.paths p.sign he he' hNe (heSign.trans he'Sign.symm)
        exact hfEq.symm.trans ((congrArg p.choice (Subtype.ext hEq)).trans hgEq)
      obtain ⟨f,hf⟩ := hInc
      have hOldOne := (hAux f hf).choose_spec.2.2.2
      exact (card_union_le _ _).trans (Nat.add_le_add hOldOne hOne)
    · rw [not_nonempty_iff_eq_empty.mp hInc,union_empty]
      exact hDeg
  · have hEq : D = {v} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hvD) (by rw [card_singleton]; omega)).symm
    rw [← hEq,G.cut_component,empty_union]
    exact p.connector_cut_le_two v

end WeightedECSS.Bank
