module

public import Solution.Banks.ChildRoutes
public import Solution.Banks.BankWeights
import all Solution.Banks.ChildRoutes
import all Solution.Banks.BankWeights
import all Solution.Banks.PathConnectors
import all Solution.Banks.OptionSemantics
import all Solution.Banks.OptionEncoding
import all Solution.Banks.BankLeaders
import all Solution.Banks.QuotientEncoding
import all Solution.Banks.ComplementaryLabels
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import Solution.Banks.DoubledBank
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! Buy both stored physical labels on a set of bank representatives. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private def Data.alternate (a : Data) (e : E a.input.G) : E a.input.G :=
  if h : e ∈ a.options then a.mate e h else e

private def Data.doubleBanks (a : Data) (S : Edges a.input.G) : Edges a.input.G :=
  S ∪ S.image a.alternate

private theorem Data.alternate_option (a : Data) {e : E a.input.G} (he : e ∈ a.options) :
    a.alternate e = a.mate e he := by simp only [Data.alternate,he,dite_true]

private theorem Data.bank_double_cost (a : Data) (S : Edges a.input.G) :
    (a.doubleBanks S).card ≤ 2*S.card := by
  have hh := card_union_le S (S.image a.alternate)
  have hc := card_image_le (s := S) (f := a.alternate)
  unfold Data.doubleBanks
  omega

private theorem Data.bank_double_candidates (a : Data) {S : Edges a.input.G} (hS : S ⊆ a.leaders) :
    a.doubleBanks S ⊆ a.input.X := by
  intro e he
  rcases mem_union.mp he with he | he
  · exact a.leader_candidate (hS he)
  · obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    have hOpt := a.leader_option (hS hf)
    rw [a.alternate_option hOpt]
    exact (a.mate_ok f hOpt).2.1

private theorem Data.bank_double_owns (a : Data) {S : Edges a.input.G} (hS : S ⊆ a.leaders)
    {e : E a.input.G} (he : e ∈ a.doubleBanks S) :
    ∃ f ∈ S, a.input.G.sameLocalBank a.input.F f e := by
  rcases mem_union.mp he with he | he
  · exact ⟨e,he,fun _ _ => Iff.rfl⟩
  · obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    have hOpt := a.leader_option (hS hf)
    rw [a.alternate_option hOpt]
    exact ⟨f,hf,(a.mate_ok f hOpt).2.2.2.1⟩

private theorem Data.owns_pair (a : Data) {S : Edges a.input.G} (hS : S ⊆ a.leaders)
    {e : E a.input.G} (he : e ∈ S) :
    ({e,a.mate e (a.leader_option (hS he))} : Edges a.input.G) ⊆ a.doubleBanks S := by
  apply insert_subset (mem_union_left _ he)
  apply singleton_subset_iff.mpr
  rw [← a.alternate_option (a.leader_option (hS he))]
  exact mem_union_right _ (mem_image_of_mem _ he)

private theorem Problem.doubled_robust (p : Problem) {S : Edges p.G} (hS : S ⊆ p.data.leaders)
    {e : E p.G} (he : e ∈ S) :
    ∀ u ∈ p.G.component p.F (p.G.ends e).1 ∪ p.G.component p.F (p.G.ends e).2,
      ∀ v ∈ p.G.component p.F (p.G.ends e).1 ∪ p.G.component p.F (p.G.ends e).2,
        p.G.robust (p.F ∪ p.data.doubleBanks S) u v := by
  let G := p.G
  let F := p.F
  let D := G.component F (G.ends e).1
  let W := G.component F (G.ends e).2
  have hD : D ∈ G.components F := (G.mem_components_iff _ _).mpr ⟨_,rfl⟩
  have hW : W ∈ G.components F := (G.mem_components_iff _ _).mpr ⟨_,rfl⟩
  have hBetween := p.data.between e (p.data.leader_candidate (hS he))
  have hNe : D ≠ W := fun he => hBetween ((G.component_eq_iff _ _ _).mp he)
  have hElig := mem_filter.mp (leader_eligible p.data (hS he))
  have hU : p.U ⊆ G.components F := fun _ h => (mem_filter.mp (p.eligible_children h)).1
  have hDU : D ∈ p.U := (G.mem_biUnion_components_iff hU _).mp hElig.2.1
  have hWU : W ∈ p.U := (G.mem_biUnion_components_iff hU _).mp hElig.2.2
  have hParts : e ∈ G.betweenParts D W := by
    refine mem_inter.mpr ⟨(G.bankEndpoint_cut_iff hD hBetween).mpr (Or.inl rfl),
      (G.bankEndpoint_cut_iff hW hBetween).mpr (Or.inr rfl)⟩
  let hOpt := p.data.leader_option (hS he)
  let f := p.data.mate e hOpt
  have hOpp := (p.data.mate_ok e hOpt).2.2
  have hCover (u v : V G) (hu : u ∈ D ∪ W) (hv : v ∈ D ∪ W) :=
    G.doubled_bank_robust p.valid.1 hD hW hNe (G.bank_instance_paths p.valid hDU)
      (G.bank_instance_paths p.valid hWU) hParts hOpp u hu v hv
  intro u hu v hv
  exact G.robust_mono (union_subset_union Subset.rfl (p.data.owns_pair hS he)) (hCover u v hu hv)

private theorem PathChoices.augmented_double_cost (p : PathChoices) {S : Edges p.data.input.G}
    (hS : S ⊆ p.labels) : (p.connectors ∪ p.data.doubleBanks S).card ≤ p.labels.card + S.card := by
  let a := p.data
  let other (e : E a.input.G) :=
    if h : e ∈ p.labels then
      physicalOption (p.optionAt ⟨e,h⟩) (!a.quotient.connectorChoice p.paths p.sign e)
    else e
  have hPair (f : E a.input.G) (hf : f ∈ S) :
      ({f,a.alternate f} : Edges a.input.G) = {p.choice ⟨f,hS hf⟩,other f} := by
    let e : {e // e ∈ p.labels} := ⟨f,hS hf⟩
    have hAlt := a.alternate_option (p.optionAt e).property
    change a.alternate f = a.mate f (p.optionAt e).property at hAlt
    have hOther : other f = physicalOption (p.optionAt e) (!a.quotient.connectorChoice p.paths p.sign f) :=
      dif_pos (hS hf)
    rw [hOther,hAlt]
    change {f,a.mate f (p.optionAt e).property} =
      {physicalOption (p.optionAt e) (a.quotient.connectorChoice p.paths p.sign f),
        physicalOption (p.optionAt e) (!a.quotient.connectorChoice p.paths p.sign f)}
    cases a.quotient.connectorChoice p.paths p.sign f
    · rfl
    · exact pair_comm _ _
  have hSub : p.connectors ∪ a.doubleBanks S ⊆ p.connectors ∪ S.image other := by
    intro f hf
    rcases mem_union.mp hf with hf | hf
    · exact mem_union_left _ hf
    · have hm : ∃ e ∈ S, f ∈ ({e,a.alternate e} : Edges a.input.G) := by
        rcases mem_union.mp hf with hf | hf
        · exact ⟨f,hf,mem_insert_self _ _⟩
        · obtain ⟨e,he,rfl⟩ := mem_image.mp hf
          exact ⟨e,he,mem_insert_of_mem (mem_singleton_self _)⟩
      obtain ⟨e,he,hf⟩ := hm
      rw [hPair e he] at hf
      rcases mem_insert.mp hf with hf | hf
      · exact mem_union_left _ (p.connectors_mem.mpr ⟨⟨e,hS he⟩,hf.symm⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨e,he,(mem_singleton.mp hf).symm⟩)
  exact (card_le_card hSub).trans ((card_union_le _ _).trans
    (by rw [p.connectors_card]; exact Nat.add_le_add_left card_image_le _))

end WeightedECSS.Bank
