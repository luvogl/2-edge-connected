module

public import Solution.Banks.ConnectorRoutes
import all Solution.Banks.ConnectorRoutes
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
import Solution.Graph.PathComponents
import Solution.Graph.RestrictedComponents
import Mathlib.Tactic

/-! A route through both banks incident to an old child contains the whole old path. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem old_terminal_path {F : Edges G} {D : Shore G} (hD : D ∈ G.components F)
    (hPath : G.paths (G.internal F D)) {u v : V G} (hu : u ∈ D) (hv : v ∈ D)
    (hne : u ≠ v) (huDeg : G.degree F u ≤ 1) (hvDeg : G.degree F v ≤ 1) :
    G.path (G.internal F D) u v = G.internal F D := by
  let A := G.internal F D
  have hC : G.component A u = D := by
    rw [G.component_internal (Subset.rfl : F ⊆ F) hD,ite_eq_left hu,G.component_eq_of_mem hD hu]
  have hDA : D ∈ G.components A := (G.mem_components_iff _ _).mpr ⟨u,hC⟩
  have hE : G.componentEdges A D = A := by
    rw [← G.internal_component_eq hDA]
    exact filter_eq_self.mpr fun _ he => (mem_filter.mp he).2
  have hJ := G.joined_mono (fun _ he => (G.mem_componentEdges.mp he).1)
    (G.joined_componentEdges_of_mem hDA hu hv)
  have hA : A.Nonempty := (hJ {u} ⟨mem_singleton_self _,by simp [hne.symm]⟩).mono (filter_subset _ _)
  have hU1 : G.degree A u = 1 := by
    have huLow := card_pos.mpr (hJ {u} ⟨mem_singleton_self _,by simp [hne.symm]⟩)
    have huHigh := (G.degree_mono (filter_subset _ _ : A ⊆ F) u).trans huDeg
    change 0 < G.degree A u at huLow
    change G.degree A u ≤ 1 at huHigh
    omega
  have hV1 : G.degree A v = 1 := by
    have hvLow := card_pos.mpr (G.joined_symm hJ {v} ⟨mem_singleton_self _,by simp [hne]⟩)
    have hvHigh := (G.degree_mono (filter_subset _ _ : A ⊆ F) v).trans hvDeg
    change 0 < G.degree A v at hvLow
    change G.degree A v ≤ 1 at hvHigh
    omega
  let T := D.filter (fun t => G.degree A t = 1)
  have hT : T.card = 2 := G.component_degree_one_count hPath hDA (hE.symm ▸ hA)
  have huT : u ∈ T := mem_filter.mpr ⟨hu,hU1⟩
  have hvT : v ∈ T := mem_filter.mpr ⟨hv,hV1⟩
  have hEq : ({u,v} : Shore G) = T :=
    eq_of_subset_of_card_le (insert_subset huT (singleton_subset_iff.mpr hvT)) (hT.trans (card_pair hne).symm).le
  obtain ⟨r,hr,s,hs,hrs,hrd,hsd,hRoute⟩ := G.component_is_path hPath hDA (hE.symm ▸ hA)
  have hrT : r ∈ T := mem_filter.mpr ⟨hr,hrd⟩
  have hsT : s ∈ T := mem_filter.mpr ⟨hs,hsd⟩
  rw [← hEq] at hrT hsT
  simp only [mem_insert,mem_singleton] at hrT hsT
  change G.path A u v = A
  rcases hrT with rfl | rfl <;> rcases hsT with rfl | rfl
  · exact (hrs rfl).elim
  · exact hRoute.trans hE
  · rw [G.path_symm]
    exact hRoute.trans hE
  · exact (hrs rfl).elim

end WeightedECSS.Graph

namespace WeightedECSS.Bank

private theorem PathChoices.eligible_at (p : PathChoices)
    (hU : p.data.input.U ⊆ p.data.input.G.components p.data.input.F)
    (e : {e // e ∈ p.labels}) {v : V p.data.input.G}
    (he : e.val ∈ p.data.quotient.cut p.labels {p.data.input.G.componentRoot p.data.input.F v}) :
    p.data.input.G.component p.data.input.F v ∈ p.data.input.U := by
  let G := p.data.input.G
  let F := p.data.input.F
  let D := G.component F v
  have hD : D ∈ G.components F := (G.mem_components_iff _ _).mpr ⟨v,rfl⟩
  have hCross : p.choice e ∈ G.cut univ D :=
    G.cut_mono (subset_univ _) _ ((p.choice_crosses_child e v).mpr he)
  have hInside := G.insideBankEnd_mem hCross
  have hh := p.connectors_eligible hU (p.connectors_mem.mpr ⟨e,rfl⟩)
  have hEligible : G.insideBankEnd D (p.choice e) ∈ p.data.input.U.biUnion id := by
    obtain ⟨_,hL,hR⟩ := mem_filter.mp hh
    unfold insideBankEnd
    split <;> assumption
  have hh := (G.mem_biUnion_components_iff hU _).mp hEligible
  rw [G.component_eq_of_mem hD hInside] at hh
  exact hh

private theorem PathChoices.child_on_route (p : PathChoices)
    (h : p.data.input.G.bankInstance p.data.input.F p.data.input.X p.data.input.R
      p.data.input.C p.data.input.U (realPoint p.data.input.x))
    {v : V p.data.input.G} {e f : {e // e ∈ p.labels}}
    (he : e.val ∈ p.data.quotient.cut p.labels {p.data.input.G.componentRoot p.data.input.F v})
    (hf : f.val ∈ p.data.quotient.cut p.labels {p.data.input.G.componentRoot p.data.input.F v})
    (hn : e.val ≠ f.val) {r s : V p.data.input.G}
    (heR : p.choice e ∈ p.data.input.G.path (p.data.input.F ∪ p.connectors) r s)
    (hfR : p.choice f ∈ p.data.input.G.path (p.data.input.F ∪ p.connectors) r s) :
    ∀ z ∈ p.data.input.G.component p.data.input.F v,
      p.data.input.G.joined (p.data.input.G.path (p.data.input.F ∪ p.connectors) r s) r z := by
  let G := p.data.input.G
  let F := p.data.input.F
  let D := G.component F v
  let T := F ∪ p.connectors
  let W := G.path T r s
  let x := G.insideBankEnd D (p.choice e)
  let y := G.insideBankEnd D (p.choice f)
  have hD : D ∈ G.components F := (G.mem_components_iff _ _).mpr ⟨v,rfl⟩
  have hForest := p.connectors_forest h.1
  have hJ := (mem_filter.mp heR).2.1
  have hRoute := G.path_connected hForest hJ
  have hx : G.joined W r x := by
    unfold x insideBankEnd
    split
    · exact (hRoute.2 _ heR).1
    · exact (hRoute.2 _ heR).2
  have hy : G.joined W r y := by
    unfold y insideBankEnd
    split
    · exact (hRoute.2 _ hfR).1
    · exact (hRoute.2 _ hfR).2
  by_cases hCard : 1 < D.card
  · have hU : p.data.input.U ⊆ G.components F :=
      fun _ hU => (mem_filter.mp (h.2.2.2.2.2.2.2.2.1 hU)).1
    have hDU := p.eligible_at hU e he
    have hP := G.bank_instance_paths h hDU
    obtain ⟨hxD,hyD,hxy,hxd,hyd⟩ := p.two_terminals_used h he hf hn hCard
    have hA := G.old_terminal_path hD hP hxD hyD hxy hxd hyd
    have hSub : G.internal F D ⊆ T := (filter_subset _ _).trans subset_union_left
    have hJoin : G.joined (G.internal F D) x y := by
      rw [G.internal_component_eq hD]
      exact G.joined_componentEdges_of_mem hD hxD hyD
    have hRouteEq := G.path_eq_of_forest_extension hP.1 hForest hSub hJoin
    have hOldRoute : G.internal F D ⊆ W := by
      rw [← hA,hRouteEq]
      exact G.path_subset_of_joined (G.path_subset _ _ _) (G.joined_trans (G.joined_symm hx) hy)
    intro z hz
    refine G.joined_trans hx (G.joined_mono hOldRoute ?_)
    rw [G.internal_component_eq hD]
    exact G.joined_componentEdges_of_mem hD hxD hz
  · have hvD : v ∈ D := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
    have hEq : D = {v} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hvD) (by rw [card_singleton]; omega)).symm
    have hxD : x ∈ D := G.insideBankEnd_mem (G.cut_mono (subset_univ _) _ ((p.choice_crosses_child e v).mpr he))
    intro z hz
    have hEq' : x = z := (mem_singleton.mp (hEq ▸ hxD)).trans (mem_singleton.mp (hEq ▸ hz)).symm
    exact hEq' ▸ hx

end WeightedECSS.Bank
