module

public import Solution.Banks.ChainTriplePlan
public import Solution.Banks.ProtectedMerger
public import Solution.Banks.CyclePurchaseCore
import all Solution.Banks.ChainTriplePlan
import all Solution.Banks.PathPurchaseData
import all Solution.Banks.CyclePurchaseCore
import all Solution.Banks.ProtectedMerger
import all Solution.Banks.BankWeights
import all Solution.Banks.PathConnectors
import all Solution.Banks.ConnectorRoutes
import all Solution.Banks.QuotientEncoding
import all Solution.Banks.ComplementaryLabels
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import Solution.Banks.PathProtection
import Solution.Graph.Connectivity
import Solution.Graph.ForestPaths
import Mathlib.Tactic

/-! A label is absorbed when every bank on its route absorbs its two old children. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private def ChainPurchaseInput.bankShore (c : ChainPurchaseInput) (e : E c.p.G) : Shore c.p.G :=
  c.p.G.component c.p.F (c.p.G.ends e).1 ∪ c.p.G.component c.p.F (c.p.G.ends e).2

private def ChainPurchaseInput.absorbedBank (c : ChainPurchaseInput) (A : Edges c.p.G) (e : E c.p.G) : Prop :=
  ∀ u ∈ c.bankShore e, ∀ v ∈ c.bankShore e, c.p.G.robust A u v

private theorem ChainPurchaseInput.connector_shore (c : ChainPurchaseInput) (e : {e // e ∈ c.banks}) :
    c.bankShore (c.chains.choice e) = c.bankShore e.val :=
  c.p.bank_shore_eq_of_ends (c.chains.choice_ends e)

private theorem ChainPurchaseInput.child_subset_connector_shore (c : ChainPurchaseInput)
    {D : Shore c.p.G} (hD : D ∈ c.p.G.components c.p.F) (e : {e // e ∈ c.banks})
    (he : c.chains.choice e ∈ c.p.G.cut c.J D) :
    D ⊆ c.bankShore e.val := by
  rw [← c.connector_shore e]
  rcases c.p.G.child_of_cut_end hD he with h | h <;> rw [h] <;> first | exact subset_union_left | exact subset_union_right

private theorem ChainPurchaseInput.route_absorbed (c : ChainPurchaseInput) {A : Edges c.p.G}
    {e : E c.p.G} (he : e ∈ c.intrachain)
    (hBank : ∀ f ∈ c.p.Q.path c.banks (c.p.Q.ends e).1 (c.p.Q.ends e).2, c.absorbedBank A f) :
    c.p.G.protectedLabel A e := by
  let G := c.p.G
  let F := c.p.F
  let u := (G.ends e).1
  let v := (G.ends e).2
  let W := G.path c.oldPaths u v
  have hh := G.path_connected c.J_forest (c.intrachain_joined he)
  apply G.robust_of_protected_route hh.1
  intro f hf
  have hfP := G.path_subset _ _ _ hf
  rcases mem_union.mp hfP with hfF | hfJ
  · let D := G.component F (G.ends f).1
    have hD : D ∈ G.components F := (G.mem_components_iff _ _).mpr ⟨_,rfl⟩
    have hL : (G.ends f).1 ∈ D := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
    have hR := (G.componentEnds hD hfF).mp hL
    have hNe := c.p.data.between e (mem_filter.mp he).1
    have hCut : (G.cut W D).Nonempty := by
      by_cases hu : u ∈ D
      · have hv : v ∉ D := fun h => hNe (G.joined_mono (fun _ hf => (G.mem_componentEdges.mp hf).1)
          (G.joined_componentEdges_of_mem hD hu h))
        exact hh.1 D ⟨hu,hv⟩
      · exact G.joined_symm (hh.2 f hf).1 D ⟨hL,hu⟩
    obtain ⟨g,hg⟩ := hCut
    obtain ⟨hgW,hCross⟩ := (G.mem_cut_iff _ _ _).mp hg
    have hgJ := (mem_union.mp (G.path_subset _ _ _ hgW)).resolve_left (fun h => hCross (G.componentEnds hD h))
    obtain ⟨j,hj⟩ := c.chains.connectors_mem.mp hgJ
    have hRoute : j.val ∈ c.p.Q.path c.banks (c.p.Q.ends e).1 (c.p.Q.ends e).2 :=
      (c.chains.connector_route j u v).mp (hj.symm ▸ hgW)
    have hjCut : c.chains.choice j ∈ G.cut c.J D := (G.mem_cut_iff _ _ _).mpr
      ⟨c.chains.connectors_mem.mpr ⟨j,rfl⟩,hj.symm ▸ hCross⟩
    have hD' := c.child_subset_connector_shore hD j hjCut
    exact hBank j.val hRoute _ (hD' hL) _ (hD' hR)
  · obtain ⟨j,hj⟩ := c.chains.connectors_mem.mp hfJ
    have hRoute : j.val ∈ c.p.Q.path c.banks (c.p.Q.ends e).1 (c.p.Q.ends e).2 :=
      (c.chains.connector_route j u v).mp (hj.symm ▸ hf)
    have hS : c.bankShore f = c.bankShore j.val := hj ▸ c.connector_shore j
    have hfL : (G.ends f).1 ∈ c.bankShore f := mem_union_left _ ((G.mem_component_iff _ _ _).mpr (G.joined_refl _ _))
    have hfR : (G.ends f).2 ∈ c.bankShore f := mem_union_right _ ((G.mem_component_iff _ _ _).mpr (G.joined_refl _ _))
    exact hBank j.val hRoute _ (hS ▸ hfL) _ (hS ▸ hfR)

end WeightedECSS.Bank
