module

public import Solution.Banks.BankWeights
public import Solution.Banks.PrunedBounds
public import Solution.Graph.RestrictedComponents
import all Solution.Banks.BankWeights
import all Solution.Banks.QuotientEncoding
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! Compare component counts inside the merger as labels are removed or replaced. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private theorem Problem.scope_nonempty (p : Problem) : p.C.Nonempty := by
  have hh : 4 ≤ p.children.card := p.valid.2.2.1
  obtain ⟨D,hD⟩ := card_pos.mp (by omega : 0 < p.children.card)
  obtain ⟨v,hv⟩ := p.G.components_nonempty p.F (mem_filter.mp hD).1
  exact ⟨v,(mem_filter.mp hD).2 hv⟩

private theorem Problem.scope_component (p : Problem) : p.C ∈ p.G.components (p.F ∪ p.X) := by
  have hCutF : p.G.cut p.F p.C = ∅ := by
    apply (p.G.cut_eq_empty_iff _ _).mpr
    intro e he
    have hCover : p.children.biUnion id = p.C := p.valid.2.1
    rw [← hCover]
    simp only [mem_biUnion,id_eq]
    exact ⟨fun ⟨D,hD,hu⟩ => ⟨D,hD,(p.G.componentEnds (mem_filter.mp hD).1 he).mp hu⟩,
      fun ⟨D,hD,hv⟩ => ⟨D,hD,(p.G.componentEnds (mem_filter.mp hD).1 he).mpr hv⟩⟩
  have hCutX : p.G.cut p.X p.C = ∅ := by
    apply (p.G.cut_eq_empty_iff _ _).mpr
    intro e he
    have hh := mem_filter.mp (p.valid.2.2.2.2.1 he)
    exact iff_of_true hh.2.1 hh.2.2
  obtain ⟨u,hu⟩ := p.scope_nonempty
  refine (p.G.mem_components_iff _ _).mpr ⟨u,?_⟩
  ext v
  rw [p.G.mem_component_iff]
  exact ⟨fun h => ((p.G.joined_iff _ _ _).mp h _ (by rw [p.G.cut_union,hCutF,hCutX,empty_union])).mp hu,
    p.valid.2.2.2.2.2.1 u hu v⟩

private theorem Problem.scoped_count_le_add_diff (p : Problem) {A B : Edges p.G}
    (hAB : A ⊆ B) (hB : B ⊆ p.F ∪ p.X) :
    (p.G.bankChildren A p.C).card ≤ (p.G.bankChildren B p.C).card + (B \ A).card := by
  have hA := p.G.components_internal_card (hAB.trans hB) p.scope_component
  have hB' := p.G.components_internal_card hB p.scope_component
  have hh := p.G.components_count_le_add_diff
    (filter_subset_filter _ hAB : p.G.internal A p.C ⊆ p.G.internal B p.C)
  change (p.G.components (p.G.internal A p.C)).card ≤
    (p.G.components (p.G.internal B p.C)).card + (p.G.internal B p.C \ p.G.internal A p.C).card at hh
  have hc : (p.G.internal B p.C \ p.G.internal A p.C).card ≤ (B \ A).card := by
    apply card_le_card
    intro e he
    obtain ⟨hI,hNo⟩ := mem_sdiff.mp he
    obtain ⟨hE,hL,hR⟩ := mem_filter.mp hI
    exact mem_sdiff.mpr ⟨hE,fun h => hNo (mem_filter.mpr ⟨h,hL,hR⟩)⟩
  change _ = (p.G.bankChildren A p.C).card + _ at hA
  change _ = (p.G.bankChildren B p.C).card + _ at hB'
  omega

private theorem Problem.scoped_count_antitone (p : Problem) {A B : Edges p.G}
    (hAB : A ⊆ B) (hB : B ⊆ p.F ∪ p.X) :
    (p.G.bankChildren B p.C).card ≤ (p.G.bankChildren A p.C).card := by
  have hA := p.G.components_internal_card (hAB.trans hB) p.scope_component
  have hB' := p.G.components_internal_card hB p.scope_component
  have hSub : p.G.internal A p.C ⊆ p.G.internal B p.C := filter_subset_filter _ hAB
  have hh := p.G.components_card_antitone hSub
  change _ = (p.G.bankChildren A p.C).card + _ at hA
  change _ = (p.G.bankChildren B p.C).card + _ at hB'
  omega

private theorem Problem.scoped_count_eq (p : Problem) {A B : Edges p.G}
    (hAB : ∀ u v, p.G.joined A u v ↔ p.G.joined B u v) :
    p.G.bankChildren A p.C = p.G.bankChildren B p.C := by
  have hc (u : V p.G) : p.G.component A u = p.G.component B u := by
    ext v
    exact (p.G.mem_component_iff _ _ _).trans ((hAB u v).trans (p.G.mem_component_iff _ _ _).symm)
  have hC : p.G.component A = p.G.component B := funext hc
  change ((univ.image (p.G.component A)).filter (· ⊆ p.C)) = ((univ.image (p.G.component B)).filter (· ⊆ p.C))
  rw [hC]

private theorem Problem.internal_preserves_scope (p : Problem) {A : Edges p.G} (hA : A ⊆ p.F ∪ p.X) :
    p.G.bankChildren (p.G.internal A p.C) p.C = p.G.bankChildren A p.C := by
  have hh := p.G.components_internal hA p.scope_component
  unfold bankChildren
  change ((p.G.components (p.G.internal A p.C)).filter (· ⊆ p.C)) = _
  rw [hh]
  ext D
  simp only [mem_filter,mem_union,mem_image,subcomponents,mem_sdiff,mem_univ,true_and]
  constructor
  · rintro ⟨h | h,hC⟩
    · exact ⟨h.1,hC⟩
    · obtain ⟨v,hv,rfl⟩ := h
      exact (hv (hC (mem_singleton_self _))).elim
  · intro h
    exact ⟨Or.inl h,h.2⟩

private theorem Problem.scoped_quotient_count_eq (p : Problem) {A B : Edges p.Q}
    (hAB : ∀ u v, p.Q.joined A u v ↔ p.Q.joined B u v) :
    p.G.bankChildren (p.F ∪ A) p.C = p.G.bankChildren (p.F ∪ B) p.C := by
  apply p.scoped_count_eq
  intro u v
  exact (p.G.componentGraph_joined p.F A u v).symm.trans
    ((hAB (p.G.componentRoot p.F u) (p.G.componentRoot p.F v)).trans (p.G.componentGraph_joined p.F B u v))

private theorem Problem.scoped_remove_restored (p : Problem) (J : Edges p.G) (hJ : J ⊆ p.X) :
    (p.G.bankChildren ((p.F \ p.R) ∪ J) p.C).card ≤
      (p.G.bankChildren (p.F ∪ J) p.C).card + p.R.card := by
  have hSub : (p.F \ p.R) ∪ J ⊆ p.F ∪ J := union_subset_union sdiff_subset Subset.rfl
  have h := p.scoped_count_le_add_diff hSub (union_subset_union Subset.rfl hJ)
  have hLe : ((p.F ∪ J) \ ((p.F \ p.R) ∪ J)).card ≤ p.R.card := by
    apply card_le_card
    intro e he
    obtain ⟨hA,hNot⟩ := mem_sdiff.mp he
    have hF := (mem_union.mp hA).resolve_right (fun hj => hNot (mem_union_right _ hj))
    by_contra hn
    exact hNot (mem_union_left _ (mem_sdiff.mpr ⟨hF,hn⟩))
  omega

end WeightedECSS.Bank
