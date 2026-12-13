module

public import Solution.Optimization.RationalQueries
import Solution.Machines.Composition
import Solution.Machines.FlagCounts
import Solution.Machines.GraphRows
import Solution.Machines.GraphValues
import Solution.Machines.IndexedChoice
import Solution.Machines.MaskRanks
import Solution.Machines.NaturalComparison
import Mathlib.Data.List.FinRange
import Mathlib.Tactic

/-! Order physical labels by price, breaking ties by label. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

@[expose] def Graph.firstAtPrice (G : Graph) (e : E G) : Prop :=
  ∀ f : E G, f < e → G.c f ≠ G.c e

@[expose] def Graph.pricePrecedes (G : Graph) (e f : E G) : Prop :=
  G.c e < G.c f ∨ (G.c e = G.c f ∧ e < f)

private theorem Graph.pricePrecedes_trans (G : Graph) {e f k : E G}
    (h : G.pricePrecedes e f) (h' : G.pricePrecedes f k) : G.pricePrecedes e k := by
  rcases h with h | ⟨h,hh⟩ <;> rcases h' with h' | ⟨h',hh'⟩
  · exact Or.inl (h.trans h')
  · exact Or.inl (h.trans_le h'.le)
  · exact Or.inl (h.le.trans_lt h')
  · exact Or.inr ⟨h.trans h',hh.trans hh'⟩

private theorem Graph.pricePrecedes_irrefl (G : Graph) (e : E G) : ¬ G.pricePrecedes e e := by
  simp [Graph.pricePrecedes]

private theorem Graph.pricePrecedes_total (G : Graph) {e f : E G} (h : e ≠ f) :
    G.pricePrecedes e f ∨ G.pricePrecedes f e := by
  rcases lt_trichotomy (G.c e) (G.c f) with hp | hp | hp
  · exact Or.inl (Or.inl hp)
  · rcases lt_or_gt_of_ne h with h | h
    · exact Or.inl (Or.inr ⟨hp,h⟩)
    · exact Or.inr (Or.inr ⟨hp.symm,h⟩)
  · exact Or.inr (Or.inl hp)

@[expose] def Graph.priceEarlier (G : Graph) (e : E G) : Edges G :=
  univ.filter (fun f => G.pricePrecedes f e)

@[expose] def Graph.priceRank (G : Graph) (e : E G) : E G :=
  ⟨(G.priceEarlier e).card,by
    have hs : G.priceEarlier e ⊂ (univ : Edges G) :=
      (ssubset_iff_of_subset (subset_univ _)).mpr ⟨e,mem_univ _,by simp [Graph.priceEarlier,G.pricePrecedes_irrefl]⟩
    simpa only [card_univ,Fintype.card_fin] using card_lt_card hs⟩

private theorem Graph.priceRank_mono (G : Graph) {e f : E G} (h : G.pricePrecedes e f) :
    G.priceRank e < G.priceRank f := by
  have hs : G.priceEarlier e ⊆ G.priceEarlier f := by
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _,G.pricePrecedes_trans (mem_filter.mp hk).2 h⟩
  exact card_lt_card ((ssubset_iff_of_subset hs).mpr
    ⟨e,mem_filter.mpr ⟨mem_univ _,h⟩,by simp [Graph.priceEarlier,G.pricePrecedes_irrefl]⟩)

theorem Graph.priceRank_injective (G : Graph) : Function.Injective G.priceRank := by
  intro e f he
  by_contra hn
  rcases G.pricePrecedes_total hn with h | h
  · exact (G.priceRank_mono h).ne he
  · exact (G.priceRank_mono h).ne he.symm

@[expose] def Graph.priceOrderEquiv (G : Graph) : E G ≃ E G :=
  (Equiv.ofBijective G.priceRank ⟨G.priceRank_injective,Finite.surjective_of_injective G.priceRank_injective⟩).symm

@[expose] def Graph.priceOrder (G : Graph) : List (E G) := List.ofFn G.priceOrderEquiv

theorem Graph.priceOrder_mem (G : Graph) (e : E G) : e ∈ G.priceOrder :=
  List.mem_ofFn.mpr ⟨G.priceOrderEquiv.symm e,G.priceOrderEquiv.apply_symm_apply e⟩

theorem Graph.priceOrder_nodup (G : Graph) : G.priceOrder.Nodup :=
  List.nodup_ofFn_ofInjective G.priceOrderEquiv.injective

theorem Graph.priceOrder_sorted (G : Graph) : G.priceOrder.Pairwise (fun e f => G.c e ≤ G.c f) := by
  rw [Graph.priceOrder,List.pairwise_ofFn]
  intro i j hj
  let e := G.priceOrderEquiv i
  let f := G.priceOrderEquiv j
  have hr : G.priceRank e < G.priceRank f := by
    change G.priceOrderEquiv.symm (G.priceOrderEquiv i) < G.priceOrderEquiv.symm (G.priceOrderEquiv j)
    simpa only [Equiv.symm_apply_apply] using hj
  apply le_of_not_gt
  intro h
  exact (not_lt_of_ge hr.le) (G.priceRank_mono (Or.inl h : G.pricePrecedes f e))

end WeightedECSS
