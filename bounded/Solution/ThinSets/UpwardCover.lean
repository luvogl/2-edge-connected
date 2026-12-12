module

public import Model
import Solution.Graph.RootedSegments

/-! Shorten a covering family of upward paths to make the paths edge-disjoint. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

lemma disjoint_upward_cover {ι : Type} [Fintype ι] (A : Finset ι) {T : Edges G}
    (hT : G.tree T) (r : V G) (W : ι → Edges G)
    (hW : ∀ a ∈ A, ∃ u v, W a = G.path T u v ∧ W a ⊆ G.path T r v)
    (hc : T ⊆ A.biUnion W) :
    ∃ U : ι → Edges G, (∀ a ∈ A, U a ⊆ W a ∧ ∃ u v, U a = G.path T u v ∧ U a ⊆ G.path T r v) ∧
      T ⊆ A.biUnion U ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint (U a) (U b) := by
  classical
  let F (U : ι → Edges G) := (∀ a ∈ A, U a ⊆ W a ∧ ∃ u v, U a = G.path T u v ∧ U a ⊆ G.path T r v) ∧
    T ⊆ A.biUnion U
  let length (U : ι → Edges G) := ∑ a ∈ A, (U a).card
  let covers := univ.filter F
  have hn : covers.Nonempty := ⟨W,mem_filter.mpr ⟨mem_univ _,fun a ha => ⟨Subset.rfl,hW a ha⟩,hc⟩⟩
  obtain ⟨U,hU,hmin⟩ := exists_min_image covers length hn
  have hgood := (mem_filter.mp hU).2
  refine ⟨U,hgood.1,hgood.2,?_⟩
  have htrim (a b : ι) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
      (h : (U a ∩ U b).Nonempty) (hpath : ∃ u v, U a \ U b = G.path T u v ∧ U a \ U b ⊆ G.path T r v) :
      False := by
    let V := Function.update U a (U a \ U b)
    have hV : F V := by
      refine ⟨fun j hj => ?_, ?_⟩
      · by_cases hja : j = a
        · subst j
          simpa only [V, Function.update_self] using
            (show U a \ U b ⊆ W a ∧ _ from ⟨(sdiff_subset).trans (hgood.1 a ha).1,hpath⟩)
        · simpa only [V, Function.update_of_ne hja] using hgood.1 j hj
      · intro e he
        obtain ⟨j,hj,hje⟩ := mem_biUnion.mp (hgood.2 he)
        by_cases hja : j = a
        · subst j
          by_cases heb : e ∈ U b
          · exact mem_biUnion.mpr ⟨b,hb,by simpa only [V,Function.update_of_ne (Ne.symm hab)] using heb⟩
          · exact mem_biUnion.mpr ⟨a,ha,by simpa only [V,Function.update_self] using mem_sdiff.mpr ⟨hje,heb⟩⟩
        · exact mem_biUnion.mpr ⟨j,hj,by simpa only [V,Function.update_of_ne hja] using hje⟩
    have hlen : length V < length U := by
      apply sum_lt_sum
      · intro j _
        by_cases hja : j = a
        · subst j
          simpa only [V,Function.update_self] using card_le_card (sdiff_subset : U a \ U b ⊆ U a)
        · simp only [V,Function.update_of_ne hja,le_refl]
      · refine ⟨a,ha,?_⟩
        simp only [V,Function.update_self]
        obtain ⟨e,he⟩ := h
        exact card_lt_card (ssubset_iff_of_subset sdiff_subset |>.mpr
          ⟨e,(mem_inter.mp he).1,fun h => (mem_sdiff.mp h).2 (mem_inter.mp he).2⟩)
    exact (not_lt_of_ge (hmin V (mem_filter.mpr ⟨mem_univ _,hV⟩))) hlen
  intro a ha b hb hab
  by_contra hn
  have hs : (U a ∩ U b).Nonempty := not_disjoint_iff_nonempty_inter.mp hn
  obtain ⟨u,v,huv,huv'⟩ := (hgood.1 a ha).2
  obtain ⟨p,q,hpq,hpq'⟩ := (hgood.1 b hb).2
  have ht := trim_upward_overlap G hT r u v p q (huv ▸ huv') (hpq ▸ hpq') (huv ▸ hpq ▸ hs)
  rcases ht with ⟨t,ht⟩ | ⟨t,ht⟩
  · exact htrim a b ha hb hab hs ⟨t,v,huv.symm ▸ hpq.symm ▸ ht,sdiff_subset.trans huv'⟩
  · exact htrim b a hb ha (Ne.symm hab) (inter_comm (U a) (U b) ▸ hs)
      ⟨t,q,huv.symm ▸ hpq.symm ▸ ht,sdiff_subset.trans hpq'⟩

end BoundedWeights.Graph
