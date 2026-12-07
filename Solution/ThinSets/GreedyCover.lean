module

public import Model
import Solution.Graph.RootedSegments

/-! Scan the pairs of upward paths once and remove their overlaps. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph) {ι : Type}

@[expose] def upward (T : Edges G) (r : V G) (P : Edges G) : Prop :=
  ∃ u v, P = G.path T u v ∧ P ⊆ G.path T r v

@[expose] def trimCoverPair (T : Edges G) (r : V G) (U : ι → Edges G) (ab : ι × ι) : ι → Edges G := by
  classical
  exact if Disjoint (U ab.1) (U ab.2) then U
    else if G.upward T r (U ab.1 \ U ab.2) then Function.update U ab.1 (U ab.1 \ U ab.2)
    else Function.update U ab.2 (U ab.2 \ U ab.1)

private lemma update_cover [DecidableEq ι] {A : Finset ι} {T : Edges G} {r : V G} (U : ι → Edges G)
    (hU : ∀ a ∈ A, G.upward T r (U a)) (hcov : T ⊆ A.biUnion U)
    {a b : ι} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (hp : G.upward T r (U a \ U b)) :
    let W := Function.update U a (U a \ U b)
    (∀ c, W c ⊆ U c) ∧ (∀ c ∈ A, G.upward T r (W c)) ∧
      T ⊆ A.biUnion W ∧ Disjoint (W a) (W b) := by
  classical
  let W := Function.update U a (U a \ U b)
  have hh (c : ι) (hc : c ≠ a) : W c = U c := Function.update_of_ne hc ..
  have he : W a = U a \ U b := Function.update_self ..
  change (∀ c, W c ⊆ U c) ∧ (∀ c ∈ A, G.upward T r (W c)) ∧ T ⊆ A.biUnion W ∧ Disjoint (W a) (W b)
  refine ⟨?_,?_,?_,?_⟩
  · intro c
    by_cases hc : c = a
    · subst c
      rw [he]
      exact sdiff_subset
    · rw [hh c hc]
  · intro c hc
    by_cases hca : c = a
    · subst c
      exact he.symm ▸ hp
    · exact (hh c hca).symm ▸ hU c hc
  · intro e heT
    obtain ⟨c,hc,hce⟩ := mem_biUnion.mp (hcov heT)
    by_cases hca : c = a
    · subst c
      by_cases hbE : e ∈ U b
      · exact mem_biUnion.mpr ⟨b,hb,(hh b hab.symm).symm ▸ hbE⟩
      · exact mem_biUnion.mpr ⟨a,ha,he.symm ▸ mem_sdiff.mpr ⟨hce,hbE⟩⟩
    · exact mem_biUnion.mpr ⟨c,hc,(hh c hca).symm ▸ hce⟩
  · rw [he,hh b hab.symm]
    exact sdiff_disjoint

lemma trimCoverPair_spec {A : Finset ι} {T : Edges G} (hT : G.tree T) (r : V G) (U : ι → Edges G)
    (hU : ∀ a ∈ A, G.upward T r (U a)) (hcov : T ⊆ A.biUnion U)
    {a b : ι} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    let W := G.trimCoverPair T r U (a,b)
    (∀ c, W c ⊆ U c) ∧ (∀ c ∈ A, G.upward T r (W c)) ∧
      T ⊆ A.biUnion W ∧ Disjoint (W a) (W b) := by
  classical
  by_cases hd : Disjoint (U a) (U b)
  · simpa only [trimCoverPair,ite_eq_left hd] using
      (show (∀ c, U c ⊆ U c) ∧ (∀ c ∈ A, G.upward T r (U c)) ∧ T ⊆ A.biUnion U ∧ Disjoint (U a) (U b) from
        ⟨fun _ => Subset.rfl,hU,hcov,hd⟩)
  · by_cases hu : G.upward T r (U a \ U b)
    · simpa only [trimCoverPair,ite_eq_right hd,ite_eq_left hu] using update_cover G U hU hcov ha hb hab hu
    · obtain ⟨u,v,huv,huv'⟩ := hU a ha
      obtain ⟨p,q,hpq,hpq'⟩ := hU b hb
      have h₀ := not_disjoint_iff_nonempty_inter.mp hd
      have h₁ := trim_upward_overlap G hT r u v p q (huv ▸ huv') (hpq ▸ hpq') (huv ▸ hpq ▸ h₀)
      have hp' : G.upward T r (U b \ U a) := by
        rcases h₁ with ⟨w,hw⟩ | ⟨w,hw⟩
        · exact (hu ⟨w,v,huv.symm ▸ hpq.symm ▸ hw,sdiff_subset.trans huv'⟩).elim
        · exact ⟨w,q,huv.symm ▸ hpq.symm ▸ hw,sdiff_subset.trans hpq'⟩
      obtain ⟨hsub,hw,hcov',hdis⟩ := update_cover G U hU hcov hb ha hab.symm hp'
      simp only [trimCoverPair,ite_eq_right hd,ite_eq_right hu]
      exact ⟨hsub,hw,hcov',hdis.symm⟩

lemma trim_cover_pairs_spec {A : Finset ι} {T : Edges G} (hT : G.tree T) (r : V G)
    (pairs : List (ι × ι)) (hpair : ∀ p ∈ pairs, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2)
    (U : ι → Edges G) (hU : ∀ a ∈ A, G.upward T r (U a)) (hcov : T ⊆ A.biUnion U) :
    let W := pairs.foldl (G.trimCoverPair T r) U
    (∀ a, W a ⊆ U a) ∧ (∀ a ∈ A, G.upward T r (W a)) ∧
      T ⊆ A.biUnion W ∧ ∀ p ∈ pairs, Disjoint (W p.1) (W p.2) := by
  induction pairs generalizing U with
  | nil => exact ⟨fun _ => Subset.rfl,hU,hcov,by simp⟩
  | cons p rest ih =>
    obtain ⟨ha,hb,hab⟩ := hpair p List.mem_cons_self
    let U' := G.trimCoverPair T r U p
    obtain ⟨hsub,hup,hc,hd⟩ := trimCoverPair_spec G hT r U hU hcov ha hb hab
    obtain ⟨hsub',hup',hc',hrest⟩ := ih (fun q hq => hpair q (List.mem_cons_of_mem _ hq)) U' hup hc
    refine ⟨fun a => (hsub' a).trans (hsub a),hup',hc',fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hd.mono (hsub' q.1) (hsub' q.2)
    · exact hrest q hq

end BoundedWeights.Graph
