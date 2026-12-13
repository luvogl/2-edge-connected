module

public import Solution.Ascending.MergerWorkingData
import Solution.Ascending.Exposure
import Solution.Graph.Connectivity
import Solution.Graph.RobustConnectivity
import Solution.Graph.SpanningForest
import Mathlib.Tactic

/-! Lift the local forest and exposed-cut guarantees back to physical shores. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb.PurchaseSite

variable (c : PurchaseSite)

abbrev after (H : Edges c.G) := c.A ∪ H
abbrev reserveAfter (H : Edges c.G) := c.a.reserve (c.i+1) (c.after H)
abbrev deferred (H : Edges c.G) := c.G.unprotected c.a.x (c.after H) (c.reserveAfter H) c.X

theorem reserve_mono {H : Edges c.G} (hH : H ⊆ c.X) : c.a.reserve c.i c.A ⊆ c.reserveAfter H := by
  intro e he
  obtain ⟨hm,hA⟩ := mem_sdiff.mp he
  refine mem_sdiff.mpr ⟨?_,fun h => ?_⟩
  · obtain ⟨j,hj,hmem⟩ := mem_biUnion.mp hm
    exact mem_biUnion.mpr ⟨j,mem_range.mpr (by have := mem_range.mp hj; omega),hmem⟩
  · rcases mem_union.mp h with ha | hh
    · exact hA ha
    · exact (mem_sdiff.mp (c.a.reserve_subset_processed c.ready.1 c.i c.A he)).2
        (c.a.external_subset_pending c.i c.C (hH hh))

theorem exposed_flat_of_reserve {H R : Edges c.G} (hR : c.a.reserve c.i c.A ⊆ R) {S : Shore c.G}
    (hS : c.G.exposed c.a.x (c.after H) R S) : c.G.cut c.inside S = ∅ := by
  obtain ⟨f,hf,hS⟩ := hS
  have hsub : c.G.cut c.A S ⊆ {f} := (c.G.cut_mono subset_union_left S).trans_eq hS
  by_cases hCut : c.G.cut c.A S = ∅
  · exact subset_empty.mp ((c.G.cut_mono sdiff_subset S).trans_eq hCut)
  · obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr hCut
    have hef := mem_singleton.mp (hsub he)
    have hOld : c.G.cut c.A S = {f} := Subset.antisymm hsub (singleton_subset_iff.mpr (hef ▸ he))
    have ht := c.G.exposed_restrict (fun g => (c.boxed.1 g).1) subset_union_left hR
      (fun _ hg => c.a.reserve_joined c.ready.1 c.pre hg) hOld hS hf
    obtain ⟨g,hg,hgS⟩ := ht
    have hgf : g = f := mem_singleton.mp (hOld ▸ hgS ▸ mem_singleton_self g)
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hpf := mem_singleton.mp (hsub (c.G.cut_mono sdiff_subset S hp))
    exact (mem_sdiff.mp ((c.G.mem_cut_iff _ _ _).mp hp).1).2 (hpf.symm ▸ hgf ▸ hg)

theorem exposed_flat {H : Edges c.G} (hH : H ⊆ c.X) {S : Shore c.G}
    (hS : c.G.exposed c.a.x (c.after H) (c.reserveAfter H) S) : c.G.cut c.inside S = ∅ :=
  c.exposed_flat_of_reserve (c.reserve_mono hH) hS

theorem exposed_cut {H : Edges c.G} (hH : H ⊆ c.X) {S : Shore c.G}
    (hS : c.G.exposed c.a.x (c.after H) (c.reserveAfter H) S) :
    c.Q.cut (c.old ∪ H) (c.shore S) = c.G.cut (c.after H) S := by
  rw [c.a.workingGraph_cut c.n_pos _ (c.exposed_flat hH hS)]
  have hi := c.exposed_flat hH hS
  have he : c.inside ∪ c.old = c.A := c.a.workingInterior_union c.i c.A
  change c.G.cut (c.old ∪ H) S = c.G.cut (c.A ∪ H) S
  rw [← he]
  simp only [c.G.cut_union,hi,empty_union]

theorem deferred_local {H : Edges c.G} (hH : H ⊆ c.X) : c.deferred H ⊆ c.Q.localDeferrals c.old c.X H := by
  intro e he
  obtain ⟨heX,S,hS,hc⟩ := mem_filter.mp he
  have heH : e ∉ H := fun h => (mem_sdiff.mp heX).2 (mem_union_right _ h)
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp heX).1,heH⟩,fun h => ?_⟩
  have hc' : e ∈ c.Q.cut c.X (c.shore S) := by
    rw [c.a.workingGraph_cut c.n_pos _ (c.exposed_flat hH hS)]
    exact hc
  have hs : (c.Q.cut (c.old ∪ H) (c.shore S)).card = 1 := by
    rw [c.exposed_cut hH hS]
    obtain ⟨f,_,hf⟩ := hS
    rw [hf,card_singleton]
  have hcard := c.Q.robust_crossing_cut h ((c.Q.mem_cut_iff _ _ _).mp hc').2
  omega

theorem forest_attachment {K : Edges c.G} (hK : c.Q.forest (c.old ∪ K)) :
    ∃ B ⊆ c.A, c.G.components B = c.G.components c.A ∧ c.G.forest (B ∪ K) := by
  have hEmpty : c.G.forest (∅ : Edges c.G) := fun e he => (notMem_empty e he).elim
  obtain ⟨P,_,hP,hF,hSpan⟩ := c.G.exists_spanning_forest_extension hEmpty (empty_subset c.inside)
  have liftForest (T : Edges c.G) (hT : c.Q.forest T) : c.G.forest (P ∪ T) := by
    induction T using Finset.induction_on with
    | empty => simpa only [union_empty] using hF
    | insert e T he ih =>
      have hB := hT e (mem_insert_self _ _)
      have hN := hB.2
      rw [erase_insert he] at hN
      have hn : ¬ c.G.joined (P ∪ T) (c.G.ends e).1 (c.G.ends e).2 := fun hj => hN
        ((c.G.denseComponents_joined c.inside c.n_pos T _ _).mpr (c.G.joined_mono (union_subset_union hP Subset.rfl) hj))
      rw [union_insert]
      exact c.G.forest_insert (ih (c.Q.forest_mono hT (subset_insert _ _))) hn
  let B := P ∪ c.old
  have hB : B ⊆ c.A := union_subset (hP.trans sdiff_subset) (c.a.workingForest_subset c.i c.A)
  refine ⟨B,hB,?_,?_⟩
  · have hb (u v : V c.G) : c.G.joined B u v ↔ c.G.joined c.A u v := by
      refine ⟨c.G.joined_mono hB,fun hj => (c.G.joined_iff _ _ _).mpr fun S hs => ?_⟩
      change c.G.cut (P ∪ c.old) S = ∅ at hs
      rw [c.G.cut_union,union_eq_empty] at hs
      have hIn : c.G.cut c.inside S = ∅ := (c.G.cut_eq_empty_iff _ _).mpr fun e he =>
        (c.G.joined_iff _ _ _).mp (hSpan _ _ (c.G.joined_of_mem he)) S hs.1
      apply (c.G.joined_iff _ _ _).mp hj S
      rw [← c.a.workingInterior_union c.i c.A,c.G.cut_union,hIn,hs.2,union_empty]
    unfold components component
    simp only [hb]
  · rw [show B ∪ K = P ∪ (c.old ∪ K) from union_assoc _ _ _]
    exact liftForest (c.old ∪ K) hK

end WeightedECSS.Graph.Climb.PurchaseSite

namespace WeightedECSS.Graph.Climb.Merger

variable (c : Merger)

abbrev after (H : Edges c.G) := c.site.after H
abbrev reserveAfter (H : Edges c.G) := c.site.reserveAfter H
abbrev deferred (H : Edges c.G) := c.site.deferred H

theorem reserve_mono {H : Edges c.G} (hH : H ⊆ c.X) : c.a.reserve c.i c.A ⊆ c.reserveAfter H :=
  c.site.reserve_mono hH

theorem exposed_flat {H : Edges c.G} (hH : H ⊆ c.X) {S : Shore c.G}
    (hS : c.G.exposed c.a.x (c.after H) (c.reserveAfter H) S) : c.G.cut c.inside S = ∅ :=
  c.site.exposed_flat hH hS

theorem exposed_cut {H : Edges c.G} (hH : H ⊆ c.X) {S : Shore c.G}
    (hS : c.G.exposed c.a.x (c.after H) (c.reserveAfter H) S) :
    c.Q.cut (c.old ∪ H) (c.shore S) = c.G.cut (c.after H) S :=
  c.site.exposed_cut hH hS

theorem deferred_local {H : Edges c.G} (hH : H ⊆ c.X) : c.deferred H ⊆ c.Q.localDeferrals c.old c.X H :=
  c.site.deferred_local hH

theorem forest_attachment {K : Edges c.G} (hK : c.Q.forest (c.old ∪ K)) :
    ∃ B ⊆ c.A, c.G.components B = c.G.components c.A ∧ c.G.forest (B ∪ K) :=
  c.site.forest_attachment hK

end WeightedECSS.Graph.Climb.Merger
