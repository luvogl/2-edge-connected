module

public import Solution.Ascending.CrossingTransfer
import Solution.Graph.ComponentEdges
import Mathlib.Tactic

/-! Local purchases on different new components do not change the
reserve that witnesses a bridge of one component. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

theorem external_crosses_old {i : ℕ} {C : Shore G} {A : Edges G} (hp : a.prefixOK i A)
    {e : E G} (he : e ∈ a.external i C) : ¬ G.joined A (G.ends e).1 (G.ends e).2 := by
  obtain ⟨_,v,hv,hcross⟩ := mem_filter.mp he
  have hvA : v ∈ G.components A := hp.2.2.symm ▸ (mem_filter.mp hv).1
  obtain ⟨u,hu⟩ := (mem_components_iff G _ _).mp hvA
  have hcut : G.cut A v = ∅ := by rw [← hu]; exact G.cut_component _ _
  exact fun h => ((mem_cut_iff G _ _ _).mp hcross).2 ((joined_iff G _ _ _).mp h _ hcut)

theorem reserve_source_joined {i : ℕ} (ha : a.valid) {A : Edges G} (hp : a.prefixOK i A)
    {e : E G}
    (he : e ∈ (range (i+1)).biUnion fun j => (a.parts j).biUnion (G.internal (a.now j))) :
    G.joined A (G.ends e).1 (G.ends e).2 := by
  have transfer {v : Shore G} (hv : v ∈ a.parts i) (hL : (G.ends e).1 ∈ v) (hR : (G.ends e).2 ∈ v) :
      G.joined A (G.ends e).1 (G.ends e).2 := by
    have h := G.joined_componentEdges_of_mem (hp.2.2.symm ▸ hv) hL hR
    exact joined_mono G (fun f hf => (G.mem_componentEdges.mp hf).1) h
  obtain ⟨j,hj,he⟩ := mem_biUnion.mp he
  obtain ⟨v,hv,he⟩ := mem_biUnion.mp he
  obtain ⟨he,hL,hR⟩ := mem_filter.mp he
  by_cases h : j = i
  · subst j
    exact transfer hv hL hR
  · have hlt : j < i := by have := mem_range.mp hj; omega
    rw [a.band_eq_rest_diff] at he
    have hn : e ∉ a.rest i :=
      fun h => (mem_sdiff.mp he).2 ((antitone_nat_of_succ_le (a.rest_succ_subset ha))
        (Nat.succ_le_iff.mpr hlt) h)
    let W := (univ : Edges G) \ a.rest i
    let V := G.component W (G.ends e).1
    have hV : V ∈ a.parts i := (mem_components_iff G _ _).mpr ⟨_,rfl⟩
    exact transfer hV ((mem_component_iff G _ _ _).mpr (joined_refl G _ _))
      ((mem_component_iff G _ _ _).mpr (joined_of_mem G (mem_sdiff.mpr ⟨mem_univ _,hn⟩)))

theorem local_bought_subset {t : Trace G} {i : ℕ} (hs : a.bandStep t i) (C : Shore G) :
    t.entry i ∪ G.internal (t.bought (i+1) \ t.entry i) C ⊆ t.bought (i+1) :=
  union_subset hs.1 ((filter_subset _ _).trans sdiff_subset)

theorem local_reserve_eq {t : Trace G} {i : ℕ} (ha : a.valid) (hp : a.prefixOK i (t.entry i))
    (hs : a.bandStep t i) (C : Shore G) :
    a.reserve (i+1) (t.entry i ∪ G.internal (t.bought (i+1) \ t.entry i) C) =
      a.reserve (i+1) (t.bought (i+1)) := by
  apply Subset.antisymm
  · intro e he
    obtain ⟨hraw,hno⟩ := mem_sdiff.mp he
    refine mem_sdiff.mpr ⟨hraw,fun h => ?_⟩
    have hA : e ∉ t.entry i := fun hA => hno (mem_union_left _ hA)
    obtain ⟨V,hV,heV⟩ := mem_biUnion.mp (hs.2.1 (mem_sdiff.mpr ⟨h,hA⟩))
    exact a.external_crosses_old hp heV (a.reserve_source_joined ha hp hraw)
  · intro e he
    obtain ⟨hraw,hno⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨hraw,fun h => hno (a.local_bought_subset hs C h)⟩

theorem local_exposed {t : Trace G} {i : ℕ} (ha : a.valid) (hp : a.prefixOK i (t.entry i))
    (hs : a.bandStep t i) {C S : Shore G} {f : E G}
    (hcut : G.cut (t.bought (i+1)) S = {f})
    (hf : f ∈ G.internal (t.bought (i+1)) C)
    (hex : f ∈ G.exposedBridges a.x (t.bought (i+1)) (a.reserve (i+1) (t.bought (i+1)))) :
    G.exposed a.x (t.entry i ∪ G.internal (t.bought (i+1) \ t.entry i) C)
      (a.reserve (i+1) (t.entry i ∪ G.internal (t.bought (i+1) \ t.entry i) C)) S := by
  let A := t.entry i
  let B := t.bought (i+1)
  let Y := G.internal (B \ A) C
  have hAB : A ∪ Y ⊆ B := a.local_bought_subset hs C
  have hf' : f ∈ A ∪ Y := by
    by_cases hA : f ∈ A
    · exact mem_union_left _ hA
    · obtain ⟨hB,hend⟩ := mem_filter.mp hf
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hB,hA⟩,hend⟩)
  have he : G.cut (A ∪ Y) S = {f} := by
    apply Subset.antisymm ((G.cut_mono hAB S).trans_eq hcut)
    exact singleton_subset_iff.mpr ((mem_cut_iff G _ _ _).mpr
      ⟨hf',((mem_cut_iff G _ _ _).mp (hcut ▸ mem_singleton_self f)).2⟩)
  have hres := a.local_reserve_eq ha hp hs C
  exact G.exposed_restrict (fun e => (ha.1.2.2.2.1.1.1 e).1) hAB (le_of_eq hres)
    (fun e he => joined_mono G subset_union_left (a.reserve_source_joined ha hp (mem_sdiff.mp he).1))
    he hcut hex

theorem fresh_unprotected_subset {t : Trace G} {i : ℕ} (ha : a.valid) (hp : a.prefixOK i (t.entry i))
    (hs : a.bandStep t i) {C S : Shore G} {f : E G}
    (hcut : G.cut (t.bought (i+1)) S = {f})
    (hf : f ∈ G.internal (t.bought (i+1)) C)
    (hex : f ∈ G.exposedBridges a.x (t.bought (i+1)) (a.reserve (i+1) (t.bought (i+1)))) :
    let A := t.entry i
    let P := A ∪ G.internal (t.bought (i+1) \ A) C
    let D := G.unprotected a.x P (a.reserve (i+1) P) (a.external i C)
    a.fresh t i C S ⊆ G.cut D S := by
  dsimp only
  intro e he
  obtain ⟨hem,hcross⟩ := (mem_cut_iff G _ _ _).mp he
  obtain ⟨heX,heB⟩ := mem_sdiff.mp hem
  exact (mem_cut_iff G _ _ _).mpr ⟨mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨heX,fun he => heB (a.local_bought_subset hs C he)⟩,
      S,a.local_exposed ha hp hs hcut hf hex,(mem_cut_iff G _ _ _).mpr ⟨heX,hcross⟩⟩,hcross⟩

end WeightedECSS.Graph.Climb
