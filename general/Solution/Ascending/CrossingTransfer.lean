module

public import Solution.Ascending.Exposure
import Solution.Graph.ComponentEdges
import Mathlib.Tactic

/-! A crossing in a processed band is either a reserve witness or a
fresh deferral of the unique component split by the exposed cut. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

theorem bandStep_crossing_component {t : Trace G} {i : ℕ} (hs : a.bandStep t i)
    {C S : Shore G} (hC : C ∈ a.parts (i+1)) {f : E G}
    (hcut : G.cut (t.bought (i+1)) S = {f})
    (hf : f ∈ G.internal (t.bought (i+1)) C)
    {U : Shore G} (hU : U ∈ a.parts (i+1))
    {u v : V G} (hu : u ∈ U) (hv : v ∈ U) (hx : ¬ (u ∈ S ↔ v ∈ S)) : U = C := by
  let B := t.bought (i+1)
  have he := hs.2.2.1.2.2
  have hU' : U ∈ G.components B := he.symm ▸ hU
  have hC' : C ∈ G.components B := he.symm ▸ hC
  have hj := G.joined_componentEdges_of_mem hU' hu hv
  have hnot : G.cut (G.componentEdges B U) S ≠ ∅ :=
    fun h => hx ((joined_iff G _ _ _).mp hj S h)
  obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr hnot
  obtain ⟨heU,hecross⟩ := (mem_cut_iff G _ _ _).mp he
  obtain ⟨heB,heL⟩ := (G.mem_componentEdges).mp heU
  have hef : e = f := mem_singleton.mp (hcut ▸ (mem_cut_iff G _ _ _).mpr ⟨heB,hecross⟩)
  subst e
  by_contra hn
  exact disjoint_left.mp (G.components_disjoint B U hU' C hC' hn) heL (mem_filter.mp hf).2.1

theorem omitted_band_crossing {t : Trace G} {i : ℕ} (ha : a.valid) (hs : a.bandStep t i)
    {C S : Shore G} (hC : C ∈ a.parts (i+1)) {f : E G}
    (hcut : G.cut (t.bought (i+1)) S = {f})
    (hf : f ∈ G.internal (t.bought (i+1)) C)
    {e : E G} (he : e ∈ a.now i) (hno : e ∉ t.bought (i+1))
    (hcross : ¬ ((G.ends e).1 ∈ S ↔ (G.ends e).2 ∈ S)) :
    e ∈ G.cut (a.reserve (i+1) (t.bought (i+1))) S ∪ a.fresh t i C S := by
  let W := (univ : Edges G) \ a.rest i
  let V := G.component W (G.ends e).1
  have hV : V ∈ a.parts i := (mem_components_iff G _ _).mpr ⟨_,rfl⟩
  have hV₁ : (G.ends e).1 ∈ V := (mem_component_iff G _ _ _).mpr (joined_refl G _ _)
  by_cases hV₂ : (G.ends e).2 ∈ V
  · have hreserve : e ∈ a.reserve (i+1) (t.bought (i+1)) :=
      mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,mem_range.mpr (Nat.lt_succ_self _),
        mem_biUnion.mpr ⟨V,hV,mem_filter.mpr ⟨he,hV₁,hV₂⟩⟩⟩,hno⟩
    exact mem_union_left _ ((mem_cut_iff G _ _ _).mpr ⟨hreserve,hcross⟩)
  · let W' := (univ : Edges G) \ a.rest (i+1)
    let U := G.component W' (G.ends e).1
    have hU : U ∈ a.parts (i+1) := (mem_components_iff G _ _).mpr ⟨_,rfl⟩
    have heW' : e ∈ W' := by
      have hh := he
      rw [a.band_eq_rest_diff] at hh
      exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hh).2⟩
    have hU₁ : (G.ends e).1 ∈ U := (mem_component_iff G _ _ _).mpr (joined_refl G _ _)
    have hU₂ : (G.ends e).2 ∈ U := (mem_component_iff G _ _ _).mpr (joined_of_mem G heW')
    have hUC := a.bandStep_crossing_component hs hC hcut hf hU hU₁ hU₂ hcross
    have hWV : W ⊆ W' := by
      intro e' he'
      have hn := (mem_sdiff.mp he').2
      exact mem_sdiff.mpr ⟨mem_univ _,fun hh => hn (a.rest_succ_subset ha i hh)⟩
    have hVC : V ⊆ C := G.component_subset_of_mem hWV hC (hUC ▸ hU₁)
    have heX : e ∈ a.external i C := mem_filter.mpr
      ⟨mem_filter.mpr ⟨he,hUC ▸ hU₁,hUC ▸ hU₂⟩,V,mem_filter.mpr ⟨hV,hVC⟩,
        (mem_cut_iff G _ _ _).mpr ⟨mem_univ _,fun h => hV₂ (h.mp hV₁)⟩⟩
    exact mem_union_right _ ((mem_cut_iff G _ _ _).mpr ⟨mem_sdiff.mpr ⟨heX,hno⟩,hcross⟩)

theorem cut_carry_subset {t : Trace G} {i : ℕ} (ha : a.valid) (hpre : a.prefixOK i (t.entry i))
    (hs : a.bandStep t i) {C S : Shore G} (hC : C ∈ a.parts (i+1)) {f : E G}
    (hcut : G.cut (t.bought (i+1)) S = {f})
    (hf : f ∈ G.internal (t.bought (i+1)) C) (hfA : f ∈ t.entry i) :
    G.cut (a.reserve i (t.entry i) ∪ a.rest i) S ⊆
      G.cut (a.reserve (i+1) (t.bought (i+1)) ∪ a.rest (i+1)) S ∪ a.fresh t i C S := by
  intro e he
  obtain ⟨hU,hcross⟩ := (mem_cut_iff G _ _ _).mp he
  rcases mem_union.mp hU with he | he
  · exact mem_union_left _ ((mem_cut_iff G _ _ _).mpr
      ⟨mem_union_left _ (a.bandStep_reserve_mono ha hs he),hcross⟩)
  · by_cases hh : e ∈ a.rest (i+1)
    · exact mem_union_left _ ((mem_cut_iff G _ _ _).mpr ⟨mem_union_right _ hh,hcross⟩)
    · have hnow : e ∈ a.now i := by
        rw [a.band_eq_rest_diff]
        exact mem_sdiff.mpr ⟨he,hh⟩
      have heB : e ∉ t.bought (i+1) := by
        intro hB
        have hef := mem_singleton.mp (hcut ▸ (mem_cut_iff G _ _ _).mpr ⟨hB,hcross⟩)
        exact disjoint_left.mp hpre.2.1 (hef.symm ▸ hfA) he
      have hl := a.omitted_band_crossing ha hs hC hcut hf hnow heB hcross
      rcases mem_union.mp hl with hl | hl
      · exact mem_union_left _ (G.cut_mono subset_union_left S hl)
      · exact mem_union_right _ hl

theorem cut_basic_subset {t : Trace G} {i : ℕ} (ha : a.valid) (hpre : a.prefixOK i (t.entry i))
    (hs : a.bandStep t i) {C S : Shore G} (hC : C ∈ a.parts (i+1)) {f : E G}
    (hcut : G.cut (t.bought (i+1)) S = {f})
    (hf : f ∈ G.internal (t.bought (i+1)) C) (hOld : G.cut (t.entry i) S = ∅) :
    (G.cut univ S).erase f ⊆
      G.cut (a.reserve (i+1) (t.bought (i+1)) ∪ a.rest (i+1)) S ∪ a.fresh t i C S := by
  let W := (univ : Edges G) \ a.rest i
  intro e he
  obtain ⟨hne,he⟩ := mem_erase.mp he
  have hcross := ((mem_cut_iff G _ _ _).mp he).2
  have hR : e ∈ a.rest i := by
    by_contra hn
    have hj := joined_of_mem G (mem_sdiff.mpr ⟨mem_univ e,hn⟩ : e ∈ W)
    let C' := G.component W (G.ends e).1
    have hc' : C' ∈ G.components (t.entry i) := hpre.2.2.symm ▸ (mem_components_iff G _ _).mpr ⟨_,rfl⟩
    have hj' := G.joined_componentEdges_of_mem hc'
      ((mem_component_iff G _ _ _).mpr (joined_refl G _ _))
      ((mem_component_iff G _ _ _).mpr hj)
    exact hcross ((joined_iff G _ _ _).mp
      (joined_mono G (fun e he => (G.mem_componentEdges.mp he).1) hj') _ hOld)
  by_cases hh : e ∈ a.rest (i+1)
  · exact mem_union_left _ ((mem_cut_iff G _ _ _).mpr ⟨mem_union_right _ hh,hcross⟩)
  · have hnow : e ∈ a.now i := by rw [a.band_eq_rest_diff]; exact mem_sdiff.mpr ⟨hR,hh⟩
    have heB : e ∉ t.bought (i+1) := by
      intro hB
      exact hne (mem_singleton.mp (hcut ▸ (mem_cut_iff G _ _ _).mpr ⟨hB,hcross⟩))
    have hl := a.omitted_band_crossing ha hs hC hcut hf hnow heB hcross
    rcases mem_union.mp hl with hl | hl
    · exact mem_union_left _ (G.cut_mono subset_union_left S hl)
    · exact mem_union_right _ hl

end WeightedECSS.Graph.Climb
