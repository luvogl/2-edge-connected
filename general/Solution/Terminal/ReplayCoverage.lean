module

public import Solution.Ascending.AwayCrossings
import Mathlib.Tactic

/-! Purchases persist through the recorded prefix. An omitted label which
has passed through a band is either reserve or an exterior deferral. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

theorem reset_bought_subset {t : Trace G} {i : ℕ} (h : a.resetRule t i) : t.bought i ⊆ t.entry i := by
  unfold resetRule at h
  by_cases hr : Climb.resetAt t i
  · rw [ite_eq_left hr] at h
    obtain ⟨_,_,_,he⟩ := h
    rw [he]
    exact subset_union_left
  · rw [ite_eq_right hr] at h
    exact le_of_eq h.symm

theorem entry_zero {t : Trace G} (h : a.resetRule t 0) : t.entry 0 = t.bought 0 := by
  unfold resetRule at h
  by_cases hr : Climb.resetAt t 0
  · rw [ite_eq_left hr] at h
    obtain ⟨_,_,_,he⟩ := h
    simpa using he
  · rwa [ite_eq_right hr] at h

theorem replay_bought_subset {t : Trace G} {i : ℕ} (h : a.history t i) {k : ℕ} (hk : k ≤ i) :
    t.bought k ⊆ t.bought i := by
  have hn : ∀ j : ℕ, t.bought (min j i) ⊆ t.bought (min (j+1) i) := by
    intro j
    by_cases hj : j < i
    · rw [min_eq_left hj.le,min_eq_left (Nat.succ_le_iff.mpr hj)]
      have hh := h.2.2.2 j hj
      exact (a.reset_bought_subset hh.1).trans hh.2.2.2.2.1
    · rw [min_eq_right (Nat.le_of_not_gt hj),min_eq_right (by omega : i ≤ j+1)]
  have he := monotone_nat_of_le_succ (f := fun j => t.bought (min j i)) hn hk
  simpa only [min_eq_left hk,min_self] using he

theorem links_pending_zero (ha : a.valid) : G.links ⊆ a.rest 0 := by
  intro e he
  obtain ⟨j,_,hj⟩ := ha.2.2.1.2.2.2.2.2 e he
  have he' : e ∈ a.now j := hj
  rw [a.band_eq_rest_diff] at he'
  exact (antitone_nat_of_succ_le (a.rest_succ_subset ha)) (Nat.zero_le j) (mem_sdiff.mp he').1

theorem pending_crossed_band {k i : ℕ} (hki : k ≤ i) {e : E G}
    (hstart : e ∈ a.rest k) (hend : e ∉ a.rest i) : ∃ j, k ≤ j ∧ j < i ∧ e ∈ a.now j := by
  induction i with
  | zero =>
    have he : k = 0 := by omega
    subst k
    exact (hend hstart).elim
  | succ i ih =>
    by_cases h : k ≤ i
    · by_cases hi : e ∈ a.rest i
      · exact ⟨i,h,Nat.lt_succ_self _,by rw [a.band_eq_rest_diff]; exact mem_sdiff.mpr ⟨hi,hend⟩⟩
      · obtain ⟨j,hj,hji,he⟩ := ih h hi
        exact ⟨j,hj,hji.trans (Nat.lt_succ_self _),he⟩
    · have he : k = i+1 := by omega
      subst k
      exact (hend hstart).elim

theorem omitted_label_at {t : Trace G} {j i : ℕ} (ha : a.valid) (hji : j < i) {S : Shore G}
    {e : E G} (he : e ∈ G.cut (a.now j) S) (hno : e ∉ t.entry i) :
    e ∈ G.cut (a.reserve i (t.entry i)) S ∨
      ∃ C ∈ a.parts (j+1), e ∈ G.cut (a.external j C \ t.entry i) S := by
  obtain ⟨he,hsep⟩ := (G.mem_cut_iff _ _ _).mp he
  let W := (univ : Edges G) \ a.rest j
  let W' := (univ : Edges G) \ a.rest (j+1)
  let V := G.component W (G.ends e).1
  let C := G.component W' (G.ends e).1
  have hv : V ∈ a.parts j := (G.mem_components_iff _ _).mpr ⟨_,rfl⟩
  have hc : C ∈ a.parts (j+1) := (G.mem_components_iff _ _).mpr ⟨_,rfl⟩
  have hL : (G.ends e).1 ∈ V := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
  by_cases hR : (G.ends e).2 ∈ V
  · left
    exact (G.mem_cut_iff _ _ _).mpr ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨j,mem_range.mpr hji,
      mem_biUnion.mpr ⟨V,hv,mem_filter.mpr ⟨he,hL,hR⟩⟩⟩,hno⟩,hsep⟩
  · right
    have heW' : e ∈ W' := by
      have hh := he
      rw [a.band_eq_rest_diff] at hh
      exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hh).2⟩
    have hL' : (G.ends e).1 ∈ C := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
    have hR' : (G.ends e).2 ∈ C := (G.mem_component_iff _ _ _).mpr (G.joined_of_mem heW')
    have hVC := G.component_subset_of_mem (sdiff_subset_sdiff_right univ (a.rest_succ_subset ha j)) hc hL'
    refine ⟨C,hc,(G.mem_cut_iff _ _ _).mpr ⟨mem_sdiff.mpr ⟨?_,hno⟩,hsep⟩⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨he,hL',hR'⟩,V,mem_filter.mpr ⟨hv,hVC⟩,
      (G.mem_cut_iff _ _ _).mpr ⟨mem_univ _,fun h => hR (h.mp hL)⟩⟩

theorem no_deferral_pending_cover {t : Trace G} {i k : ℕ} (ha : a.valid) (hki : k ≤ i)
    {S : Shore G} {f : E G} (hcut : G.cut (t.entry i) S = {f})
    (hlast : ∀ j, k ≤ j → j < i → ∀ C ∈ a.parts (j+1),
      G.cut (a.external j C \ t.entry i) S = ∅) :
    (G.cut (a.rest k) S).erase f ⊆ G.cut (a.reserve i (t.entry i) ∪ a.rest i) S := by
  intro e he
  obtain ⟨hne,he⟩ := mem_erase.mp he
  obtain ⟨hstart,hsep⟩ := (G.mem_cut_iff _ _ _).mp he
  by_cases hend : e ∈ a.rest i
  · exact (G.mem_cut_iff _ _ _).mpr ⟨mem_union_right _ hend,hsep⟩
  obtain ⟨j,hk,hj,he⟩ := a.pending_crossed_band hki hstart hend
  have hno : e ∉ t.entry i := fun h => hne (mem_singleton.mp (hcut ▸
    (G.mem_cut_iff _ _ _).mpr ⟨h,hsep⟩))
  rcases a.omitted_label_at ha hj ((G.mem_cut_iff _ _ _).mpr ⟨he,hsep⟩) hno with hR | hD
  · exact G.cut_mono subset_union_left S hR
  · obtain ⟨C,hC,he⟩ := hD
    exact (notMem_empty e (hlast j hk hj C hC ▸ he)).elim

theorem basic_pending_cover {t : Trace G} {i : ℕ} (ha : a.valid) (hp : a.prefixOK i (t.entry i))
    {S : Shore G} {f : E G} (hcut : G.cut (t.entry i) S = {f}) :
    (G.cut univ S).erase f ⊆ (G.cut (a.rest 0) S).erase f := by
  intro e he
  obtain ⟨hne,he⟩ := mem_erase.mp he
  have hsep := ((G.mem_cut_iff _ _ _).mp he).2
  have hf : e ∉ G.free := fun hf => hne (mem_singleton.mp (hcut ▸
    (G.mem_cut_iff _ _ _).mpr ⟨hp.1 hf,hsep⟩))
  exact mem_erase.mpr ⟨hne,(G.mem_cut_iff _ _ _).mpr
    ⟨a.links_pending_zero ha (mem_sdiff.mpr ⟨mem_univ _,hf⟩),hsep⟩⟩

theorem reserve_pending_replay {t : Trace G} {i k : ℕ} (ha : a.valid) (hki : k ≤ i)
    {S : Shore G} {f : E G}
    (hcut : G.cut (t.entry i) S = {f}) (hf : f ∈ t.bought k) (hp : a.prefixOK k (t.bought k))
    (hlast : ∀ j, k ≤ j → j < i → ∀ C ∈ a.parts (j+1),
      G.cut (a.external j C \ t.entry i) S = ∅) :
    G.cut (a.reserve k (t.bought k) ∪ a.rest k) S ⊆
      G.cut (a.reserve i (t.entry i) ∪ a.rest i) S := by
  intro e he
  obtain ⟨he,hsep⟩ := (G.mem_cut_iff _ _ _).mp he
  rcases mem_union.mp he with hR | hP
  · obtain ⟨hraw,hno⟩ := mem_sdiff.mp hR
    obtain ⟨j,hj,hjR⟩ := mem_biUnion.mp hraw
    have hno' : e ∉ t.entry i := fun h => hno
      ((mem_singleton.mp (hcut ▸ (G.mem_cut_iff _ _ _).mpr ⟨h,hsep⟩)).symm ▸ hf)
    exact (G.mem_cut_iff _ _ _).mpr ⟨mem_union_left _ (mem_sdiff.mpr
      ⟨mem_biUnion.mpr ⟨j,mem_range.mpr ((mem_range.mp hj).trans_le hki),hjR⟩,hno'⟩),hsep⟩
  · have hne : e ≠ f := fun he => disjoint_left.mp hp.2.1 hf (he ▸ hP)
    exact a.no_deferral_pending_cover ha hki hcut hlast
      (mem_erase.mpr ⟨hne,(G.mem_cut_iff _ _ _).mpr ⟨hP,hsep⟩⟩)

end WeightedECSS.Graph.Climb
