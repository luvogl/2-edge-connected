module

public import Solution.Terminal.ReplayCoverage
public import Solution.Ascending.LocalCrossings
import Solution.Ascending.GridPrices
import Solution.Graph.ComponentEdges
import Mathlib.Tactic

/-! A reset adds only earlier exterior labels. It preserves the component
partition and reserve, and any surviving cut was already exposed before it. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

theorem history_prefix {t : Trace G} {j i : ℕ} (h : a.history t i) (hj : j ≤ i) : a.history t j :=
  ⟨h.1,h.2.1,h.2.2.1,fun k hk => h.2.2.2 k (hk.trans_le hj)⟩

theorem stored_external {t : Trace G} {j : ℕ} (hs : a.bandStep t j)
    {C : Shore G} (hC : C ∈ a.parts (j+1)) : t.stored j C ⊆ a.external j C := by
  have h := hs.2.2.2.2 C hC
  split at h
  · rw [h.1]
    exact empty_subset _
  · split at h
    · rw [h.2.2]
      exact empty_subset _
    · exact h.2.2.1

theorem reset_label_source {t : Trace G} {i : ℕ} (hr : a.resetRule t i) {e : E G}
    (he : e ∈ t.entry i \ t.bought i) : ∃ j < i, ∃ C ∈ a.parts (j+1), e ∈ t.stored j C := by
  obtain ⟨he,hno⟩ := mem_sdiff.mp he
  unfold resetRule at hr
  split at hr
  · obtain ⟨_,_,_,hr⟩ := hr
    rw [hr] at he
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp ((mem_union.mp he).resolve_left hno)
    obtain ⟨C,hC,he⟩ := mem_biUnion.mp h
    exact ⟨j,mem_range.mp hj,C,(mem_filter.mp hC).1,he⟩
  · exact (hno (hr ▸ he)).elim

theorem reset_reserve_eq {t : Trace G} {i : ℕ} (ha : a.valid) (h : a.history t i)
    (hr : a.resetRule t i) : a.reserve i (t.entry i) = a.reserve i (t.bought i) := by
  apply Subset.antisymm
  · intro e he
    obtain ⟨hraw,hno⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨hraw,fun h => hno (a.reset_bought_subset hr h)⟩
  · intro e he
    obtain ⟨hraw,hno⟩ := mem_sdiff.mp he
    refine mem_sdiff.mpr ⟨hraw,fun he => ?_⟩
    obtain ⟨j,hj,C,hC,hstored⟩ := a.reset_label_source hr (mem_sdiff.mpr ⟨he,hno⟩)
    have hp := h.2.2.2 j hj
    have heX := a.stored_external hp.2.2.2.2 hC hstored
    have hn := a.external_crosses_old hp.2.1 heX
    have heN : e ∈ a.now j := (mem_filter.mp (mem_filter.mp heX).1).1
    obtain ⟨k,_,hraw⟩ := mem_biUnion.mp hraw
    obtain ⟨v,hv,heV⟩ := mem_biUnion.mp hraw
    have he' : e ∈ a.now k := (mem_filter.mp heV).1
    have heq : k = j := G.band_index_eq ha.2.2.1.1 he' heN
    exact hn (a.reserve_source_joined ha hp.2.1 (mem_biUnion.mpr ⟨j,mem_range.mpr (Nat.lt_succ_self _),
      mem_biUnion.mpr ⟨v,heq ▸ hv,heq ▸ heV⟩⟩))

theorem rest_zero_of_valid (ha : a.valid) : (univ : Edges G) \ a.rest 0 = G.free := by
  ext e
  constructor
  · intro he
    by_contra hf
    exact (mem_sdiff.mp he).2 (a.links_pending_zero ha (mem_sdiff.mpr ⟨mem_univ _,hf⟩))
  · intro he
    refine mem_sdiff.mpr ⟨mem_univ _,fun hh => ?_⟩
    have hlt : a.p.top 0 / qGrid < a.d e := (mem_filter.mp hh).2
    rw [ha.2.1.1 e he] at hlt
    exact (not_lt_of_ge (div_nonneg (a.p.top_pos ha.2.2.1.1 0).le (zero_lt_one.trans qGrid_gt_one).le)) hlt

theorem history_bought_prefixOK {t : Trace G} {i : ℕ} (ha : a.valid) (h : a.history t i) :
    a.prefixOK i (t.bought i) := by
  cases i with
  | zero =>
    rw [h.2.1]
    refine ⟨Subset.rfl,disjoint_left.mpr ?_,?_⟩
    · intro e hf he
      exact (mem_sdiff.mp ((a.rest_zero_of_valid ha).symm ▸ hf)).2 he
    · change G.components G.free = G.components (univ \ a.rest 0)
      rw [a.rest_zero_of_valid ha]
  | succ i => exact (h.2.2.2 i (Nat.lt_succ_self _)).2.2.2.2.2.2.1

theorem history_entry_prefixOK {t : Trace G} {i : ℕ} (ha : a.valid) (h : a.history t i)
    (hr : a.resetRule t i) : a.prefixOK i (t.entry i) := by
  have hp := a.history_bought_prefixOK ha h
  have hsub := a.reset_bought_subset hr
  let W := (univ : Edges G) \ a.rest i
  have hW : t.entry i ⊆ W := by
    intro e he
    by_cases hB : e ∈ t.bought i
    · exact mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp hp.2.1 hB⟩
    · obtain ⟨j,hj,C,hC,heZ⟩ := a.reset_label_source hr (mem_sdiff.mpr ⟨he,hB⟩)
      have hs := (h.2.2.2 j hj).2.2.2.2
      have heN : e ∈ a.now j := (mem_filter.mp (mem_filter.mp (a.stored_external hs hC heZ)).1).1
      rw [a.band_eq_rest_diff] at heN
      exact mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp heN).2
        ((antitone_nat_of_succ_le (a.rest_succ_subset ha)) (Nat.succ_le_iff.mpr hj) h)⟩
  refine ⟨hp.1.trans hsub,disjoint_left.mpr (fun _ he => (mem_sdiff.mp (hW he)).2),?_⟩
  change G.components (t.entry i) = G.components W
  ext C
  constructor
  · intro hC
    obtain ⟨u,hu⟩ := (G.mem_components_iff _ _).mp hC
    refine (G.mem_components_iff _ _).mpr ⟨u,?_⟩
    rw [← hu]
    ext w
    simp only [G.mem_component_iff]
    refine ⟨fun h => ?_,fun h => G.joined_mono hW h⟩
    have hC' : G.component W u ∈ a.parts i := (G.mem_components_iff _ _).mpr ⟨u,rfl⟩
    have hjoin := G.joined_componentEdges_of_mem (hp.2.2.symm ▸ hC')
      ((G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)) ((G.mem_component_iff _ _ _).mpr h)
    exact G.joined_mono (fun _ he => hsub (G.mem_componentEdges.mp he).1) hjoin
  · intro hC
    obtain ⟨u,hu⟩ := (G.mem_components_iff _ _).mp hC
    refine (G.mem_components_iff _ _).mpr ⟨u,?_⟩
    ext w
    constructor
    · intro hw
      have hjoin := G.joined_mono hW ((G.mem_component_iff _ _ _).mp hw)
      exact hu ▸ (G.mem_component_iff _ _ _).mpr hjoin
    · intro hw
      have huC : u ∈ C := hu ▸ (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
      have hc : C ∈ a.parts i := hC
      have hj := G.joined_componentEdges_of_mem (hp.2.2.symm ▸ hc) huC hw
      exact (G.mem_component_iff _ _ _).mpr (G.joined_mono (fun _ he => hsub (G.mem_componentEdges.mp he).1) hj)

theorem replay_reserve_subset {t : Trace G} {i k : ℕ} (ha : a.valid) (h : a.history t i)
    (hr : a.resetRule t i) (hk : k ≤ i) :
    a.reserve k (t.bought k) ⊆ a.reserve i (t.entry i) := by
  rw [a.reset_reserve_eq ha h hr]
  have hn : ∀ j : ℕ, a.reserve (min j i) (t.bought (min j i)) ⊆
      a.reserve (min (j+1) i) (t.bought (min (j+1) i)) := by
    intro j
    by_cases hj : j < i
    · rw [min_eq_left hj.le,min_eq_left (Nat.succ_le_iff.mpr hj)]
      have hh := h.2.2.2 j hj
      rw [← a.reset_reserve_eq ha (a.history_prefix h hj.le) hh.1]
      exact a.bandStep_reserve_mono ha hh.2.2.2.2
    · rw [min_eq_right (Nat.le_of_not_gt hj),min_eq_right (by omega : i ≤ j+1)]
  have he := monotone_nat_of_le_succ (f := fun j => a.reserve (min j i) (t.bought (min j i))) hn hk
  simpa only [min_eq_left hk,min_self] using he

end WeightedECSS.Graph.Climb
