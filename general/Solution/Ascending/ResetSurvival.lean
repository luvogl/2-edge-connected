module

public import Solution.Ascending.ResetHistory
import Solution.Graph.ComponentEdges
import Mathlib.Tactic

/-! A deferred crossing fixes the location of the surviving bridge in the
earlier prefix. Restricting the purchase preserves its exposure. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem internal_of_connected_crossing_in_larger {A B : Edges G} {S C : Shore G}
    {u v : V G} {f : E G} (hAB : A ⊆ B) (hC : C ∈ G.components A)
    (hu : u ∈ C) (hv : v ∈ C) (hsep : ¬ (u ∈ S ↔ v ∈ S)) (hcut : G.cut B S = {f}) :
    f ∈ G.internal A C := by
  have hconn := G.joined_componentEdges_of_mem hC hu hv
  have hne : G.cut (G.componentEdges A C) S ≠ ∅ :=
    fun he => hsep ((G.joined_iff _ _ _).mp hconn S he)
  obtain ⟨g,hg⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨hg,hsep'⟩ := (G.mem_cut_iff _ _ _).mp hg
  have hgA := (G.mem_componentEdges.mp hg).1
  have heq : g = f := mem_singleton.mp (hcut ▸ (G.mem_cut_iff _ _ _).mpr ⟨hAB hgA,hsep'⟩)
  exact G.internal_of_connected_crossing hC hu hv hsep
    (G.cut_of_subset_of_singleton hAB hcut (heq ▸ hgA))

namespace Climb

variable {G : Graph} (a : Climb G)

theorem replay_earlier_exposed {t : Trace G} {i k : ℕ} (ha : a.valid) (h : a.history t i)
    (hr : a.resetRule t i) (hki : k ≤ i) {S : Shore G} {f : E G}
    (hex : f ∈ G.exposedBridges a.x (t.entry i) (a.reserve i (t.entry i)))
    (hcut : G.cut (t.entry i) S = {f}) (hf : f ∈ t.bought k) :
    f ∈ G.exposedBridges a.x (t.bought k) (a.reserve k (t.bought k)) ∧ G.cut (t.bought k) S = {f} := by
  have hsub := (a.replay_bought_subset h hki).trans (a.reset_bought_subset hr)
  have hc := G.cut_of_subset_of_singleton hsub hcut hf
  have hpre := a.history_bought_prefixOK ha (a.history_prefix h hki)
  obtain ⟨g,hg,hc'⟩ := G.exposed_restrict (fun e => (ha.1.2.2.2.1.1.1 e).1) hsub
    (a.replay_reserve_subset ha h hr hki) (fun _ he => a.reserve_joined ha hpre he) hc hcut hex
  have heq : g = f := by simpa only [singleton_inj] using hc'.symm.trans hc
  exact ⟨heq ▸ hg,hc⟩

theorem reset_cut_preserved {t : Trace G} {i : ℕ} (ha : a.valid) (h : a.history t i)
    (hr : a.resetRule t i) {S : Shore G} {f : E G}
    (hex : f ∈ G.exposedBridges a.x (t.entry i) (a.reserve i (t.entry i)))
    (hcut : G.cut (t.entry i) S = {f}) :
    f ∈ G.exposedBridges a.x (t.bought i) (a.reserve i (t.bought i)) ∧ G.cut (t.bought i) S = {f} := by
  let C := G.component (t.entry i) (G.ends f).1
  have hC : C ∈ G.components (t.entry i) := (G.mem_components_iff _ _).mpr ⟨_,rfl⟩
  have heC : C ∈ a.parts i := (a.history_entry_prefixOK ha h hr).2.2 ▸ hC
  have hbC : C ∈ G.components (t.bought i) := (a.history_bought_prefixOK ha h).2.2.symm ▸ heC
  have hfL : (G.ends f).1 ∈ C := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
  have hfR : (G.ends f).2 ∈ C := (G.mem_component_iff _ _ _).mpr (G.joined_of_mem (mem_filter.mp hex).1)
  have hsep := ((G.mem_cut_iff _ _ _).mp (hcut ▸ mem_singleton_self f)).2
  have hf := G.internal_of_connected_crossing_in_larger (a.reset_bought_subset hr) hbC hfL hfR hsep hcut
  exact a.replay_earlier_exposed ha h hr le_rfl hex hcut (mem_filter.mp hf).1

theorem deferred_source_has_crossing {t : Trace G} {i j : ℕ} (h : a.history t i)
    (hr : a.resetRule t i) (hji : j < i) {S C : Shore G} (hC : C ∈ a.parts (j+1))
    (hD : (G.cut (a.external j C \ t.entry i) S).Nonempty) {f : E G}
    (hcut : G.cut (t.entry i) S = {f}) : f ∈ G.internal (t.bought (j+1)) C := by
  obtain ⟨e,he⟩ := hD
  obtain ⟨he,hsep⟩ := (G.mem_cut_iff _ _ _).mp he
  obtain ⟨_,heL,heR⟩ := mem_filter.mp (mem_filter.mp (mem_sdiff.mp he).1).1
  have hs := (h.2.2.2 j hji).2.2.2.2
  have hC' : C ∈ G.components (t.bought (j+1)) := hs.2.2.1.2.2.symm ▸ hC
  have hsub := (a.replay_bought_subset h (Nat.succ_le_iff.mpr hji)).trans (a.reset_bought_subset hr)
  exact G.internal_of_connected_crossing_in_larger hsub hC' heL heR hsep hcut

theorem fresh_survives {t : Trace G} {i k : ℕ} (h : a.history t i) (hr : a.resetRule t i)
    (hki : k < i) {S C : Shore G} {f : E G} (hcut : G.cut (t.entry i) S = {f})
    (hf : f ∈ t.bought (k+1)) : a.fresh t k C S = G.cut (a.external k C \ t.entry i) S := by
  have hsub := (a.replay_bought_subset h (Nat.succ_le_iff.mpr hki)).trans (a.reset_bought_subset hr)
  refine Subset.antisymm ?_ (G.cut_mono (sdiff_subset_sdiff_right _ hsub) S)
  intro e he
  obtain ⟨he,hsep⟩ := (G.mem_cut_iff _ _ _).mp he
  obtain ⟨heX,heB⟩ := mem_sdiff.mp he
  exact (G.mem_cut_iff _ _ _).mpr ⟨mem_sdiff.mpr ⟨heX,fun he => heB
    ((mem_singleton.mp (hcut ▸ (G.mem_cut_iff _ _ _).mpr ⟨he,hsep⟩)).symm ▸ hf)⟩,hsep⟩

end Climb
end WeightedECSS.Graph
