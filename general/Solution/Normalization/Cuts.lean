module

public import Model
import Solution.Graph.Connectivity
import Solution.Graph.RobustConnectivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Cut and price identities for a valid normalization certificate. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace WeightedECSS.Graph.Reduction

variable {G N : Graph} (R : Reduction G N)

/-- Pull a shore in the normalized graph back to the original vertices. -/
def pullback (S : Shore N) : Shore G := by
  classical
  exact univ.filter fun v => R.vertex v ∈ S

lemma mem_pullback {S : Shore N} {v : V G} : v ∈ R.pullback S ↔ R.vertex v ∈ S := by
  classical
  simp [pullback]

lemma pullback_proper (hr : R.valid G) {S : Shore N} (hS : N.proper S) : G.proper (R.pullback S) := by
  obtain ⟨u, hu⟩ := hS.1
  obtain ⟨u', rfl⟩ := hr.1 u
  refine ⟨⟨u', (mem_pullback R).mpr hu⟩, ?_⟩
  intro he
  apply hS.2
  apply eq_univ_of_forall
  intro v
  obtain ⟨v', rfl⟩ := hr.1 v
  exact (mem_pullback R).mp (he.symm ▸ mem_univ v')

lemma edge_crossing {S : Shore N} (hr : R.valid G) (e : E N) :
    ¬ ((G.ends (R.edge e)).1 ∈ R.pullback S ↔ (G.ends (R.edge e)).2 ∈ R.pullback S) ↔
    ¬ ((N.ends e).1 ∈ S ↔ (N.ends e).2 ∈ S) := by
  simp only [mem_pullback, (hr.2.2.2.2.1 e).1]

lemma cut_image (hr : R.valid G) (A : Edges N) (S : Shore N) :
    (N.cut A S).image R.edge = G.cut (A.image R.edge) (R.pullback S) := by
  classical
  ext e
  constructor
  · rintro he
    obtain ⟨f, hf, rfl⟩ := mem_image.mp he
    obtain ⟨hfA, hc⟩ := (mem_cut_iff N _ _ _).mp hf
    exact (mem_cut_iff G _ _ _).mpr ⟨mem_image_of_mem _ hfA, (edge_crossing R hr f).mpr hc⟩
  · intro he
    obtain ⟨hfA, hc⟩ := (mem_cut_iff G _ _ _).mp he
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hfA
    exact mem_image_of_mem _ ((mem_cut_iff N _ _ _).mpr ⟨hf, (edge_crossing R hr f).mp hc⟩)

lemma free_iff_free (hr : R.valid G) (e : E N) : e ∈ N.free ↔ R.edge e ∈ G.free := by
  simp only [mem_free_iff, (hr.2.2.2.2.1 e).2.2]

lemma price_image (hr : R.valid G) (A : Edges N) : N.price A = G.price (A.image R.edge) := by
  unfold price
  rw [sum_image hr.2.1.injective.injOn]
  exact sum_congr rfl fun e _ => (hr.2.2.2.2.1 e).2.2

lemma price_lift (hr : R.valid G) (A : Edges N) : G.price (R.liftEdges G A) = N.price A := by
  rw [price_image R hr]
  unfold liftEdges price
  symm
  apply sum_subset subset_union_right
  intro e he hnot
  exact (mem_free_iff G e).mp ((mem_union.mp he).resolve_right hnot)

lemma cut_image_in_lift (hr : R.valid G) (A : Edges N) (S : Shore N) :
    (N.cut A S).image R.edge ⊆ G.cut (R.liftEdges G A) (R.pullback S) := by
  rw [cut_image R hr]
  exact cut_mono G subset_union_right _

lemma pullback_image_of_small_cut (hr : R.valid G) (U : Shore G)
    (hsmall : ¬ 2 ≤ (G.cut G.free U).card) : R.pullback (U.image R.vertex) = U := by
  classical
  have hsame {u v : V G} (he : R.vertex u = R.vertex v) : (u ∈ U ↔ v ∈ U) := by
    by_contra h
    exact hsmall (robust_crossing_cut G ((hr.2.2.1 _ _).mp he) h)
  ext u
  rw [mem_pullback, mem_image]
  exact ⟨fun ⟨v, hv, he⟩ => (hsame he).mp hv, fun hu => ⟨u, hu, rfl⟩⟩

/-- Every cut splitting a contracted component is protected by the original free edges. -/
lemma feasible_lift (hr : R.valid G) {A : Edges N} (hA : N.feasible A) :
    G.feasible (R.liftEdges G A) := by
  classical
  intro U hU
  by_cases hlarge : 2 ≤ (G.cut G.free U).card
  · exact hlarge.trans (card_le_card (cut_mono G subset_union_left U))
  let S := U.image R.vertex
  have hS : R.pullback S = U := pullback_image_of_small_cut R hr U hlarge
  have hn : N.proper S := by
    cases hU.1 with
    | intro u hu =>
      refine ⟨⟨R.vertex u, mem_image_of_mem _ hu⟩, fun he => hU.2 ?_⟩
      apply eq_univ_of_forall
      intro v
      exact hS ▸ (mem_pullback R).mpr (he.symm ▸ mem_univ (R.vertex v))
  have hc := card_le_card (cut_image_in_lift R hr A S)
  rw [card_image_of_injective _ hr.2.1.injective, hS] at hc
  exact (hA S hn).trans hc

lemma free_forest (hr : R.valid G) : N.forest N.free := by
  classical
  intro e he
  have heG := (free_iff_free R hr e).mp he
  have hnot : ¬ G.robust G.free (G.ends (R.edge e)).1 (G.ends (R.edge e)).2 := by
    intro h
    have heq := (hr.2.2.1 _ _).mpr h
    have hpair := (hr.2.2.2.2.1 e).1
    exact (hr.2.2.2.2.1 e).2.1 (by simpa [hpair] using heq)
  have hb : G.bridge G.free (R.edge e) := by
    by_contra h
    exact hnot ((robust_ends_iff_not_bridge G heG).mpr h)
  obtain ⟨U, hs, hcut⟩ := bridge_cut G hb
  have hsize : ¬ 2 ≤ (G.cut G.free U).card := by simp [hcut]
  let S := U.image R.vertex
  have hS : R.pullback S = U := pullback_image_of_small_cut R hr U hsize
  have hcross : ¬ ((N.ends e).1 ∈ S ↔ (N.ends e).2 ∈ S) :=
    (edge_crossing R hr e).mp (hS.symm ▸ (fun h => hs.2 (h.mp hs.1)))
  have hsingle : N.cut N.free S = {e} := by
    apply Subset.antisymm
    · intro f hf
      have hmem : R.edge f ∈ G.cut G.free U := by
        have hh := mem_image_of_mem R.edge hf
        rw [cut_image R hr, hS] at hh
        exact cut_mono G (fun g hg => by
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hg
          exact (free_iff_free R hr i).mp hi) U hh
      rw [hcut, mem_singleton] at hmem
      exact mem_singleton.mpr (hr.2.1.injective hmem)
    · exact singleton_subset_iff.mpr ((mem_cut_iff N _ _ _).mpr ⟨he, hcross⟩)
  refine ⟨he, fun h => hcross (((joined_iff N _ _ _).mp h) S ?_)⟩
  rw [cut_erase, hsingle, erase_singleton]

lemma kept_of_crossing (hr : R.valid G) {e : E G} {S : Shore N}
    (h : ¬ ((G.ends e).1 ∈ R.pullback S ↔ (G.ends e).2 ∈ R.pullback S)) :
    ∃ i : E N, R.edge i = e := by
  have hn : R.vertex (G.ends e).1 ≠ R.vertex (G.ends e).2 := by
    intro he
    exact h (by simp only [mem_pullback,he])
  obtain ⟨i,_,hi⟩ := mem_image.mp (hr.2.2.2.2.2 e hn)
  exact ⟨i,hi⟩

@[expose] def project (A : Edges G) : Edges N := univ.filter fun e => R.edge e ∈ A

lemma cut_project (hr : R.valid G) (A : Edges G) (S : Shore N) :
    (N.cut (R.project A) S).image R.edge = G.cut A (R.pullback S) := by
  rw [cut_image R hr]
  apply Subset.antisymm
  · apply cut_mono
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hi).2
  · intro e he
    obtain ⟨heA,hcross⟩ := (mem_cut_iff G _ _ _).mp he
    obtain ⟨i,rfl⟩ := R.kept_of_crossing hr hcross
    exact (mem_cut_iff G _ _ _).mpr ⟨mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,heA⟩),hcross⟩

lemma feasible_project (hr : R.valid G) {A : Edges G} (hA : G.feasible A) :
    N.feasible (R.project A) := by
  intro S hS
  have h := hA _ (R.pullback_proper hr hS)
  rw [← R.cut_project hr,card_image_of_injective _ hr.2.1.injective] at h
  exact h

lemma integral_lift (hr : R.valid G) {A : Edges N} (hA : N.feasible A) :
    G.integral (R.liftEdges G A) :=
  ⟨R.feasible_lift hr hA,subset_union_left⟩

end WeightedECSS.Graph.Reduction
