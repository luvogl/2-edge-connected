module

public import Solution.Ascending.MergerWorkingData
import all Solution.Machines.MaskRanks
import Solution.Ascending.WorkingSplits
import Solution.Graph.ComponentRefinement
import Mathlib.Tactic

/-! Keep the first two incident labels at every working block. The discarded labels are charged to the original degree excess. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

@[expose] def afterTwo {n : ℕ} (W : Finset (Fin n)) : Finset (Fin n) :=
  W \ (W.sort.take 2).toFinset

theorem afterTwo_subset {n : ℕ} (W : Finset (Fin n)) : afterTwo W ⊆ W := sdiff_subset

theorem afterTwo_card {n : ℕ} (W : Finset (Fin n)) : (afterTwo W).card = W.card-2 := by
  have hw : (W.sort.take 2).toFinset ⊆ W := by
    intro x h
    exact (mem_sort _).mp (List.mem_of_mem_take (List.mem_toFinset.mp h))
  have he : (W.sort.take 2).toFinset.card = min 2 W.card := by
    rw [List.toFinset_card_of_nodup ((sort_nodup _ _).take),List.length_take,length_sort]
  rw [afterTwo,card_sdiff_of_subset hw,he]
  omega

theorem afterTwo_spec {n : ℕ} (W : Finset (Fin n)) {e : Fin n} (he : e ∈ W) :
    e ∈ afterTwo W ↔ 2 ≤ ((setWord W).take e.val).countP id := by
  have he' : e ∈ W.sort := (mem_sort _).mpr he
  rw [sorted_idx_prefix W e he,afterTwo,mem_sdiff,List.mem_toFinset,List.mem_take_iff_idxOf_lt he']
  simp [he]
  omega


namespace Graph.Climb.PurchaseSite

variable (c : PurchaseSite)

@[expose] def discardIn (D : Shore c.G) : Edges c.G :=
  (c.a.blocks c.i c.A D).biUnion fun B => afterTwo (c.G.cut c.A B)

@[expose] def discard : Edges c.G := c.kids.biUnion c.discardIn

theorem discardIn_supported {D : Shore c.G} (hD : D ∈ c.kids) : c.discardIn D ⊆ c.G.internal c.old D := by
  intro e he
  obtain ⟨B,hB,he⟩ := mem_biUnion.mp he
  have hd : D ∈ c.a.parts c.i := (mem_filter.mp hD).1
  have he' : e ∈ c.G.cut c.A B := afterTwo_subset _ he
  rw [← c.a.workingLabels_cut c.pre hd hB] at he'
  exact (c.G.mem_cut_iff _ _ _).mp he' |>.1

theorem discard_supported : c.discard ⊆ c.G.internal c.old c.C := by
  intro e he
  obtain ⟨D,hD,he⟩ := mem_biUnion.mp he
  obtain ⟨hf,hu,hv⟩ := mem_filter.mp (c.discardIn_supported hD he)
  exact mem_filter.mpr ⟨hf,(mem_filter.mp hD).2 hu,(mem_filter.mp hD).2 hv⟩

theorem discardIn_card {D : Shore c.G} (hD : D ∈ c.kids) :
    (c.discardIn D).card ≤ (c.a.leaves c.i c.A D).card - 2 := by
  refine card_biUnion_le.trans ?_
  simp only [afterTwo_card]
  exact (c.a.working_excess c.pre (mem_filter.mp hD).1).le

theorem discard_splits : c.Splits c.discard := by
  refine ⟨c.discard_supported,?_,?_⟩
  · have hcharge (D : Shore c.G) (hD : D ∈ c.kids) : ((c.discardIn D).card : ℝ) ≤ 4*c.a.account c.i D := by
      have hd : D ∈ c.a.parts c.i := (mem_filter.mp hD).1
      have h := c.discardIn_card hD
      by_cases hl : 3 ≤ (c.a.leaves c.i c.A D).card
      · obtain ⟨h₁,h₂⟩ := c.a.leaves_charge c.ready.1 c.pre c.age_le c.invariant hd hl
        have hc : ((c.discardIn D).card : ℝ) ≤ (((c.a.leaves c.i c.A D).card - 2 : ℕ) : ℝ) := by exact_mod_cast h
        rw [Nat.cast_sub (by omega : 2 ≤ (c.a.leaves c.i c.A D).card),Nat.cast_ofNat] at hc
        linarith only [h₁,h₂,hc]
      · have hb := c.ready.1.1.2.2.2.1.1
        have hSlack := c.G.halfSlack_nonneg hb D (c.G.components_nonempty _ hd)
        have hInside := c.G.mass_nonneg (fun e => (hb.1 e).1) (c.G.internal (c.a.rest c.i) D)
        simp only [show (c.discardIn D).card = 0 by omega,Nat.cast_zero,Climb.account,Climb.insideMass]
        linarith only [hSlack,hInside]
    have hc : (c.discard.card : ℝ) ≤ ∑ D ∈ c.kids, ((c.discardIn D).card : ℝ) := by exact_mod_cast card_biUnion_le
    exact hc.trans (by rw [Climb.U,mul_sum]; exact sum_le_sum hcharge)
  · intro D hD
    constructor
    · refine (card_le_card ?_).trans (c.discardIn_card hD)
      intro e he
      obtain ⟨he,hL,_⟩ := mem_filter.mp he
      obtain ⟨V,hV,he⟩ := mem_biUnion.mp he
      have hV' := (mem_filter.mp (c.discardIn_supported hV he)).2.1
      have heq : V = D := by
        by_contra hn
        exact disjoint_left.mp (c.G.components_disjoint _ V (mem_filter.mp hV).1 D (mem_filter.mp hD).1 hn) hV' hL
      exact heq ▸ he
    · intro B hB
      let W := c.G.cut c.A B
      have hsub : c.G.cut (c.A \ c.discard) B ⊆ (W.sort.take 2).toFinset := by
        intro e he
        have hA := (c.G.mem_cut_iff _ _ _).mp he
        have hW : e ∈ W := (c.G.mem_cut_iff _ _ _).mpr ⟨(mem_sdiff.mp hA.1).1,hA.2⟩
        by_contra hn
        have hr : e ∈ afterTwo W := mem_sdiff.mpr ⟨hW,hn⟩
        exact (mem_sdiff.mp hA.1).2 (mem_biUnion.mpr ⟨D,hD,mem_biUnion.mpr ⟨B,hB,hr⟩⟩)
      exact (card_le_card hsub).trans ((List.toFinset_card_le _).trans (by simp))

private theorem parent_label_child {e : E c.G} (he : e ∈ c.G.internal c.old c.C) :
    ∃ D ∈ c.kids, (c.G.ends e).1 ∈ D ∧ (c.G.ends e).2 ∈ D := by
  obtain ⟨hOld,hL,_⟩ := mem_filter.mp he
  have hL' : (c.G.ends e).1 ∈ c.kids.biUnion id := by rw [c.a.kids_biUnion c.ready.1 c.i c.C c.parent]; exact hL
  obtain ⟨D,hD,hLD⟩ := mem_biUnion.mp hL'
  have hPart : D ∈ c.G.components c.A := c.pre.2.2.symm ▸ (mem_filter.mp hD).1
  exact ⟨D,hD,hLD,(c.G.componentEnds hPart (c.a.workingForest_subset c.i c.A hOld)).mp hLD⟩

private theorem endpoint_block {e : E c.G} (ho : e ∈ c.old) {D : Shore c.G} (hD : D ∈ c.kids)
    (side : Bool) (hu : (if side then (c.G.ends e).2 else (c.G.ends e).1) ∈ D) :
    let u := if side then (c.G.ends e).2 else (c.G.ends e).1
    let B := c.G.component c.inside u
    B ∈ c.a.blocks c.i c.A D ∧ e ∈ c.G.cut c.A B := by
  let u := if side then (c.G.ends e).2 else (c.G.ends e).1
  let B := c.G.component c.inside u
  have hPart : D ∈ c.G.components c.A := c.pre.2.2.symm ▸ (mem_filter.mp hD).1
  have hB : B ∈ c.a.blocks c.i c.A D := mem_filter.mpr
    ⟨(c.G.mem_components_iff _ _).mpr ⟨u,rfl⟩,c.G.component_subset_of_mem sdiff_subset hPart hu⟩
  have hb := (mem_filter.mp ho).2.1
  have hn : ¬ c.G.joined c.inside (c.G.ends e).1 (c.G.ends e).2 := by
    apply mt (c.G.joined_mono ?_) hb.2
    intro f hf
    exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp hf).2 (h.symm ▸ ho),(mem_sdiff.mp hf).1⟩
  refine ⟨hB,(c.G.mem_cut_iff _ _ _).mpr ⟨hb.1,?_⟩⟩
  cases side <;> simp only [Bool.false_eq_true,ite_false,ite_true,B,u,c.G.mem_component_iff]
  · exact fun h => hn (h.mp (c.G.joined_refl _ _))
  · exact fun h => hn (c.G.joined_symm (h.mpr (c.G.joined_refl _ _)))

theorem mem_discard_iff (e : E c.G) : e ∈ c.discard ↔ e ∈ c.G.internal c.old c.C ∧
    (2 ≤ ((setWord (c.G.cut c.A (c.G.component c.inside (c.G.ends e).1))).take e.val).countP id ∨
     2 ≤ ((setWord (c.G.cut c.A (c.G.component c.inside (c.G.ends e).2))).take e.val).countP id) := by
  constructor
  · intro he
    refine ⟨c.discard_supported he,?_⟩
    obtain ⟨D,hD,he⟩ := mem_biUnion.mp he
    obtain ⟨B,hB,he⟩ := mem_biUnion.mp he
    have hb : B ∈ c.G.components c.inside := (mem_filter.mp hB).1
    have hc := afterTwo_subset _ he
    have hc' := (c.G.mem_cut_iff _ _ _).mp hc |>.2
    by_cases h : (c.G.ends e).1 ∈ B
    · rw [← c.G.component_eq_of_mem hb h] at he hc
      exact Or.inl ((afterTwo_spec _ hc).mp he)
    · have h' : (c.G.ends e).2 ∈ B := by by_contra hn; exact hc' (iff_of_false h hn)
      rw [← c.G.component_eq_of_mem hb h'] at he hc
      exact Or.inr ((afterTwo_spec _ hc).mp he)
  · rintro ⟨he,h⟩
    obtain ⟨D,hD,hu,hv⟩ := c.parent_label_child he
    have ho := (mem_filter.mp he).1
    apply mem_biUnion.mpr
    refine ⟨D,hD,?_⟩
    rcases h with h | h
    · obtain ⟨hW,hC⟩ := c.endpoint_block ho hD false hu
      exact mem_biUnion.mpr ⟨_,hW,(afterTwo_spec _ hC).mpr h⟩
    · obtain ⟨hW,hC⟩ := c.endpoint_block ho hD true hv
      exact mem_biUnion.mpr ⟨_,hW,(afterTwo_spec _ hC).mpr h⟩

end Graph.Climb.PurchaseSite

namespace Graph.Climb.Merger

variable (c : Merger)

abbrev discard : Edges c.G := c.site.discard

theorem discard_splits : c.Splits c.discard := c.site.discard_splits

theorem mem_discard_iff (e : E c.G) : e ∈ c.discard ↔ e ∈ c.G.internal c.old c.C ∧
    (2 ≤ ((setWord (c.G.cut c.A (c.G.component c.inside (c.G.ends e).1))).take e.val).countP id ∨
     2 ≤ ((setWord (c.G.cut c.A (c.G.component c.inside (c.G.ends e).2))).take e.val).countP id) :=
  c.site.mem_discard_iff e

end Graph.Climb.Merger
end WeightedECSS
