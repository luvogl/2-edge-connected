module

public import Solution.Ascending.UpperMST
public import Solution.Graph.ClusterHierarchy
import Mathlib.Tactic

/-! Each positive-price cluster contributes to exactly one upper grid band. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

theorem upper_below (ha : a.valid) (i : ℕ) :
    G.below (G.upper a.d a.p) (a.p.top i) = univ \ a.rest i := by
  ext e
  simp only [below,mem_filter,mem_univ,true_and,mem_sdiff]
  by_cases hf : e ∈ G.free
  · rw [G.upper_eq_zero_of_free ha.2.2.1.1 ha.2.1 hf]
    have hn : e ∉ a.rest i := by
      intro he
      have h := (mem_filter.mp he).2
      rw [ha.2.1.1 e hf] at h
      exact (not_lt_of_ge (div_nonneg (a.p.top_pos ha.2.2.1.1 i).le
        (zero_lt_one.trans qGrid_gt_one).le)) h
    exact iff_of_true (a.p.top_pos ha.2.2.1.1 i) hn
  · obtain ⟨j,hj,h⟩ := ha.2.2.1.2.2.2.2.2 e (mem_sdiff.mpr ⟨mem_univ _,hf⟩)
    rw [G.upper_eq_top ha.2.2.1.1 hj h,a.mem_rest_of_band ha h,
      (a.p.top_strictMono ha.2.2.1.1).lt_iff_lt,not_le]

private theorem upper_price_levels (ha : a.valid) {r : ℚ} (hr : r ∈ G.priceLevels (G.upper a.d a.p)) :
    r = 0 ∨ ∃ i < a.p.count, a.p.top i = r := by
  rcases mem_insert.mp hr with rfl | hr
  · exact Or.inl rfl
  · obtain ⟨e,_,rfl⟩ := mem_image.mp hr
    by_cases h : e ∈ G.free
    · exact Or.inl (G.upper_eq_zero_of_free ha.2.2.1.1 ha.2.1 h)
    · obtain ⟨i,hi,he⟩ := ha.2.2.1.2.2.2.2.2 e (mem_sdiff.mpr ⟨mem_univ _,h⟩)
      exact Or.inr ⟨i,hi,(G.upper_eq_top ha.2.2.1.1 hi he).symm⟩

private def firstAt (i : ℕ) : Finset (Shore G) :=
  (G.clusters (G.upper a.d a.p)).filter fun C =>
    1 < C.card ∧ G.clusterPrice (G.upper a.d a.p) C = a.p.top i

private theorem firstAt_parts (ha : a.valid) {i : ℕ} {C : Shore G} (hC : C ∈ a.firstAt i) :
    C ∈ a.parts (i+1) ∧ G.children (G.upper a.d a.p) C = a.kids i C := by
  let d := G.upper a.d a.p
  have h := (mem_filter.mp hC).2
  have hn := G.birth_nonempty (mem_filter.mp hC).1 h.1
  have hPrice : G.birth d C hn = a.p.top i := by
    have he := (G.clusterPrice_eq_birth hn h.1).symm.trans h.2
    exact_mod_cast he
  have hAt := (G.birth_mem hn).2
  rw [hPrice,threshold,a.upper_threshold ha i] at hAt
  have he := G.children_at_birth hn h.1
  rw [hPrice,a.upper_below ha i] at he
  exact ⟨hAt,he⟩

theorem heavy_upper_le_large (ha : a.valid) :
    G.heavyWeight (G.upper a.d a.p) largeL ≤ G.largeWeight a.d a.p := by
  let d := G.upper a.d a.p
  let B := G.clusters d
  let R := range a.p.count
  let f (C : Shore G) := if largeL < (G.children d C).card then
    G.clusterPrice d C * ((G.children d C).card - 1 : ℕ) else 0
  have hSub : R.biUnion a.firstAt ⊆ B := by
    intro C hC
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hC
    exact (mem_filter.mp hi).1
  have hOutside (C : Shore G) (hC : C ∈ B) (hNo : C ∉ R.biUnion a.firstAt) : f C = 0 := by
    by_cases hN : 1 < C.card
    · have hNon := G.birth_nonempty hC hN
      have he := G.clusterPrice_eq_birth hNon hN
      rcases a.upper_price_levels ha (G.birth_mem hNon).1 with hZ | ⟨i,hi,hPrice⟩
      · simp [f,he,hZ]
      · have hAt : C ∈ a.firstAt i := mem_filter.mpr ⟨hC,hN,he.trans (congrArg (fun q : ℚ => (q : ℝ)) hPrice.symm)⟩
        exact (hNo (mem_biUnion.mpr ⟨i,mem_range.mpr hi,hAt⟩)).elim
    · have he : G.clusterPrice d C = 0 := ite_eq_left (le_of_not_gt hN)
      simp [f,he]
  have hDis : (R : Set ℕ).PairwiseDisjoint a.firstAt := by
    intro i hi j hj hne
    apply disjoint_left.mpr
    intro C hC hC'
    have he := (mem_filter.mp hC).2.2.symm.trans (mem_filter.mp hC').2.2
    exact hne ((a.p.top_strictMono ha.2.2.1.1).injective (by exact_mod_cast he))
  change (∑ C ∈ B, f C) ≤ _
  rw [← sum_subset hSub hOutside,sum_biUnion hDis]
  unfold largeWeight
  apply sum_le_sum
  intro i _
  let g (C : Shore G) := if largeL < (a.kids i C).card then
    (a.p.top i : ℝ) * ((a.kids i C).card - 1 : ℕ) else 0
  have hF (C : Shore G) (hC : C ∈ a.firstAt i) : f C = g C := by
    obtain ⟨_,hKids⟩ := a.firstAt_parts ha hC
    dsimp only [f,g,d]
    rw [hKids,(mem_filter.mp hC).2.2]
  change _ ≤ ∑ C ∈ a.parts (i+1), g C
  rw [sum_congr rfl hF]
  apply sum_le_sum_of_subset_of_nonneg (fun C hC => (a.firstAt_parts ha hC).1)
  intro C _ _
  split
  · exact mul_nonneg (Rat.cast_nonneg.mpr (a.p.top_pos ha.2.2.1.1 i).le) (Nat.cast_nonneg _)
  · exact le_rfl

end WeightedECSS.Graph.Climb
