module

public import Solution.Optimization.ExactLP.Separation.GreedyCutPotential
import all Solution.Optimization.ExactLP.Separation.GreedyCutPotential

/-! # Finite superlevel decomposition of nonnegative rational vectors -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

section

variable {V : Type*} [Fintype V] [DecidableEq V]

private abbrev CutLayer := ℚ × ℚ

private def cutLayerValue (y : V → ℚ) (layer : CutLayer) (v : V) : ℚ :=
  if layer.2 ≤ y v then layer.1 else 0

private def positiveSupport (y : V → ℚ) : Finset V :=
  univ.filter fun v => 0 < y v

omit [DecidableEq V] in
/-- Each term is a positive weight and a positive coordinate value.
The weighted level indicators reconstruct the vector. -/
private theorem finite_cut_thresholds (y : V → ℚ) (hy : ∀ v, 0 ≤ y v) :
    ∃ layers : List CutLayer,
      (∀ l ∈ layers, 0 < l.1 ∧ 0 < l.2 ∧ ∃ v, l.2 = y v) ∧
      ∀ v, (layers.map fun l => cutLayerValue y l v).sum = y v := by
  suffices ∀ n (z : V → ℚ), (∀ v, 0 ≤ z v) → (positiveSupport z).card ≤ n →
      ∃ layers : List CutLayer,
        (∀ l ∈ layers, 0 < l.1 ∧ 0 < l.2 ∧ ∃ v, l.2 = z v) ∧
        ∀ v, (layers.map fun l => cutLayerValue z l v).sum = z v from
    this _ y hy le_rfl
  intro n
  induction n with
  | zero =>
    intro z hz hcard
    have h : positiveSupport z = ∅ := card_eq_zero.mp (Nat.le_zero.mp hcard)
    refine ⟨[], by simp, fun v => ?_⟩
    have hv : ¬ 0 < z v := fun hv => by
      have hm : v ∈ positiveSupport z := mem_filter.mpr ⟨mem_univ _, hv⟩
      simp [h] at hm
    simpa using le_antisymm (hz v) (le_of_not_gt hv)
  | succ n ih =>
    intro z hz hcard
    by_cases hs : (positiveSupport z).Nonempty
    · obtain ⟨a, ha, hmin⟩ := exists_min_image (positiveSupport z) z hs
      let δ := z a
      have hδ : 0 < δ := (mem_filter.mp ha).2
      let r (v : V) := max 0 (z v - δ)
      have hr (v : V) : 0 ≤ r v := le_max_left _ _
      have hsubset : positiveSupport r ⊆ positiveSupport z := by
        intro v hv
        have hv' : 0 < r v := (mem_filter.mp hv).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        by_contra! h
        have : r v = 0 := max_eq_left (by dsimp [δ]; linarith only [h, hδ])
        linarith only [hv', this]
      have hnot : a ∉ positiveSupport r := by simp [positiveSupport, r, δ]
      have hstrict : positiveSupport r ⊂ positiveSupport z :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, fun he => hnot (he.symm ▸ ha)⟩
      have hc := card_lt_card hstrict
      obtain ⟨ls, hls, hsum⟩ := ih r hr (by omega)
      let shift (l : CutLayer) : CutLayer := (l.1, δ + l.2)
      have hshift (t : ℚ) (ht : 0 < t) (v : V) : t ≤ r v ↔ δ + t ≤ z v := by
        dsimp [r]
        rw [le_max_iff]
        constructor
        · rintro (h | h)
          · exact (not_le_of_gt ht h).elim
          · linarith only [h]
        · intro h
          exact Or.inr (by linarith only [h])
      refine ⟨(δ, δ) :: ls.map shift, ?_, ?_⟩
      · intro l hl
        rcases List.mem_cons.mp hl with he | hl
        · subst l
          exact ⟨hδ, hδ, a, rfl⟩
        · obtain ⟨layer, hLayer, heq⟩ := List.mem_map.mp hl
          obtain ⟨hw, ht, v, hv⟩ := hls layer hLayer
          have hle := (hshift layer.2 ht v).mp hv.le
          have hrV : r v = z v - δ := max_eq_right (by linarith only [hle, ht])
          rw [← heq]
          exact ⟨hw, add_pos hδ ht, v, by
            change δ + layer.2 = z v
            linarith only [hv, hrV]⟩
      · intro v
        have hshiftSum : (ls.map fun l => cutLayerValue z (shift l) v).sum = r v := by
          rw [← hsum v]
          congr 1
          apply List.map_congr_left
          intro l hl
          dsimp [cutLayerValue, shift]
          simp only [← hshift l.2 (hls l hl).2.1 v]
        simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, hshiftSum]
        by_cases hv : 0 < z v
        · have hle : δ ≤ z v := hmin v (mem_filter.mpr ⟨mem_univ _, hv⟩)
          simp only [cutLayerValue, hle, ite_true, r, max_eq_right (sub_nonneg.mpr hle)]
          ring
        · have hzero : z v = 0 := le_antisymm (le_of_not_gt hv) (hz v)
          simp [cutLayerValue, r, hzero, not_le_of_gt hδ, le_of_lt hδ]
    · refine ⟨[], by simp, fun v => ?_⟩
      have hv : ¬ 0 < z v := fun hv =>
        hs ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
      simpa using le_antisymm (hz v) (le_of_not_gt hv)

omit [DecidableEq V] in
/-- Summing a modular price over the levels is the rational dot product. -/
private theorem weighted_level_prices (p y : V → ℚ) (layers : List CutLayer)
    (hSum : ∀ v, (layers.map fun l => cutLayerValue y l v).sum = y v) :
    (layers.map fun l => l.1 * ∑ v ∈ cutLevel y univ l.2, p v).sum = ∑ v, p v * y v := by
  have hComm (ls : List CutLayer) :
      (ls.map fun l => l.1 * ∑ v ∈ cutLevel y univ l.2, p v).sum =
        ∑ v, p v * (ls.map fun l => cutLayerValue y l v).sum := by
    induction ls with
    | nil => simp
    | cons l ls ih =>
      simp only [List.map_cons, List.sum_cons, ih, mul_add, sum_add_distrib]
      congr 1
      rw [cutLevel, sum_filter, mul_sum]
      apply sum_congr rfl
      intro v _
      by_cases hv : l.2 ≤ y v <;> simp [cutLayerValue, hv, mul_comm]
  simpa only [hSum] using hComm layers

private def cutLayerCrossing (y : V → ℚ) (layer : CutLayer) (a b : V) : ℚ :=
  if (layer.2 ≤ y a) ≠ (layer.2 ≤ y b) then layer.1 else 0

omit [Fintype V] [DecidableEq V] in
/-- The weighted time for which the endpoints lie on opposite sides
equals the absolute difference of their coordinates. -/
private theorem weighted_level_crossings (y : V → ℚ) (layers : List CutLayer)
    (hSum : ∀ v, (layers.map fun l => cutLayerValue y l v).sum = y v) (a b : V) :
    (layers.map fun l => cutLayerCrossing y l a b).sum = |y a - y b| := by
  have ordered (u v : V) (h : y v ≤ y u) :
      (layers.map fun l => cutLayerCrossing y l u v).sum = y u - y v := by
    have hLayer (l : CutLayer) :
        cutLayerCrossing y l u v = cutLayerValue y l u - cutLayerValue y l v := by
      by_cases hv : l.2 ≤ y v
      · simp [cutLayerCrossing, cutLayerValue, hv, hv.trans h]
      · by_cases hu : l.2 ≤ y u <;> simp [cutLayerCrossing, cutLayerValue, hu, hv]
    have hSub (ls : List CutLayer) :
        (ls.map fun l => cutLayerCrossing y l u v).sum =
          (ls.map fun l => cutLayerValue y l u).sum -
            (ls.map fun l => cutLayerValue y l v).sum := by
      induction ls with
      | nil => simp
      | cons l ls ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih, hLayer]
        ring
    rw [hSub, hSum, hSum]
  rcases le_total (y b) (y a) with h | h
  · rw [ordered a b h, abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), ← ordered b a h]
    congr 1
    apply List.map_congr_left
    intro l _
    simp only [cutLayerCrossing, ne_comm]

end

end BoundedWeights.ExactLP
