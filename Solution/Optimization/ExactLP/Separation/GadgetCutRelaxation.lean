module

public import Solution.Optimization.ExactLP.Separation.CutThresholds
public import Solution.Optimization.ExactLP.Separation.OddCuts
public import Solution.Optimization.ExactLP.Slack.Duality
import all Solution.Optimization.ExactLP.Foundation
import all Solution.Optimization.ExactLP.Separation.CutThresholds
import all Solution.Optimization.ExactLP.Separation.GreedyCutPotential
import all Solution.Optimization.ExactLP.Separation.OddCuts
import all Solution.Optimization.ExactLP.Slack.Duality

/-! # Exact fractional relaxation for separating gadget terminals -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private def gadgetFractionalPathCost (G : Instance) (x : Point G) (y : G.GadgetVertex → ℚ) : ℚ :=
  (∑ e : Fin G.m, (1 - x e) * |y (.inl (G.link e).1) - y (.inr e)|) +
    ∑ e : Fin G.m, x e * |y (.inr e) - y (.inl (G.link e).2)|

private def gadgetFractionalCost (G : Instance) (x : Point G)
    (y : G.GadgetVertex → ℚ) (p : Fin G.n → ℚ) : ℚ :=
  (∑ v : Fin G.n, p v * y (.inl v)) + gadgetFractionalPathCost G x y

private structure GadgetCutCoordinates (G : Instance) (blocks : List (Finset G.GadgetVertex))
    (source sink : G.GadgetVertex) (y : G.GadgetVertex → ℚ) : Prop where
  box : ∀ v, 0 ≤ y v ∧ y v ≤ 1
  source_eq : y source = 1
  sink_eq : y sink = 0
  constant_on_block : ∀ B ∈ blocks, ∀ v ∈ B, ∀ w ∈ B, y v = y w

private def gadgetCutUpperBound (G : Instance) (x : Point G)
    (y : G.GadgetVertex → ℚ) (cost : ℚ) : Prop :=
  ∀ p, G.slackPotential x p → gadgetFractionalCost G x y p ≤ cost

private theorem original_shore_cut_level (G : Instance) (y : G.GadgetVertex → ℚ) (t : ℚ) :
    G.originalShore (cutLevel y univ t) = cutLevel (fun v => y (.inl v)) univ t := by
  ext v
  simp [cutLevel, Instance.originalShore]

private theorem gadget_tight_level_potential (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (y : G.GadgetVertex → ℚ) :
    ∃ p : Fin G.n → ℚ, G.slackPotential x p ∧
      ∀ t : ℚ, (∑ v ∈ G.originalShore (cutLevel y univ t), p v) =
        G.leastSlack x (G.originalShore (cutLevel y univ t)) := by
  have hzero : G.leastSlack x ∅ = 0 := by
    obtain ⟨p, _, hp⟩ := (leastSlack_min_max G x hx ∅).2.2.1
    simpa using hp.symm
  have hfull : G.leastSlack x univ = 0 := by
    obtain ⟨p, hp, he⟩ := (leastSlack_min_max G x hx univ).2.2.1
    exact he.symm.trans hp.1
  obtain ⟨p, hLower, hTotal, hLevel⟩ := submodular_level_potential
    (G.leastSlack x) (leastSlack_symmetric_submodular G x hx).2
    (fun v => y (.inl v)) univ
  simp only [hzero, sub_zero] at hLower hTotal hLevel
  refine ⟨p, ⟨hTotal.trans hfull, ?_⟩, ?_⟩
  · intro U
    obtain ⟨q, hq, he⟩ := (leastSlack_min_max G x hx U).2.2.1
    exact (hLower U (subset_univ U)).trans (he ▸ hq.2 U)
  · intro t
    simpa only [original_shore_cut_level] using hLevel t

private theorem weighted_level_edge_cost {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (y : V → ℚ) (layers : List CutLayer) (a b : E → V) (w : E → ℚ)
    (hSum : ∀ v, (layers.map fun l => cutLayerValue y l v).sum = y v) :
    (layers.map fun l => l.1 * ∑ e,
      if (a e ∈ cutLevel y univ l.2) ≠ (b e ∈ cutLevel y univ l.2) then w e else 0).sum =
      ∑ e, w e * |y (a e) - y (b e)| := by
  have hLayer (l : CutLayer) :
      (l.1 * ∑ e,
        if (a e ∈ cutLevel y univ l.2) ≠ (b e ∈ cutLevel y univ l.2) then w e else 0) =
        ∑ e, w e * cutLayerCrossing y l (a e) (b e) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro e _
    simp only [cutLevel, mem_filter, mem_univ, true_and, cutLayerCrossing]
    by_cases h : (l.2 ≤ y (a e)) ≠ (l.2 ≤ y (b e)) <;> simp [h, mul_comm]
  have hComm (ls : List CutLayer) :
      (ls.map fun l => ∑ e, w e * cutLayerCrossing y l (a e) (b e)).sum =
        ∑ e, w e * (ls.map fun l => cutLayerCrossing y l (a e) (b e)).sum := by
    induction ls with
    | nil => simp
    | cons l ls ih => simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib, ih]
  simp only [hLayer, hComm, weighted_level_crossings y layers hSum]

private theorem weighted_gadget_cut_cost (G : Instance) (x : Point G) (y : G.GadgetVertex → ℚ)
    (p : Fin G.n → ℚ) (layers : List CutLayer)
    (hSum : ∀ v, (layers.map fun l => cutLayerValue y l v).sum = y v)
    (hTight : ∀ t : ℚ, (∑ v ∈ G.originalShore (cutLevel y univ t), p v) =
      G.leastSlack x (G.originalShore (cutLevel y univ t))) :
    (layers.map fun l => l.1 * G.gadgetObjective x (cutLevel y univ l.2)).sum =
      gadgetFractionalCost G x y p := by
  have hp := weighted_level_prices p (fun v => y (.inl v)) layers (fun v => hSum (.inl v))
  have hFirst := weighted_level_edge_cost y layers (fun e : Fin G.m => Sum.inl (G.link e).1)
    (fun e => Sum.inr e) (fun e => 1 - x e) hSum
  have hSecond := weighted_level_edge_cost y layers (fun e : Fin G.m => Sum.inr e)
    (fun e => Sum.inl (G.link e).2) x hSum
  have hSlack (t : ℚ) :
      G.leastSlack x (cutLevel (fun v => y (.inl v)) univ t) =
        ∑ v ∈ cutLevel (fun v => y (.inl v)) univ t, p v := by
    simpa only [original_shore_cut_level] using (hTight t).symm
  simp only [gadgetFractionalCost, gadgetFractionalPathCost, Instance.gadgetObjective,
    gadget_pathCapacity_as_sums, original_shore_cut_level, hSlack, mul_add,
    List.sum_map_add, hp, hFirst, hSecond]

private theorem gadget_level_respects_contractions (G : Instance)
    {blocks : List (Finset G.GadgetVertex)} {source sink : G.GadgetVertex} {y : G.GadgetVertex → ℚ}
    (hy : GadgetCutCoordinates G blocks source sink y) (t : ℚ) :
    respectsContractions blocks (cutLevel y univ t) := by
  intro B hB
  by_cases h : ∃ v ∈ B, t ≤ y v
  · obtain ⟨v, hv, ht⟩ := h
    exact Or.inl fun w hw => mem_filter.mpr
      ⟨mem_univ _, ht.trans_eq (hy.constant_on_block B hB v hv w hw)⟩
  · exact Or.inr fun v hv => mem_cutComplement.mpr fun hm => h ⟨v, hv, (mem_filter.mp hm).2⟩

private theorem cut_layer_sum_lower_bound (layers : List CutLayer) (cost : CutLayer → ℚ) (z : ℚ)
    (h : ∀ l ∈ layers, 0 ≤ l.1 ∧ z ≤ cost l) :
    z * (layers.map Prod.fst).sum ≤ (layers.map fun l => l.1 * cost l).sum := by
  induction layers with
  | nil => simp
  | cons l ls ih =>
    obtain ⟨hw, hz⟩ := h l (by simp)
    have hTail := ih (fun l hl => h l (by simp [hl]))
    simpa only [List.map_cons, List.sum_cons, mul_add, mul_comm z l.1] using
      add_le_add (mul_le_mul_of_nonneg_left hz hw) hTail

/-- A feasible fractional upper bound yields a cut of at most that cost.
The cut uses one of the actual coordinate values as its threshold. -/
private theorem gadget_cut_from_fractional_upper_bound (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) {blocks : List (Finset G.GadgetVertex)} {source sink : G.GadgetVertex}
    {y : G.GadgetVertex → ℚ} {cost : ℚ}
    (hy : GadgetCutCoordinates G blocks source sink y) (hCost : gadgetCutUpperBound G x y cost) :
    ∃ v : G.GadgetVertex, let Y := cutLevel y univ (y v)
      respectsContractions blocks Y ∧ source ∈ Y ∧ sink ∉ Y ∧ G.gadgetObjective x Y ≤ cost := by
  classical
  obtain ⟨layers, hLayers, hSum⟩ := finite_cut_thresholds y (fun v => (hy.box v).1)
  obtain ⟨p, hp, hTight⟩ := gadget_tight_level_potential G x hx y
  have ht (l : CutLayer) (hl : l ∈ layers) : l.2 ≤ 1 := by
    obtain ⟨v, he⟩ := (hLayers l hl).2.2
    exact he.trans_le (hy.box v).2
  have hWeight : (layers.map Prod.fst).sum = 1 := by
    have he : layers.map (fun l => cutLayerValue y l source) = layers.map Prod.fst := by
      apply List.map_congr_left
      intro l hl
      simp [cutLayerValue, hy.source_eq, ht l hl]
    exact he ▸ (hSum source).trans hy.source_eq
  have hNonempty : layers.toFinset.Nonempty := by
    cases layers with
    | nil => simp at hWeight
    | cons l ls => exact ⟨l, by simp⟩
  let cutCost (l : CutLayer) := G.gadgetObjective x (cutLevel y univ l.2)
  obtain ⟨l, hl, hMin⟩ := exists_min_image layers.toFinset cutCost hNonempty
  have hlMem := List.mem_toFinset.mp hl
  obtain ⟨_, hPos, v, hv⟩ := hLayers l hlMem
  have hLower := cut_layer_sum_lower_bound layers cutCost (cutCost l) fun k hk =>
    ⟨(hLayers k hk).1.le, hMin k (List.mem_toFinset.mpr hk)⟩
  rw [hWeight, mul_one] at hLower
  change cutCost l ≤ (layers.map fun k => k.1 * G.gadgetObjective x (cutLevel y univ k.2)).sum at hLower
  rw [weighted_gadget_cut_cost G x y p layers hSum hTight] at hLower
  refine ⟨v, gadget_level_respects_contractions G hy _, ?_, ?_, ?_⟩
  · exact mem_filter.mpr ⟨mem_univ _, hy.source_eq ▸ (hy.box v).2⟩
  · intro hs
    have hZero : y v ≤ 0 := (mem_filter.mp hs).2.trans_eq hy.sink_eq
    exact (not_le_of_gt (hv ▸ hPos)) hZero
  · simpa only [cutCost, hv] using hLower.trans (hCost p hp)

private def cutIndicator {V : Type*} [DecidableEq V] (Y : Finset V) (v : V) : ℚ :=
  if v ∈ Y then 1 else 0

private theorem sum_original_cut_indicator (G : Instance) (p : Fin G.n → ℚ) (Y : Finset G.GadgetVertex) :
    (∑ v : Fin G.n, p v * cutIndicator Y (.inl v)) = ∑ v ∈ G.originalShore Y, p v := by
  rw [Instance.originalShore, sum_filter]
  apply sum_congr rfl
  intro v _
  by_cases hv : Sum.inl v ∈ Y <;> simp [cutIndicator, hv]

private theorem gadget_indicator_path_cost (G : Instance) (x : Point G) (Y : Finset G.GadgetVertex) :
    gadgetFractionalPathCost G x (cutIndicator Y) = G.pathCutCapacity x Y := by
  have hPath (a b : G.GadgetVertex) (w : ℚ) :
      w * |cutIndicator Y a - cutIndicator Y b| = if (a ∈ Y) ≠ (b ∈ Y) then w else 0 := by
    by_cases ha : a ∈ Y <;> by_cases hb : b ∈ Y <;> simp [cutIndicator, ha, hb]
  simp only [gadgetFractionalPathCost, hPath, gadget_pathCapacity_as_sums]

private theorem gadget_cut_indicator_lift (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    {blocks : List (Finset G.GadgetVertex)} {source sink : G.GadgetVertex} {Y : Finset G.GadgetVertex}
    (hY : respectsContractions blocks Y) (hSource : source ∈ Y) (hSink : sink ∉ Y) :
    GadgetCutCoordinates G blocks source sink (cutIndicator Y) ∧
      gadgetCutUpperBound G x (cutIndicator Y) (G.gadgetObjective x Y) := by
  constructor
  · refine ⟨?_, by simp [cutIndicator, hSource], by simp [cutIndicator, hSink], ?_⟩
    · intro v
      by_cases hv : v ∈ Y <;> simp [cutIndicator, hv]
    · intro B hB v hv w hw
      rcases hY B hB with h | h
      · simp [cutIndicator, h hv, h hw]
      · simp [cutIndicator, mem_cutComplement.mp (h hv), mem_cutComplement.mp (h hw)]
  · intro p hp
    have hSlack : (∑ v ∈ G.originalShore Y, p v) ≤ G.leastSlack x (G.originalShore Y) :=
      (leastSlack_min_max G x hx (G.originalShore Y)).2.2.2 p hp
    unfold gadgetFractionalCost Instance.gadgetObjective
    rw [sum_original_cut_indicator, gadget_indicator_path_cost]
    gcongr

/-- An optimum of the fractional relaxation supplies a minimum
separating cut from among the coordinate thresholds. -/
private theorem minimum_pair_cut_from_fractional_optimum (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) {blocks : List (Finset G.GadgetVertex)} {source sink : G.GadgetVertex}
    {y : G.GadgetVertex → ℚ} {cost : ℚ}
    (hy : GadgetCutCoordinates G blocks source sink y) (hCost : gadgetCutUpperBound G x y cost)
    (hOpt : ∀ z c, GadgetCutCoordinates G blocks source sink z →
      gadgetCutUpperBound G x z c → cost ≤ c) :
    ∃ v, MinimumPairCut blocks (G.gadgetObjective x) source sink (cutLevel y univ (y v)) := by
  obtain ⟨v, hY, hs, ht, hle⟩ := gadget_cut_from_fractional_upper_bound G x hx hy hCost
  refine ⟨v, hY, hs, ht, fun Z hZ hsZ htZ => ?_⟩
  obtain ⟨hCoord, hBound⟩ := gadget_cut_indicator_lift G x hx hZ hsZ htZ
  exact hle.trans (hOpt _ _ hCoord hBound)

end BoundedWeights.ExactLP
