module

public import Solution.Optimization.ExactLP.Separation.PairCutLPSolver
import all Solution.Optimization.ExactLP.Separation.CutThresholds
import all Solution.Optimization.ExactLP.Separation.GadgetCutDual
import all Solution.Optimization.ExactLP.Separation.GadgetCutRelaxation
import all Solution.Optimization.ExactLP.Separation.GreedyCutPotential
import all Solution.Optimization.ExactLP.Separation.OddCuts
import all Solution.Optimization.ExactLP.Separation.PairCutLPMatrix
import all Solution.Optimization.ExactLP.Separation.PairCutLPOrder
import all Solution.Optimization.ExactLP.Separation.PairCutLPSolver
import all Solution.Optimization.ExactLP.Slack.LPCertificate
import all Solution.Optimization.ExactLP.Slack.OptimizationReduction

/-! # A fixed superlevel cut of an optimal pair-cut assignment -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private theorem cut_layer_cost_eq_of_average (layers : List CutLayer) (cost : CutLayer → ℚ)
    (z : ℚ) (hCost : ∀ l ∈ layers, 0 < l.1 ∧ z ≤ cost l)
    (hSum : (layers.map fun l => l.1 * cost l).sum ≤ z * (layers.map Prod.fst).sum)
    (l : CutLayer) (hl : l ∈ layers) : cost l = z := by
  induction layers with
  | nil => simp at hl
  | cons head tail ih =>
    have hHead := hCost head List.mem_cons_self
    have hTail : ∀ a ∈ tail, 0 < a.1 ∧ z ≤ cost a :=
      fun a ha => hCost a (List.mem_cons_of_mem head ha)
    have hTailLower := cut_layer_sum_lower_bound tail cost z fun a ha =>
      ⟨(hTail a ha).1.le, (hTail a ha).2⟩
    have hHeadLower := mul_le_mul_of_nonneg_left hHead.2 hHead.1.le
    simp only [List.map_cons, List.sum_cons, mul_add] at hSum
    rcases List.mem_cons.mp hl with rfl | hMem
    · have hProduct : l.1 * cost l ≤ l.1 * z := by
        rw [mul_comm l.1 z]
        linarith only [hSum, hTailLower]
      exact le_antisymm (le_of_mul_le_mul_left hProduct hHead.1) hHead.2
    · apply ih hTail _ hMem
      rw [mul_comm head.1 z] at hHeadLower
      linarith only [hSum, hHeadLower]

private theorem gadget_top_layer_mem (G : Instance) {blocks : List (Finset G.GadgetVertex)}
    {s t : G.GadgetVertex} {y : G.GadgetVertex → ℚ} (hy : GadgetCutCoordinates G blocks s t y)
    (layers : List CutLayer) (hValues : ∀ l ∈ layers, ∃ v, l.2 = y v)
    (hSum : ∀ v, (layers.map fun l => cutLayerValue y l v).sum = y v) :
    ∃ l ∈ layers, l.2 = 1 := by
  by_contra! h
  let below := (univ : Finset G.GadgetVertex).filter fun v => y v < 1
  have hNonempty : below.Nonempty := ⟨t, mem_filter.mpr ⟨mem_univ t, by simp [hy.sink_eq]⟩⟩
  obtain ⟨v, hv, hMax⟩ := exists_max_image below y hNonempty
  have hMap (w : G.GadgetVertex) (hw : ∀ l ∈ layers, l.2 ≤ y w) :
      (layers.map fun l => cutLayerValue y l w) = layers.map Prod.fst := by
    apply List.map_congr_left
    intro l hl
    simp [cutLayerValue, hw l hl]
  have hV := hMap v fun l hl => by
    obtain ⟨a, ha⟩ := hValues l hl
    rw [ha]
    have hNe : y a ≠ 1 := ha ▸ h l hl
    exact hMax a (mem_filter.mpr ⟨mem_univ a, lt_of_le_of_ne (hy.box a).2 hNe⟩)
  have hS := hMap s fun l hl => by
    obtain ⟨a, ha⟩ := hValues l hl
    rw [ha, hy.source_eq]
    exact (hy.box a).2
  have hEq : y v = y s := (hSum v).symm.trans ((congrArg List.sum (hV.trans hS.symm)).trans (hSum s))
  exact (ne_of_lt (mem_filter.mp hv).2) (hEq.trans hy.source_eq)

/-- The level at one of an optimal fractional solution is a minimum cut.
The weighted average realizes the optimum, so every layer attains it. -/
private theorem gadget_top_level_minimum (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    {blocks : List (Finset G.GadgetVertex)} {s t : G.GadgetVertex} {y : G.GadgetVertex → ℚ}
    {cost : ℚ} (hy : GadgetCutCoordinates G blocks s t y) (hUpper : gadgetCutUpperBound G x y cost)
    (hLower : ∀ Y, respectsContractions blocks Y → s ∈ Y → t ∉ Y → cost ≤ G.gadgetObjective x Y) :
    MinimumPairCut blocks (G.gadgetObjective x) s t (cutLevel y univ 1) ∧
      G.gadgetObjective x (cutLevel y univ 1) = cost := by
  obtain ⟨layers, hLayers, hSum⟩ := finite_cut_thresholds y (fun v => (hy.box v).1)
  obtain ⟨p, hp, hTight⟩ := gadget_tight_level_potential G x hx y
  have hAtMostOne (l : CutLayer) (hl : l ∈ layers) : l.2 ≤ 1 := by
    obtain ⟨v, hv⟩ := (hLayers l hl).2.2
    exact hv.trans_le (hy.box v).2
  have hWeight : (layers.map Prod.fst).sum = 1 := by
    have hMap : layers.map (fun l => cutLayerValue y l s) = layers.map Prod.fst := by
      apply List.map_congr_left
      intro l hl
      simp [cutLayerValue, hy.source_eq, hAtMostOne l hl]
    exact hMap ▸ (hSum s).trans hy.source_eq
  let layerCost (l : CutLayer) := G.gadgetObjective x (cutLevel y univ l.2)
  have hLayerLower (l : CutLayer) (hl : l ∈ layers) : 0 < l.1 ∧ cost ≤ layerCost l := by
    refine ⟨(hLayers l hl).1, hLower _ (gadget_level_respects_contractions G hy _) ?_ ?_⟩
    · exact mem_filter.mpr ⟨mem_univ s, hy.source_eq ▸ hAtMostOne l hl⟩
    · simpa [cutLevel, hy.sink_eq] using (not_le_of_gt (hLayers l hl).2.1)
  have hAverage : (layers.map fun l => l.1 * layerCost l).sum ≤ cost * (layers.map Prod.fst).sum := by
    rw [hWeight, mul_one]
    exact (weighted_gadget_cut_cost G x y p layers hSum hTight).le.trans (hUpper p hp)
  obtain ⟨l, hl, hTop⟩ := gadget_top_layer_mem G hy layers (fun l hl => (hLayers l hl).2.2) hSum
  have hEq : G.gadgetObjective x (cutLevel y univ 1) = cost := by
    simpa only [layerCost, hTop] using cut_layer_cost_eq_of_average layers layerCost cost hLayerLower hAverage l hl
  refine ⟨⟨gadget_level_respects_contractions G hy 1, ?_, ?_, fun Z hZ hs ht => ?_⟩, hEq⟩
  · simp [cutLevel, hy.source_eq]
  · simp [cutLevel, hy.sink_eq]
  · rw [hEq]
    exact hLower Z hZ hs ht

private theorem listed_pair_cut_lp_top_level (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (blocks : List (Finset G.GadgetVertex)) (s t : G.GadgetVertex) (values : List ℚ)
    (hOpt : ListedLPOptimal (listedPairCutLP G x blocks s t) values) :
    let y := fun v => pairCutAssignment G values (.inl v)
    let Y := cutLevel y univ 1
    MinimumPairCut blocks (G.gadgetObjective x) s t Y ∧
      G.gadgetObjective x Y = -listedDot (listedPairCutLP G x blocks s t).1 values := by
  let X := pairCutAssignment G values
  let y := fun v => X (.inl v)
  let d := fun e => X (.inr (.inl e))
  let μ := fun r => X (.inr (.inr r))
  have hWidth : values.length = (pairCutColumnOrder G).length := hOpt.1.1.trans (List.length_map _)
  have hMap : (pairCutColumnOrder G).map (pairCutPack G y d μ) = values :=
    (congrArg ((pairCutColumnOrder G).map) (pair_cut_unpack G X).symm).trans
      (pair_cut_assignment_ordered G values hWidth)
  have hFeas : ListedLPFeasible (listedPairCutLP G x blocks s t)
      ((pairCutColumnOrder G).map (pairCutPack G y d μ)) := hMap.symm ▸ hOpt.1
  obtain ⟨hPoint, _⟩ := (pair_cut_rows_iff_dual_point G x blocks s t y d μ).mp
    ((listed_pair_cut_lp_feasible_iff G x blocks s t _).mp hFeas)
  have hValue : -listedDot (listedPairCutLP G x blocks s t).1 values = gadgetCutDualCost G x d μ := by
    rw [← hMap, listedPairCutLP, pair_cut_listed_dot, pair_cut_objective_eval, neg_neg]
  obtain ⟨v, hMin, hMinValue⟩ := listed_pair_cut_lp_optimum_cut G x hx blocks s t values hOpt
  have hLower (Z : Finset G.GadgetVertex) (hZ : respectsContractions blocks Z)
      (hs : s ∈ Z) (ht : t ∉ Z) : gadgetCutDualCost G x d μ ≤ G.gadgetObjective x Z :=
    hValue.symm.le.trans (hMinValue.ge.trans (hMin.min_cost Z hZ hs ht))
  have hTop := gadget_top_level_minimum G x hx hPoint.coordinates
    (gadget_cut_dual_point_upper_bound G x hx hPoint) hLower
  exact ⟨hTop.1, hTop.2.trans hValue.symm⟩

end BoundedWeights.ExactLP
