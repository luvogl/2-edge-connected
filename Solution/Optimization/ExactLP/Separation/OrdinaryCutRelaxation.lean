module

public import Solution.Optimization.ExactLP.Separation.PairCutOptimalThreshold
import all Solution.Optimization.ExactLP.Foundation
import all Solution.Optimization.ExactLP.Separation.CutThresholds
import all Solution.Optimization.ExactLP.Separation.GadgetCutRelaxation
import all Solution.Optimization.ExactLP.Separation.GreedyCutPotential
import all Solution.Optimization.ExactLP.Separation.OddCuts
import all Solution.Optimization.ExactLP.Separation.PairCutOptimalThreshold

/-! # Ordinary cuts and the bounded edge-gap linear program -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private noncomputable def ordinaryCutValue (G : Instance) (x : Point G) (U : Shore G) : ℚ :=
  (G.cutFree U).card + G.mass x (G.cutLinks U)

private def ordinaryCutWeight (G : Instance) (x : Point G) : Edge G → ℚ :=
  Sum.elim (fun _ => 1) x

private theorem ordinary_cut_value_as_sum (G : Instance) (x : Point G) (U : Shore G) :
    ordinaryCutValue G x U =
      ∑ e : Edge G, if ((G.ends e).1 ∈ U) ≠ ((G.ends e).2 ∈ U) then ordinaryCutWeight G x e else 0 := by
  classical
  have hCross (v w : Fin G.n) : ((v ∈ U) ≠ (w ∈ U)) ↔ G.crosses U (v, w) := by
    by_cases hv : v ∈ U <;> by_cases hw : w ∈ U <;> simp [Instance.crosses, crossesShore, hv, hw]
  rw [Fintype.sum_sum_type]
  simp only [ordinaryCutWeight, Instance.ends, Sum.elim_inl, Sum.elim_inr, hCross]
  rw [← sum_filter, ← sum_filter]
  simp [ordinaryCutValue, Instance.cutFree, Instance.cutLinks, Instance.mass]

private theorem ordinary_cut_row_holds (G : Instance) (x : Point G) (U : Shore G) :
    (G.baseRow (.cut U)).Holds x ↔ 2 ≤ ordinaryCutValue G x U := by
  classical
  simp only [Row.Holds, Instance.baseRow, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast, Int.cast_ite,
    Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  exact sub_le_iff_le_add'.trans (by rfl)

private theorem ordinary_cut_complement (G : Instance) (x : Point G) (U : Shore G) :
    ordinaryCutValue G x (univ \ U) = ordinaryCutValue G x U := by
  simp only [ordinaryCutValue, cutFree_compl, cutLinks_compl]

private theorem base_feasible_of_rooted_ordinary_cuts (G : Instance) (x : Point G)
    (hBox : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (root : Fin G.n)
    (hCuts : ∀ U : Shore G, G.Proper U → root ∈ U → 2 ≤ ordinaryCutValue G x U) :
    G.BaseFeasible x := by
  intro i hi
  cases i with
  | lower e => simpa [Row.Holds, Instance.baseRow] using (hBox e).1
  | upper e => simpa [Row.Holds, Instance.baseRow] using (hBox e).2
  | cut U =>
    apply (ordinary_cut_row_holds G x U).mpr
    by_cases h : root ∈ U
    · exact hCuts U hi h
    · have hComplement : G.Proper (univ \ U) := by
        obtain ⟨v, hv⟩ := hi.1
        exact ⟨⟨root, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩,
          fun hAll => (mem_sdiff.mp (hAll.symm ▸ mem_univ v)).2 hv⟩
      simpa only [ordinary_cut_complement] using hCuts (univ \ U) hComplement (mem_sdiff.mpr ⟨mem_univ _, h⟩)

private def ordinaryEdgeGap (G : Instance) (y : Fin G.n → ℚ) (e : Edge G) : ℚ :=
  y (G.ends e).1 - y (G.ends e).2

private def ordinaryFractionalCost (G : Instance) (x : Point G) (d : Edge G → ℚ) : ℚ :=
  ∑ e, ordinaryCutWeight G x e * d e

private structure OrdinaryCutCoordinates (G : Instance) (s t : Fin G.n)
    (y : Fin G.n → ℚ) (d : Edge G → ℚ) : Prop where
  vertex_box : ∀ v, 0 ≤ y v ∧ y v ≤ 1
  edge_box : ∀ e, 0 ≤ d e ∧ d e ≤ 1
  source : y s = 1
  sink : y t = 0
  gap : ∀ e, |ordinaryEdgeGap G y e| ≤ d e

private theorem ordinary_cut_indicator_coordinates (G : Instance) (x : Point G)
    {s t : Fin G.n} (U : Shore G) (hs : s ∈ U) (ht : t ∉ U) :
    let y := cutIndicator U
    let d := fun e => |ordinaryEdgeGap G y e|
    OrdinaryCutCoordinates G s t y d ∧ ordinaryFractionalCost G x d = ordinaryCutValue G x U := by
  let y := cutIndicator U
  let d := fun e => |ordinaryEdgeGap G y e|
  have hY (v : Fin G.n) : 0 ≤ y v ∧ y v ≤ 1 := by
    by_cases hv : v ∈ U <;> simp [y, cutIndicator, hv]
  have hBox (e : Edge G) : 0 ≤ d e ∧ d e ≤ 1 := by
    let a := (G.ends e).1
    let b := (G.ends e).2
    refine ⟨abs_nonneg _, abs_le.mpr ⟨?_, ?_⟩⟩
    · change -1 ≤ y a - y b
      linarith only [(hY a).1, (hY b).2]
    · change y a - y b ≤ 1
      linarith only [(hY a).2, (hY b).1]
  refine ⟨⟨hY, hBox, by simp [cutIndicator, hs], by simp [cutIndicator, ht], fun _ => le_rfl⟩, ?_⟩
  rw [ordinary_cut_value_as_sum]
  apply sum_congr rfl
  intro e _
  by_cases ha : (G.ends e).1 ∈ U <;> by_cases hb : (G.ends e).2 ∈ U <;>
    simp [ordinaryEdgeGap, cutIndicator, ha, hb]

private def ConstantOnCutBlocks (G : Instance) (blocks : List (Shore G)) (y : Fin G.n → ℚ) : Prop :=
  ∀ B ∈ blocks, ∀ u ∈ B, ∀ v ∈ B, y u = y v

private theorem cut_indicator_constant_on_blocks (G : Instance) (blocks : List (Shore G))
    (U : Shore G) (hU : respectsContractions blocks U) :
    ConstantOnCutBlocks G blocks (cutIndicator U) := by
  intro B hB u hu v hv
  rcases hU B hB with h | h
  · simp [cutIndicator, h hu, h hv]
  · simp [cutIndicator, mem_cutComplement.mp (h hu), mem_cutComplement.mp (h hv)]

private theorem cut_level_respects_blocks (G : Instance) (blocks : List (Shore G)) (y : Fin G.n → ℚ)
    (h : ConstantOnCutBlocks G blocks y) (threshold : ℚ) :
    respectsContractions blocks (cutLevel y univ threshold) := by
  classical
  let U := cutLevel y univ threshold
  intro B hB
  by_cases hi : ∃ v ∈ B, v ∈ U
  · obtain ⟨v, hv, hi⟩ := hi
    left
    intro u hu
    have ht : threshold ≤ y v := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, (h B hB u hu v hv).symm ▸ ht⟩
  · exact Or.inr (fun v hv => mem_cutComplement.mpr (fun hV => hi ⟨v, hv, hV⟩))

private theorem ordinary_optimal_top_cut_with_blocks (G : Instance) (x : Point G)
    (blocks : List (Shore G))
    (hBox : ∀ e, 0 ≤ x e) {s t : Fin G.n} {y : Fin G.n → ℚ} {d : Edge G → ℚ}
    (hCoords : OrdinaryCutCoordinates G s t y d) (hBlocks : ConstantOnCutBlocks G blocks y)
    (hMin : ∀ z f, OrdinaryCutCoordinates G s t z f → ConstantOnCutBlocks G blocks z →
      ordinaryFractionalCost G x d ≤ ordinaryFractionalCost G x f) :
    let U := cutLevel y univ 1
    MinimumPairCut blocks (ordinaryCutValue G x) s t U ∧ ordinaryCutValue G x U = ordinaryFractionalCost G x d := by
  classical
  let opt := ordinaryFractionalCost G x d
  have hLower (W : Shore G) (hW : respectsContractions blocks W) (hs : s ∈ W) (ht : t ∉ W) :
      opt ≤ ordinaryCutValue G x W := by
    obtain ⟨hCoordinates, hCost⟩ := ordinary_cut_indicator_coordinates G x W hs ht
    exact (hMin _ _ hCoordinates (cut_indicator_constant_on_blocks G blocks W hW)).trans_eq hCost
  obtain ⟨layers, hLayers, hSum⟩ := finite_cut_thresholds y (fun v => (hCoords.vertex_box v).1)
  have hAtMost (l : CutLayer) (hl : l ∈ layers) : l.2 ≤ 1 := by
    obtain ⟨v, hv⟩ := (hLayers l hl).2.2
    exact hv.trans_le (hCoords.vertex_box v).2
  have hWeight : (layers.map Prod.fst).sum = 1 := by
    have hMap : layers.map (fun l => cutLayerValue y l s) = layers.map Prod.fst := by
      apply List.map_congr_left
      intro l hl
      simp [cutLayerValue, hCoords.source, hAtMost l hl]
    exact hMap ▸ (hSum s).trans hCoords.source
  let layerCost := fun l : CutLayer => ordinaryCutValue G x (cutLevel y univ l.2)
  have hLayerLower (l : CutLayer) (hl : l ∈ layers) : 0 < l.1 ∧ opt ≤ layerCost l := by
    refine ⟨(hLayers l hl).1, hLower _ (cut_level_respects_blocks G blocks y hBlocks l.2) ?_ ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, hCoords.source ▸ hAtMost l hl⟩
    · simpa [cutLevel, hCoords.sink] using (not_le_of_gt (hLayers l hl).2.1)
  have hAvg : (layers.map fun l => l.1 * layerCost l).sum ≤ opt * (layers.map Prod.fst).sum := by
    simp only [layerCost, ordinary_cut_value_as_sum]
    rw [hWeight, mul_one, weighted_level_edge_cost y layers (fun e : Edge G => (G.ends e).1)
      (fun e => (G.ends e).2) (ordinaryCutWeight G x) hSum]
    apply sum_le_sum
    intro e _
    have hNonneg : 0 ≤ ordinaryCutWeight G x e := by
      cases e with
      | inl _ => exact zero_le_one
      | inr e => exact hBox e
    exact mul_le_mul_of_nonneg_left (hCoords.gap e) hNonneg
  let lifted : G.GadgetVertex → ℚ := Sum.elim y (fun _ => y t)
  have hLift : GadgetCutCoordinates G [] (.inl s) (.inl t) lifted :=
    ⟨fun v => by cases v with
      | inl v => exact hCoords.vertex_box v
      | inr _ => exact hCoords.vertex_box t,
      hCoords.source, hCoords.sink, fun _ h => (List.not_mem_nil h).elim⟩
  have hLiftValues (l : CutLayer) (hl : l ∈ layers) : ∃ v : G.GadgetVertex, l.2 = lifted v := by
    obtain ⟨v, hv⟩ := (hLayers l hl).2.2
    exact ⟨.inl v, hv⟩
  have hLiftSum (v : G.GadgetVertex) : (layers.map fun l => cutLayerValue lifted l v).sum = lifted v := by
    cases v with
    | inl v => exact hSum v
    | inr _ => exact hSum t
  obtain ⟨l, hl, hlTop⟩ := gadget_top_layer_mem G hLift layers hLiftValues hLiftSum
  have hTop : ordinaryCutValue G x (cutLevel y univ 1) = opt := by
    simpa only [layerCost, hlTop] using cut_layer_cost_eq_of_average layers layerCost opt hLayerLower hAvg l hl
  exact ⟨⟨cut_level_respects_blocks G blocks y hBlocks 1, by simp [cutLevel, hCoords.source],
    by simp [cutLevel, hCoords.sink], fun W hW hs ht => hTop.le.trans (hLower W hW hs ht)⟩, hTop⟩

private theorem ordinary_optimal_top_cut (G : Instance) (x : Point G)
    (hBox : ∀ e, 0 ≤ x e) {s t : Fin G.n} {y : Fin G.n → ℚ} {d : Edge G → ℚ}
    (hCoords : OrdinaryCutCoordinates G s t y d)
    (hMin : ∀ z f, OrdinaryCutCoordinates G s t z f →
      ordinaryFractionalCost G x d ≤ ordinaryFractionalCost G x f) :
    let U := cutLevel y univ 1
    s ∈ U ∧ t ∉ U ∧ ordinaryCutValue G x U = ordinaryFractionalCost G x d ∧
      ∀ W : Shore G, s ∈ W → t ∉ W → ordinaryCutValue G x U ≤ ordinaryCutValue G x W := by
  obtain ⟨h, hValue⟩ := ordinary_optimal_top_cut_with_blocks G x [] hBox hCoords
    (fun _ h => (List.not_mem_nil h).elim) (fun z f hf _ => hMin z f hf)
  exact ⟨h.source_mem, h.sink_notMem, hValue, fun W hs ht => h.min_cost W
    (fun _ h => (List.not_mem_nil h).elim) hs ht⟩

end BoundedWeights.ExactLP
