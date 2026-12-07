module

public import Solution.Optimization.ExactLP.Separation.PairCutLPOrder
import all Solution.Optimization.ExactLP.Separation.GadgetCutDual
import all Solution.Optimization.ExactLP.Separation.GadgetCutRelaxation
import all Solution.Optimization.ExactLP.Separation.PairCutLPOrder
import all Solution.Optimization.ExactLP.Separation.SlackDualMultipliers
import all Solution.Optimization.ExactLP.Slack.FlowLP
import all Solution.Optimization.ExactLP.Slack.LPCertificate

/-! # The matrix of the bounded pair-cut linear program -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private inductive PairCutRow (G : Instance) where
  | box (a : PairCutVariable G) (upper : Bool)
  | source
  | sink
  | contraction (block : Finset G.GadgetVertex) (u v : G.GadgetVertex)
  | pathGap (e : GadgetPathEdge G) (negative : Bool)
  | balance (a : SlackFlowColumn G) (negative : Bool)

private def pairCutRowOrder (G : Instance) (blocks : List (Finset G.GadgetVertex)) : List (PairCutRow G) :=
  let pairs := listCartesian (pairCutVertices G) (pairCutVertices G)
  (listBothOrientations (pairCutColumnOrder G)).map (fun (a, b) => .box a b) ++
    ([.source, .sink] ++
      (blocks.flatMap (fun B => pairs.map (fun (u, v) => .contraction B u v)) ++
        ((listBothOrientations (pairCutPaths G)).map (fun (e, b) => .pathGap e b) ++
          (listBothOrientations (slackLPColumnOrder G)).map (fun (a, b) => .balance a b))))

private def validPairCutRow {G : Instance} (blocks : List (Finset G.GadgetVertex)) : PairCutRow G → Prop
  | .contraction B _ _ => B ∈ blocks
  | _ => True

private theorem mem_pair_cut_row_order (G : Instance) (blocks : List (Finset G.GadgetVertex))
    (r : PairCutRow G) : r ∈ pairCutRowOrder G blocks ↔ validPairCutRow blocks r := by
  constructor
  · intro h
    rcases r with _ | _ | _ | ⟨B, u, v⟩ | _ | _ <;> try trivial
    rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨a, b⟩, _, he⟩ := List.mem_map.mp h
      cases he
    rcases List.mem_append.mp h with h | h
    · simp at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨C, hC, h⟩ := List.mem_flatMap.mp h
      obtain ⟨⟨a, b⟩, _, he⟩ := List.mem_map.mp h
      cases he
      exact hC
    rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨a, b⟩, _, he⟩ := List.mem_map.mp h
      cases he
    · obtain ⟨⟨a, b⟩, _, he⟩ := List.mem_map.mp h
      cases he
  · intro h
    cases r with
    | box a b =>
      exact List.mem_append_left _ (List.mem_map_of_mem
        (mem_list_both_orientations _ a b (pair_cut_column_order_complete G a)))
    | source => exact List.mem_append_right _ (List.mem_append_left _ (by simp))
    | sink => exact List.mem_append_right _ (List.mem_append_left _ (by simp))
    | contraction B u v =>
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨B, h, List.mem_map_of_mem (mem_list_cartesian _ _ u v
          (pair_cut_vertices_complete G u) (pair_cut_vertices_complete G v))⟩)))
    | pathGap e b =>
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ (List.mem_map_of_mem (mem_list_both_orientations _ e b
          (pair_cut_paths_complete G e))))))
    | balance a b =>
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_map_of_mem (mem_list_both_orientations _ a b
          (slack_lp_column_order_complete G a))))))

private def pairCutVariableCap (G : Instance) : PairCutVariable G → ℚ
  | .inr (.inr _) => slackDualMultiplierBound G
  | _ => 1

private abbrev PairCutLinear (G : Instance) := (PairCutVariable G → ℚ) →ₗ[ℚ] ℚ

private def pairCutVertexLinear (G : Instance) (v : G.GadgetVertex) : PairCutLinear G :=
  LinearMap.proj (.inl v)

private def pairCutPathLinear (G : Instance) (e : GadgetPathEdge G) : PairCutLinear G :=
  LinearMap.proj (.inr (.inl e))

private def pairCutMultiplierLinear (G : Instance) (r : BoxedSlackRow G) : PairCutLinear G :=
  LinearMap.proj (.inr (.inr r))

private def pairCutGapLinear (G : Instance) (e : GadgetPathEdge G) : PairCutLinear G :=
  if e.2 then pairCutVertexLinear G (.inr e.1) - pairCutVertexLinear G (.inl (G.link e.1).2)
  else pairCutVertexLinear G (.inl (G.link e.1).1) - pairCutVertexLinear G (.inr e.1)

private def pairCutPriceLinear (G : Instance) : SlackFlowColumn G → PairCutLinear G
  | .inl (v, b) => if b then -pairCutVertexLinear G (.inl v) else pairCutVertexLinear G (.inl v)
  | .inr _ => 0

private def pairCutBalanceLinear (G : Instance) (x : Point G) (a : SlackFlowColumn G) :
    PairCutLinear G :=
  pairCutPriceLinear G a + ∑ r, boxedSlackLPMatrix G x r a • pairCutMultiplierLinear G r

private def pairCutSign (G : Instance) (negative : Bool) (L : PairCutLinear G) : PairCutLinear G :=
  if negative then -L else L

private def pairCutRowData (G : Instance) (x : Point G) (source sink : G.GadgetVertex) :
    PairCutRow G → ℚ × PairCutLinear G
  | .box a b => (if b then -pairCutVariableCap G a else 0, pairCutSign G b (LinearMap.proj a))
  | .source => (1, pairCutVertexLinear G source)
  | .sink => (0, -pairCutVertexLinear G sink)
  | .contraction B u v => (0, if u ∈ B ∧ v ∈ B then
      pairCutVertexLinear G u - pairCutVertexLinear G v else 0)
  | .pathGap e b => (0, pairCutPathLinear G e - pairCutSign G b (pairCutGapLinear G e))
  | .balance a b => (0, pairCutSign G b (pairCutBalanceLinear G x a))

private def pairCutObjective (G : Instance) (x : Point G) : PairCutVariable G → ℚ
  | .inl _ => 0
  | .inr (.inl e) => -gadgetPathWeight G x e
  | .inr (.inr r) => boxedSlackLPRhs G x r

private def pairCutPack (G : Instance) (y : G.GadgetVertex → ℚ)
    (d : GadgetPathEdge G → ℚ) (μ : BoxedSlackRow G → ℚ) : PairCutVariable G → ℚ :=
  Sum.elim y (Sum.elim d μ)

private theorem pair_cut_unpack (G : Instance) (X : PairCutVariable G → ℚ) :
    X = pairCutPack G (fun v => X (.inl v)) (fun e => X (.inr (.inl e)))
      (fun r => X (.inr (.inr r))) := by
  funext a
  rcases a with _ | _ | _ <;> rfl

private theorem pair_cut_gap_linear_eval (G : Instance)
    (e : GadgetPathEdge G) (y : G.GadgetVertex → ℚ) (d : GadgetPathEdge G → ℚ)
    (μ : BoxedSlackRow G → ℚ) :
    pairCutGapLinear G e (pairCutPack G y d μ) = gadgetPathGap G y e := by
  rcases e with ⟨e, b⟩
  cases b <;> simp [pairCutGapLinear, gadgetPathGap, LinearMap.sub_apply, pairCutPack, pairCutVertexLinear]

private theorem pair_cut_price_linear_eval (G : Instance)
    (a : SlackFlowColumn G) (y : G.GadgetVertex → ℚ) (d : GadgetPathEdge G → ℚ)
    (μ : BoxedSlackRow G → ℚ) :
    pairCutPriceLinear G a (pairCutPack G y d μ) = gadgetSlackLinearObjective G y a := by
  rcases a with ⟨v, b⟩ | a
  · cases b <;> simp [pairCutPriceLinear, gadgetSlackLinearObjective, pairCutVertexLinear, pairCutPack]
  · rfl

private theorem pair_cut_balance_linear_eval (G : Instance) (x : Point G)
    (a : SlackFlowColumn G) (y : G.GadgetVertex → ℚ) (d : GadgetPathEdge G → ℚ)
    (μ : BoxedSlackRow G → ℚ) :
    pairCutBalanceLinear G x a (pairCutPack G y d μ) =
      gadgetSlackLinearObjective G y a + ∑ r, μ r * boxedSlackLPMatrix G x r a := by
  rw [pairCutBalanceLinear, LinearMap.add_apply, pair_cut_price_linear_eval, LinearMap.sum_apply]
  congr 1
  apply sum_congr rfl
  intro r _
  exact mul_comm _ _

private theorem pair_cut_objective_eval (G : Instance) (x : Point G)
    (y : G.GadgetVertex → ℚ) (d : GadgetPathEdge G → ℚ) (μ : BoxedSlackRow G → ℚ) :
    (∑ a, pairCutObjective G x a * pairCutPack G y d μ a) = -gadgetCutDualCost G x d μ := by
  rw [Fintype.sum_sum_type]
  simp only [pairCutObjective, pairCutPack, Sum.elim_inl, Sum.elim_inr, zero_mul, sum_const_zero,
    zero_add]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, sum_neg_distrib, gadgetCutDualCost, neg_sub]
  have hRhs : (∑ r, boxedSlackLPRhs G x r * μ r) = ∑ r, μ r * boxedSlackLPRhs G x r :=
    sum_congr rfl fun r _ => mul_comm _ _
  rw [hRhs]
  ring

private def PairCutRowsHold (G : Instance) (x : Point G) (blocks : List (Finset G.GadgetVertex))
    (source sink : G.GadgetVertex) (X : PairCutVariable G → ℚ) : Prop :=
  ∀ r, validPairCutRow blocks r →
    (pairCutRowData G x source sink r).1 ≤ (pairCutRowData G x source sink r).2 X

private theorem pair_cut_bounds_of_rows (G : Instance) (x : Point G)
    (blocks : List (Finset G.GadgetVertex)) (source sink : G.GadgetVertex)
    (X : PairCutVariable G → ℚ) (h : PairCutRowsHold G x blocks source sink X) :
    ∀ a, 0 ≤ X a ∧ X a ≤ pairCutVariableCap G a := by
  intro a
  refine ⟨h (.box a false) trivial, ?_⟩
  exact neg_le_neg_iff.mp (h (.box a true) trivial)

private theorem pair_cut_rows_iff_dual_point (G : Instance) (x : Point G)
    (blocks : List (Finset G.GadgetVertex)) (source sink : G.GadgetVertex)
    (y : G.GadgetVertex → ℚ) (d : GadgetPathEdge G → ℚ) (μ : BoxedSlackRow G → ℚ) :
    PairCutRowsHold G x blocks source sink (pairCutPack G y d μ) ↔
      GadgetCutDualPoint G x blocks source sink y d μ ∧ gadgetCutDualBox G d μ := by
  constructor
  · intro h
    have hBox := pair_cut_bounds_of_rows G x blocks source sink (pairCutPack G y d μ) h
    refine ⟨⟨⟨fun v => hBox (.inl v), le_antisymm (hBox (.inl source)).2 (h .source trivial),
      le_antisymm (neg_nonneg.mp (h .sink trivial)) (hBox (.inl sink)).1, ?_⟩, ?_, ?_,
      fun r => (hBox (.inr (.inr r))).1, ?_⟩,
      ⟨fun e => hBox (.inr (.inl e)), fun r => (hBox (.inr (.inr r))).2⟩⟩
    · intro B hB u hu v hv
      have h₁ := h (.contraction B u v) hB
      have h₂ := h (.contraction B v u) hB
      simp [pairCutRowData, hu, hv, pairCutVertexLinear, pairCutPack, sub_nonneg] at h₁ h₂
      exact le_antisymm h₂ h₁
    · intro e
      have h₁ := h (.pathGap e false) trivial
      change 0 ≤ d e - pairCutGapLinear G e (pairCutPack G y d μ) at h₁
      rwa [pair_cut_gap_linear_eval, sub_nonneg] at h₁
    · intro e
      have h₁ := h (.pathGap e true) trivial
      change 0 ≤ d e - -pairCutGapLinear G e (pairCutPack G y d μ) at h₁
      rwa [pair_cut_gap_linear_eval, sub_nonneg] at h₁
    · intro a
      have h₁ := h (.balance a false) trivial
      have h₂ := h (.balance a true) trivial
      change 0 ≤ pairCutBalanceLinear G x a (pairCutPack G y d μ) at h₁
      change 0 ≤ -pairCutBalanceLinear G x a (pairCutPack G y d μ) at h₂
      rw [pair_cut_balance_linear_eval] at h₁ h₂
      exact le_antisymm (neg_nonneg.mp h₂) h₁
  · rintro ⟨h, hBox⟩ r hr
    have hBounds (a : PairCutVariable G) :
        0 ≤ pairCutPack G y d μ a ∧ pairCutPack G y d μ a ≤ pairCutVariableCap G a := by
      rcases a with v | e | r
      · exact h.coordinates.box v
      · exact hBox.1 e
      · exact ⟨h.multiplier_nonneg r, hBox.2 r⟩
    cases r with
    | box a b =>
      cases b
      · exact (hBounds a).1
      · exact neg_le_neg (hBounds a).2
    | source =>
      change 1 ≤ y source
      exact h.coordinates.source_eq.ge
    | sink =>
      change 0 ≤ -y sink
      simp [h.coordinates.sink_eq]
    | contraction B u v =>
      change B ∈ blocks at hr
      by_cases hUV : u ∈ B ∧ v ∈ B
      · simp [pairCutRowData, hUV, pairCutVertexLinear, pairCutPack,
          h.coordinates.constant_on_block B hr u hUV.1 v hUV.2]
      · simp [pairCutRowData, hUV]
    | pathGap e b =>
      cases b
      · change 0 ≤ d e - pairCutGapLinear G e (pairCutPack G y d μ)
        rw [pair_cut_gap_linear_eval, sub_nonneg]
        exact h.gap_le e
      · change 0 ≤ d e - -pairCutGapLinear G e (pairCutPack G y d μ)
        rw [pair_cut_gap_linear_eval, sub_nonneg]
        exact h.neg_gap_le e
    | balance a b =>
      cases b
      · change 0 ≤ pairCutBalanceLinear G x a (pairCutPack G y d μ)
        rw [pair_cut_balance_linear_eval, h.balance a]
      · change 0 ≤ -pairCutBalanceLinear G x a (pairCutPack G y d μ)
        rw [pair_cut_balance_linear_eval, h.balance a, neg_zero]

end BoundedWeights.ExactLP
