module

public import Solution.Optimization.ExactLP.Separation.GadgetCutRelaxation
public import Solution.Optimization.ExactLP.Separation.SlackDualMultipliers
import all Solution.Optimization.ExactLP.Foundation
import all Solution.Optimization.ExactLP.Separation.GadgetCutRelaxation
import all Solution.Optimization.ExactLP.Separation.GreedyCutPotential
import all Solution.Optimization.ExactLP.Separation.OddCuts
import all Solution.Optimization.ExactLP.Separation.SlackDualMultipliers
import all Solution.Optimization.ExactLP.Slack.FlowLP

/-! # Dual linear inequalities for the gadget cut relaxation -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private def gadgetSlackLinearObjective (G : Instance) (y : G.GadgetVertex → ℚ) :
    SlackFlowColumn G → ℚ
  | .inl (v, b) => if b then -y (.inl v) else y (.inl v)
  | .inr _ => 0

private def boxedSlackFeasible (G : Instance) (x : Point G) (X : SlackFlowColumn G → ℚ) : Prop :=
  ∀ r, boxedSlackLPRhs G x r ≤ ∑ a, boxedSlackLPMatrix G x r a * X a

private theorem gadget_slack_objective_eval (G : Instance) (y : G.GadgetVertex → ℚ)
    (X : SlackFlowColumn G → ℚ) :
    (∑ a, gadgetSlackLinearObjective G y a * X a) =
      ∑ v : Fin G.n, (X (.inl (v, false)) - X (.inl (v, true))) * y (.inl v) := by
  rw [Fintype.sum_sum_type]
  simp only [gadgetSlackLinearObjective, zero_mul, sum_const_zero, add_zero]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro v _
  rw [show (univ : Finset Bool) = {false, true} by decide]
  simp only [mem_singleton, Bool.false_eq_true, not_false_eq_true, sum_insert, sum_singleton,
    ite_false, ite_true]
  ring

/-- Optimizing the rational cut coordinates against the least-slack
potentials uses the same boxed flow rows as the least-slack optimizer. -/
private theorem gadget_cut_upper_bound_iff_boxed_slack (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) (y : G.GadgetVertex → ℚ) (cost : ℚ) :
    gadgetCutUpperBound G x y cost ↔
      ∀ X, boxedSlackFeasible G x X →
        (∑ a, gadgetSlackLinearObjective G y a * X a) + gadgetFractionalPathCost G x y ≤ cost := by
  constructor
  · intro h X hX
    have hRows := ((boxed_slack_lp_rows_exact G x X).mp hX).1
    obtain ⟨pPlus, pMinus, f, rfl⟩ := unpack_slack_lp_point G X
    have hFeasible := (slack_lp_rows_exact G x pPlus pMinus f).mp (fun r => by
      rw [linear_form_dot_product]
      exact hRows r)
    have hp := (slack_flow_lp_projection G x hx pPlus pMinus hFeasible.1).mpr ⟨f, hFeasible⟩
    rw [gadget_slack_objective_eval]
    exact h (fun v => pPlus v - pMinus v) hp
  · intro h p hp
    obtain ⟨X, hRows, hBox, hX⟩ := slack_matrix_feasible_box_lift G x hx p hp
    have hb := h X ((boxed_slack_lp_rows_exact G x X).mpr ⟨hRows, hBox⟩)
    rw [gadget_slack_objective_eval] at hb
    simpa only [hX, gadgetFractionalCost] using hb

private abbrev GadgetPathEdge (G : Instance) := Fin G.m × Bool

private def gadgetPathGap (G : Instance) (y : G.GadgetVertex → ℚ) (e : GadgetPathEdge G) : ℚ :=
  if e.2 then y (.inr e.1) - y (.inl (G.link e.1).2)
  else y (.inl (G.link e.1).1) - y (.inr e.1)

private def gadgetPathWeight (G : Instance) (x : Point G) (e : GadgetPathEdge G) : ℚ :=
  if e.2 then x e.1 else 1 - x e.1

private theorem gadget_fractional_path_cost_as_edge_sum (G : Instance) (x : Point G)
    (y : G.GadgetVertex → ℚ) :
    gadgetFractionalPathCost G x y =
      ∑ e, gadgetPathWeight G x e * |gadgetPathGap G y e| := by
  rw [Fintype.sum_prod_type]
  simp only [show (univ : Finset Bool) = {false, true} by decide, mem_singleton, Bool.false_eq_true,
    not_false_eq_true, sum_insert, sum_singleton, gadgetPathWeight, gadgetPathGap, ite_false, ite_true,
    sum_add_distrib, gadgetFractionalPathCost]

private structure GadgetCutDualPoint (G : Instance) (x : Point G)
    (blocks : List (Finset G.GadgetVertex)) (source sink : G.GadgetVertex)
    (y : G.GadgetVertex → ℚ) (d : GadgetPathEdge G → ℚ) (μ : BoxedSlackRow G → ℚ) : Prop where
  coordinates : GadgetCutCoordinates G blocks source sink y
  gap_le : ∀ e, gadgetPathGap G y e ≤ d e
  neg_gap_le : ∀ e, -gadgetPathGap G y e ≤ d e
  multiplier_nonneg : ∀ r, 0 ≤ μ r
  balance : ∀ a, gadgetSlackLinearObjective G y a + ∑ r, μ r * boxedSlackLPMatrix G x r a = 0

private def gadgetCutDualCost (G : Instance) (x : Point G) (d : GadgetPathEdge G → ℚ)
    (μ : BoxedSlackRow G → ℚ) : ℚ :=
  (∑ e, gadgetPathWeight G x e * d e) - ∑ r, μ r * boxedSlackLPRhs G x r

/-- Nonnegative multipliers for the boxed slack constraints give a
fractional upper bound, so a feasible dual point yields an actual cut. -/
private theorem gadget_cut_dual_point_upper_bound (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) {blocks : List (Finset G.GadgetVertex)} {source sink : G.GadgetVertex}
    {y : G.GadgetVertex → ℚ} {d : GadgetPathEdge G → ℚ} {μ : BoxedSlackRow G → ℚ}
    (h : GadgetCutDualPoint G x blocks source sink y d μ) :
    gadgetCutUpperBound G x y (gadgetCutDualCost G x d μ) := by
  apply (gadget_cut_upper_bound_iff_boxed_slack G x hx y _).mpr
  intro X hX
  have hPrice : (∑ a, gadgetSlackLinearObjective G y a * X a) ≤
      -(∑ r, μ r * boxedSlackLPRhs G x r) := by
    have hObjective (a : SlackFlowColumn G) :
        gadgetSlackLinearObjective G y a = -(∑ r, μ r * boxedSlackLPMatrix G x r a) :=
      eq_neg_of_add_eq_zero_left (h.balance a)
    have hSum :
        (∑ a, gadgetSlackLinearObjective G y a * X a) =
          -(∑ r, μ r * ∑ a, boxedSlackLPMatrix G x r a * X a) := by
      simp only [hObjective, neg_mul, sum_neg_distrib, Finset.sum_mul]
      congr 1
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      simp only [mul_sum, mul_assoc]
    rw [hSum, neg_le_neg_iff]
    exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hX r) (h.multiplier_nonneg r)
  have hPath : gadgetFractionalPathCost G x y ≤ ∑ e, gadgetPathWeight G x e * d e := by
    rw [gadget_fractional_path_cost_as_edge_sum]
    apply sum_le_sum
    intro e _
    have hWeight : 0 ≤ gadgetPathWeight G x e := by
      obtain ⟨he, he'⟩ := base_boxes G x hx e.1
      rcases e with ⟨e, b⟩
      cases b
      · exact sub_nonneg.mpr he'
      · exact he
    apply mul_le_mul_of_nonneg_left _ hWeight
    exact abs_le.mpr ⟨neg_le.mp (h.neg_gap_le e), h.gap_le e⟩
  unfold gadgetCutDualCost
  linarith only [hPrice, hPath]

private theorem gadget_cut_from_dual_point (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) {blocks : List (Finset G.GadgetVertex)} {source sink : G.GadgetVertex}
    {y : G.GadgetVertex → ℚ} {d : GadgetPathEdge G → ℚ} {μ : BoxedSlackRow G → ℚ}
    (h : GadgetCutDualPoint G x blocks source sink y d μ) :
    ∃ v : G.GadgetVertex, let Y := cutLevel y univ (y v)
      respectsContractions blocks Y ∧ source ∈ Y ∧ sink ∉ Y ∧
        G.gadgetObjective x Y ≤ gadgetCutDualCost G x d μ :=
  gadget_cut_from_fractional_upper_bound G x hx h.coordinates (gadget_cut_dual_point_upper_bound G x hx h)

private def gadgetCutDualBox (G : Instance) (d : GadgetPathEdge G → ℚ)
    (μ : BoxedSlackRow G → ℚ) : Prop :=
  (∀ e, 0 ≤ d e ∧ d e ≤ 1) ∧ ∀ r, μ r ≤ (slackDualMultiplierBound G : ℚ)

private theorem gadget_slack_objective_at_indicator (G : Instance) (Y : Finset G.GadgetVertex)
    (a : SlackFlowColumn G) :
    gadgetSlackLinearObjective G (cutIndicator Y) a = slackLPObjectiveVector G (G.originalShore Y) a := by
  let X : SlackFlowColumn G → ℚ := Pi.single a 1
  have hEval (f : SlackFlowColumn G → ℚ) : (∑ c, f c * X c) = f a := by
    rw [sum_eq_single a]
    · simp [X]
    · intro c _ hc
      rw [show X c = 0 from Pi.single_eq_of_ne hc _, mul_zero]
    · simp
  rw [← hEval (gadgetSlackLinearObjective G (cutIndicator Y)),
    ← hEval (slackLPObjectiveVector G (G.originalShore Y)), gadget_slack_objective_eval,
    sum_original_cut_indicator, slack_lp_dot_objective_eq]

private theorem gadget_path_gap_indicator_bound (G : Instance) (Y : Finset G.GadgetVertex)
    (e : GadgetPathEdge G) :
    |gadgetPathGap G (cutIndicator Y) e| ≤ 1 := by
  have h (v : G.GadgetVertex) : 0 ≤ cutIndicator Y v ∧ cutIndicator Y v ≤ 1 := by
    by_cases hv : v ∈ Y <;> simp [cutIndicator, hv]
  have hDiff (a b : G.GadgetVertex) : |cutIndicator Y a - cutIndicator Y b| ≤ 1 := by
    apply abs_le.mpr
    exact ⟨by linarith only [(h a).1, (h b).2], by linarith only [(h a).2, (h b).1]⟩
  rcases e with ⟨e, b⟩
  cases b
  · exact hDiff (.inl (G.link e).1) (.inr e)
  · exact hDiff (.inr e) (.inl (G.link e).2)

/-- Every legal separating shore lifts to the finite bounded dual program
with exactly its gadget cost. -/
private theorem gadget_cut_indicator_dual_lift (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    {blocks : List (Finset G.GadgetVertex)} {source sink : G.GadgetVertex} {Y : Finset G.GadgetVertex}
    (hY : respectsContractions blocks Y) (hs : source ∈ Y) (ht : sink ∉ Y) :
    ∃ d μ, GadgetCutDualPoint G x blocks source sink (cutIndicator Y) d μ ∧
      gadgetCutDualBox G d μ ∧ gadgetCutDualCost G x d μ = G.gadgetObjective x Y := by
  obtain ⟨μ, hμ, hBalance, hCost⟩ := boxed_slack_dual_multipliers G x hx (G.originalShore Y)
  let d (e : GadgetPathEdge G) := |gadgetPathGap G (cutIndicator Y) e|
  refine ⟨d, μ, ⟨(gadget_cut_indicator_lift G x hx hY hs ht).1,
    fun _ => le_abs_self _, fun _ => neg_le_abs _, fun r => (hμ r).1, ?_⟩, ?_, ?_⟩
  · intro a
    rw [gadget_slack_objective_at_indicator]
    exact hBalance a
  · exact ⟨fun e => ⟨abs_nonneg _, gadget_path_gap_indicator_bound G Y e⟩, fun r => (hμ r).2⟩
  · unfold gadgetCutDualCost
    rw [sub_eq_add_neg, hCost, ← gadget_fractional_path_cost_as_edge_sum,
      gadget_indicator_path_cost, Instance.gadgetObjective, add_comm]

/-- The finite bounded program recovers a minimum gadget cut by testing
thresholds at the coordinates of any optimal solution. -/
private theorem minimum_pair_cut_from_dual_optimum (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    {blocks : List (Finset G.GadgetVertex)} {source sink : G.GadgetVertex}
    {y : G.GadgetVertex → ℚ} {d : GadgetPathEdge G → ℚ} {μ : BoxedSlackRow G → ℚ}
    (hPoint : GadgetCutDualPoint G x blocks source sink y d μ)
    (hOpt : ∀ z d' μ', GadgetCutDualPoint G x blocks source sink z d' μ' →
      gadgetCutDualBox G d' μ' → gadgetCutDualCost G x d μ ≤ gadgetCutDualCost G x d' μ') :
    ∃ v, let Y := cutLevel y univ (y v)
      MinimumPairCut blocks (G.gadgetObjective x) source sink Y ∧
        G.gadgetObjective x Y = gadgetCutDualCost G x d μ := by
  obtain ⟨v, hY, hs, ht, hle⟩ := gadget_cut_from_dual_point G x hx hPoint
  have hLower (Z : Finset G.GadgetVertex) (hZ : respectsContractions blocks Z)
      (hsZ : source ∈ Z) (htZ : sink ∉ Z) : gadgetCutDualCost G x d μ ≤ G.gadgetObjective x Z := by
    obtain ⟨d', μ', hP, hBox, hEq⟩ := gadget_cut_indicator_dual_lift G x hx hZ hsZ htZ
    exact (hOpt _ _ _ hP hBox).trans_eq hEq
  exact ⟨v, ⟨hY, hs, ht, fun Z hZ hsZ htZ => hle.trans (hLower Z hZ hsZ htZ)⟩,
    le_antisymm hle (hLower _ hY hs ht)⟩

end BoundedWeights.ExactLP
