module

public import Solution.Optimization.ExactLP.Slack.FlowLP
import all Solution.Optimization.ExactLP.Flow.DirectedCuts
import all Solution.Optimization.ExactLP.Flow.Residual
import all Solution.Optimization.ExactLP.Slack.FlowLP

/-! # Writing a shore inequality as a sum of extended flow rows -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private def slackRowGap (G : Instance) (x : Point G) (X : SlackFlowColumn G → ℚ)
    (r : SlackFlowRow G) : ℚ :=
  (slackLPRow G x r).1 X - (slackLPRow G x r).2

private def slackShoreFlowRow (G : Instance) (pair : SlackFlowPair G) (v : Fin G.n) : SlackFlowRow G :=
  if v = pair.val.2 then .inr (.inr (pair, .inr (.inr ())))
  else .inr (.inr (pair, .inr (.inl (v, false))))

private def slackShoreArcRow (G : Instance) (pair : SlackFlowPair G)
    (a : SlackNetworkArc G) (upper : Bool) : SlackFlowRow G :=
  .inr (.inr (pair, .inl (a, upper)))

private noncomputable def slackShoreRows (G : Instance) (U : Shore G) (pair : SlackFlowPair G) :
    List (SlackFlowRow G) :=
  let tail := slackNetworkTail G pair.val.2
  let head := slackNetworkHead G pair.val.1
  ((univ \ U).toList.map (slackShoreFlowRow G pair)) ++
    ((univ.filter fun a => tail a ∉ U ∧ head a ∈ U).toList.map fun a =>
      slackShoreArcRow G pair a true) ++
    ((univ.filter fun a => head a ∉ U ∧ tail a ∈ U).toList.map fun a =>
      slackShoreArcRow G pair a false)

private theorem slack_shore_arc_row_gap (G : Instance) (x : Point G) (pair : SlackFlowPair G)
    (pPlus pMinus : Fin G.n → ℚ) (f : Fin G.n → Fin G.n → SlackNetworkArc G → ℚ)
    (a : SlackNetworkArc G) (b : Bool) :
    slackRowGap G x (packSlackLPPoint G pPlus pMinus f) (slackShoreArcRow G pair a b) =
      if b then splitSlackNetworkCapacity G x pPlus pMinus pair.val.2 a - f pair.val.1 pair.val.2 a
      else f pair.val.1 pair.val.2 a := by
  cases b
  · simp [slackRowGap, slackShoreArcRow, slackLPRow, slackLPFlow, packSlackLPPoint]
  · cases a with
    | inl a =>
      simp [slackRowGap, slackShoreArcRow, slackLPRow, slackLPFlow, packSlackLPPoint,
        splitSlackNetworkCapacity]
      ring
    | inr a =>
      simp [slackRowGap, slackShoreArcRow, slackLPRow, slackLPFlow, slackLPPrice, packSlackLPPoint,
        splitSlackNetworkCapacity]

private theorem slack_shore_flow_row_gap (G : Instance) (x : Point G) (pair : SlackFlowPair G)
    (pPlus pMinus : Fin G.n → ℚ) (f : Fin G.n → Fin G.n → SlackNetworkArc G → ℚ)
    (v : Fin G.n) (hv : v ≠ pair.val.1) :
    slackRowGap G x (packSlackLPPoint G pPlus pMinus f) (slackShoreFlowRow G pair v) =
      flowDivergence (slackNetworkTail G pair.val.2) (slackNetworkHead G pair.val.1)
        (f pair.val.1 pair.val.2) v - if v = pair.val.2 then 2 + ∑ w, pPlus w else 0 := by
  by_cases h : v = pair.val.2
  · simp [slackRowGap, slackShoreFlowRow, slackLPRow, h, slack_lp_divergence_eval,
      slackLPPrice, LinearMap.sum_apply, packSlackLPPoint]
    ring
  · simp [slackRowGap, slackShoreFlowRow, slackLPRow, slackLPSigned, h, hv, slack_lp_divergence_eval]

/-- Sum the source flow requirement, conservation off the shore, upper
capacities on entering arcs, and lower bounds on leaving arcs. All flow
terms cancel and the remaining inequality is the shore's slack bound. -/
private theorem slack_shore_rows_sum (G : Instance) (x : Point G) (U : Shore G)
    (pair : SlackFlowPair G) (hz : pair.val.1 ∈ U) (hs : pair.val.2 ∉ U)
    (X : SlackFlowColumn G → ℚ) :
    ((slackShoreRows G U pair).map (slackRowGap G x X)).sum =
      G.cutSlack x U - ∑ v ∈ U, (X (.inl (v, false)) - X (.inl (v, true))) := by
  obtain ⟨pPlus, pMinus, f, rfl⟩ := unpack_slack_lp_point G X
  let tail := slackNetworkTail G pair.val.2
  let head := slackNetworkHead G pair.val.1
  let flow := f pair.val.1 pair.val.2
  let cap := splitSlackNetworkCapacity G x pPlus pMinus pair.val.2
  have hf :
      (∑ v ∈ univ \ U, slackRowGap G x (packSlackLPPoint G pPlus pMinus f)
        (slackShoreFlowRow G pair v)) =
      directedCutValue tail head flow U - directedCutValue head tail flow U -
        (2 + ∑ w, pPlus w) := by
    have hs' : pair.val.2 ∈ univ \ U := mem_sdiff.mpr ⟨mem_univ _, hs⟩
    calc
      _ = ∑ v ∈ univ \ U,
          (flowDivergence tail head flow v - if v = pair.val.2 then 2 + ∑ w, pPlus w else 0) := by
        apply sum_congr rfl
        intro v hv
        exact slack_shore_flow_row_gap G x pair pPlus pMinus f v
          (fun h => (mem_sdiff.mp hv).2 (h.symm ▸ hz))
      _ = _ := by
        rw [sum_sub_distrib, flow_divergence_sum_cut, directed_cut_complement, directed_cut_complement]
        simp [hs', sum_ite_eq']
  have hIn :
      (∑ a ∈ univ.filter (fun a => tail a ∉ U ∧ head a ∈ U),
        slackRowGap G x (packSlackLPPoint G pPlus pMinus f) (slackShoreArcRow G pair a true)) =
      directedCutValue tail head cap U - directedCutValue tail head flow U := by
    simp only [slack_shore_arc_row_gap, ite_true]
    change (∑ a ∈ univ.filter _, (cap a - flow a)) = _
    rw [sum_sub_distrib, sum_filter, sum_filter]
    rfl
  have hOut :
      (∑ a ∈ univ.filter (fun a => head a ∉ U ∧ tail a ∈ U),
        slackRowGap G x (packSlackLPPoint G pPlus pMinus f) (slackShoreArcRow G pair a false)) =
      directedCutValue head tail flow U := by
    simp only [slack_shore_arc_row_gap, sum_filter]
    rfl
  have hCap := split_slack_network_cut_value G x pPlus pMinus pair.val.1 pair.val.2 U hz hs
  change directedCutValue tail head cap U =
    G.cutSlack x U - (∑ v ∈ U, (pPlus v - pMinus v)) + (2 + ∑ v, pPlus v) at hCap
  simp only [slackShoreRows, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    sum_map_toList]
  rw [hf, hIn, hOut]
  change _ = G.cutSlack x U - ∑ v ∈ U, (pPlus v - pMinus v)
  linarith only [hCap]

end BoundedWeights.ExactLP
