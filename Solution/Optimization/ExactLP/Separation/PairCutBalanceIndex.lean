module

public import Solution.Optimization.ExactLP.Separation.PairCutBalanceFront
import all Solution.Optimization.ExactLP.Separation.PairCutRanks
import all Solution.Optimization.ExactLP.Slack.FlowLP
import all Solution.Optimization.ExactLP.Slack.LPCertificate
import all Solution.Optimization.ExactLP.Slack.OperandLookup

/-! # Ranks of the two parts of the boxed slack column order -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def pairCutBalancePrices (G : Instance) : List (SlackFlowColumn G) :=
  (listBothOrientations (List.finRange G.n)).map Sum.inl

private def pairCutBalanceFlows (G : Instance) : List ((Fin G.n × Fin G.n) × SlackNetworkArc G) :=
  listCartesian (listCartesian (List.finRange G.n) (List.finRange G.n)) (slackFlowArcOrder G)

private theorem pair_cut_balance_column_order (G : Instance) :
    slackLPColumnOrder G = pairCutBalancePrices G ++ (pairCutBalanceFlows G).map Sum.inr :=
  slack_column_order_eq G

private theorem pair_cut_balance_prices_length (G : Instance) :
    (pairCutBalancePrices G).length = 2 * G.n := by
  simp only [pairCutBalancePrices, List.length_map, list_orientations_length, List.length_finRange]

private theorem pair_cut_balance_flows_length (G : Instance) :
    (pairCutBalanceFlows G).length = G.n * G.n * (slackFlowArcOrder G).length := by
  simp only [pairCutBalanceFlows, list_cartesian_length, List.length_finRange]

private def pairCutPriceLPIndex (G : Instance) (v : Fin G.n) (b : Bool) :
    Fin (slackLPColumnOrder G).length :=
  ⟨2 * v.val + (if b then 1 else 0), by
    rw [pair_cut_balance_column_order, List.length_append, pair_cut_balance_prices_length]
    have := v.isLt
    cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> omega⟩

private theorem pair_cut_price_lp_index_column (G : Instance) (v : Fin G.n) (b : Bool) :
    (slackLPColumnOrder G)[(pairCutPriceLPIndex G v b).val] = .inl (v, b) := by
  have hv : v.val < (List.finRange G.n).length := by simpa only [List.length_finRange] using v.isLt
  let i := 2 * v.val + (if b then 1 else 0)
  have hPrice : i < (pairCutBalancePrices G).length := by
    rw [pair_cut_balance_prices_length]
    dsimp [i]
    have := v.isLt
    cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> omega
  change (slackLPColumnOrder G)[i]'((pairCutPriceLPIndex G v b).isLt) = _
  simp only [pair_cut_balance_column_order, List.getElem_append_left hPrice]
  have hAt : i < (listBothOrientations (List.finRange G.n)).length := by
    simpa only [pairCutBalancePrices, List.length_map] using hPrice
  have hMap : (pairCutBalancePrices G)[i]'hPrice =
      Sum.inl ((listBothOrientations (List.finRange G.n))[i]'hAt) := List.getElem_map Sum.inl
  have h := get_elem_list_both_orientations (List.finRange G.n) ⟨v.val, hv⟩ b
  rw [List.getElem_finRange] at h
  exact hMap.trans (congrArg Sum.inl h)

private def pairCutFlowLPIndex (G : Instance) (i : Fin (pairCutBalanceFlows G).length) :
    Fin (slackLPColumnOrder G).length :=
  ⟨2 * G.n + i.val, by
    rw [pair_cut_balance_column_order, List.length_append, pair_cut_balance_prices_length, List.length_map]
    exact Nat.add_lt_add_left i.isLt _⟩

private theorem pair_cut_flow_lp_index_column (G : Instance) (i : Fin (pairCutBalanceFlows G).length) :
    (slackLPColumnOrder G)[(pairCutFlowLPIndex G i).val] = .inr (pairCutBalanceFlows G)[i.val] := by
  have hi : (pairCutBalancePrices G).length ≤ 2 * G.n + i.val := by
    rw [pair_cut_balance_prices_length]
    exact Nat.le_add_right _ _
  simp only [pairCutFlowLPIndex, pair_cut_balance_column_order, List.getElem_append_right hi,
    pair_cut_balance_prices_length, Nat.add_sub_cancel_left, List.getElem_map]

end BoundedWeights.ExactLP
