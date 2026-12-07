module

public import Solution.Optimization.ExactLP.Separation.PairCutBalanceIndex
public import Solution.Optimization.ExactLP.Separation.PairCutLPObjective
import all Solution.Optimization.ExactLP.Machines.BinaryIndices
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Separation.PairCutBalanceFront
import all Solution.Optimization.ExactLP.Separation.PairCutBalanceIndex
import all Solution.Optimization.ExactLP.Separation.PairCutContractionEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutDimensionEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutLPDualFields
import all Solution.Optimization.ExactLP.Separation.PairCutLPMatrix
import all Solution.Optimization.ExactLP.Separation.PairCutLPObjective
import all Solution.Optimization.ExactLP.Separation.PairCutLPSolver
import all Solution.Optimization.ExactLP.Separation.PairCutRowLayout
import all Solution.Optimization.ExactLP.Separation.PairCutSparseEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutSparseLPEncoding
import all Solution.Optimization.ExactLP.Slack.BoxedLPBasicRows
import all Solution.Optimization.ExactLP.Slack.BoxedLPHeader
import all Solution.Optimization.ExactLP.Slack.FlowLP
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Slack.LPCertificate
import all Solution.Optimization.ExactLP.Slack.ObjectiveCoordinateEncoding
import all Solution.Optimization.ExactLP.Slack.ResidualQueries

/-! # Encoding both signed copies of the pair-cut balance equations -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def balanceSharedWord (G : Instance) (x : Point G) : Word :=
  slackContextWord (slackUnaryDimensionsWord G.n G.f G.m) (listedLPFieldsWord (listedBoxedSlackLP G x ∅))

private def balanceEntryWord (G : Instance) (x : Point G) (i : ℕ) : Word :=
  slackContextWord (unaryNatWord i) (balanceSharedWord G x)

private noncomputable def balanceEntryDimensionsMachine : PolyMachine :=
  composePolyMachines takeFramePayloadMachine keepFrameContextMachine

private theorem balance_entry_dimensions_machine_computes (G : Instance) (x : Point G) (i : ℕ) :
    balanceEntryDimensionsMachine.computes (balanceEntryWord G x i) (slackUnaryDimensionsWord G.n G.f G.m) :=
  compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes (unaryNatWord i) (balanceSharedWord G x))
    (keep_frame_context_machine_computes (slackUnaryDimensionsWord G.n G.f G.m)
      (listedLPFieldsWord (listedBoxedSlackLP G x ∅)))

private noncomputable def balanceEntryFrontSizeMachine : PolyMachine :=
  composePolyMachines balanceEntryDimensionsMachine pairCutFrontCountMachine

private theorem balance_entry_front_size_machine_computes (G : Instance) (x : Point G) (i : ℕ) :
    balanceEntryFrontSizeMachine.computes (balanceEntryWord G x i) (unaryNatWord (pairCutFrontOrder G).length) :=
  compose_poly_machines_computes _ _ _ _ _ (balance_entry_dimensions_machine_computes G x i)
    (pair_cut_front_count_machine_computes G)

private noncomputable def balanceRowEmitter (rank front : PolyMachine) (negative : Bool) : PolyMachine :=
  let lp := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let suffix := composePolyMachines (pairOutputMachine rank lp) (boxedSlackDualSignedColumnMachine negative)
  concatenateOutputsMachine (mapWordMachine (fun _ => []) (ratWord 0))
    (concatenateOutputsMachine front suffix)

private theorem balance_row_emitter_computes (G : Instance) (x : Point G) (s t : G.GadgetVertex)
    (i : ℕ) (col : Fin (slackLPColumnOrder G).length) (negative : Bool)
    {rank front : PolyMachine}
    (hRank : rank.computes (balanceEntryWord G x i) (natWord (col.val + 1)))
    (hFront : front.computes (balanceEntryWord G x i)
      (pairCutBalanceFrontWord G x s t (slackLPColumnOrder G)[col.val] negative)) :
    (balanceRowEmitter rank front negative).computes (balanceEntryWord G x i)
      (encodeListedLPRow (pairCutListedRow G x s t (.balance (slackLPColumnOrder G)[col.val] negative))) := by
  have hLP := compose_poly_machines_computes _ _ _ _ _
    (take_frame_payload_computes (unaryNatWord i) (balanceSharedWord G x))
    (take_frame_payload_computes (slackUnaryDimensionsWord G.n G.f G.m)
      (listedLPFieldsWord (listedBoxedSlackLP G x ∅)))
  have hColumn := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hRank hLP)
    (boxed_slack_dual_signed_column_machine_computes G x ∅ col negative)
  rw [pair_cut_balance_row_word_split, List.append_assoc]
  exact concatenate_outputs_machine_computes (constant_word_machine_computes (balanceEntryWord G x i) (ratWord 0))
    (concatenate_outputs_machine_computes hFront hColumn)

private noncomputable def priceBalanceRankMachine (sign : Bool) : PolyMachine :=
  let dbl := unarySumMachine keepFrameContextMachine keepFrameContextMachine
  let bias := mapWordMachine (fun _ => []) (unaryNatWord (if sign then 2 else 1))
  composePolyMachines (unarySumMachine dbl bias) countFlagsMachine

private theorem price_balance_rank_machine_computes (G : Instance) (x : Point G) (v : Fin G.n) (sign : Bool) :
    (priceBalanceRankMachine sign).computes (balanceEntryWord G x v.val)
      (natWord ((pairCutPriceLPIndex G v sign).val + 1)) := by
  have hv := keep_frame_context_machine_computes (unaryNatWord v.val) (balanceSharedWord G x)
  have hBias := constant_word_machine_computes (balanceEntryWord G x v.val) (unaryNatWord (if sign then 2 else 1))
  have h := unary_sum_machine_computes (unary_sum_machine_computes hv hv) hBias
  have hRank : (pairCutPriceLPIndex G v sign).val + 1 = v.val + v.val + (if sign then 2 else 1) := by
    cases sign <;> simp only [pairCutPriceLPIndex, two_mul, ite_true, ite_false, Bool.false_eq_true, Nat.add_zero]
  rw [hRank]
  exact compose_poly_machines_computes _ _ _ _ _ h (count_unary_nat_word_machine_computes _)

private noncomputable def priceBalanceFrontMachine (sign negative : Bool) : PolyMachine :=
  let query := composePolyMachines (pairOutputMachine keepFrameContextMachine balanceEntryFrontSizeMachine)
    unframeUnarySelectorMachine
  composePolyMachines query (coordinateCoefficientsMachine (if sign = negative then 1 else -1))

private theorem price_balance_front_machine_computes (G : Instance) (x : Point G) (s t : G.GadgetVertex)
    (v : Fin G.n) (sign negative : Bool) :
    (priceBalanceFrontMachine sign negative).computes (balanceEntryWord G x v.val)
      (pairCutBalanceFrontWord G x s t (.inl (v, sign)) negative) := by
  let width := (pairCutFrontOrder G).length
  have hRank := keep_frame_context_machine_computes (unaryNatWord v.val) (balanceSharedWord G x)
  have hWidth := balance_entry_front_size_machine_computes G x v.val
  have hQuery := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hRank hWidth)
    (unframe_unary_selector_machine_computes v.val (unaryNatWord width))
  rw [pair_cut_price_balance_front_word]
  exact compose_poly_machines_computes _ _ _ _ _ hQuery
    (coordinate_coefficients_machine_computes (unaryNatWord width) (List.length_replicate ..)
      (pairCutOriginalFrontRank G v) (if sign = negative then 1 else -1))

private noncomputable def priceBalanceRowMachine (sign negative : Bool) : PolyMachine :=
  balanceRowEmitter (priceBalanceRankMachine sign) (priceBalanceFrontMachine sign negative) negative

private theorem price_balance_row_machine_computes (G : Instance) (x : Point G) (s t : G.GadgetVertex)
    (v : Fin G.n) (sign negative : Bool) :
    (priceBalanceRowMachine sign negative).computes (balanceEntryWord G x v.val)
      (encodeListedLPRow (pairCutListedRow G x s t (.balance (.inl (v, sign)) negative))) := by
  have hFront := price_balance_front_machine_computes G x s t v sign negative
  have hEq := pair_cut_price_lp_index_column G v sign
  have h := balance_row_emitter_computes G x s t v.val (pairCutPriceLPIndex G v sign) negative
    (price_balance_rank_machine_computes G x v sign) (hEq.symm ▸ hFront)
  simpa only [priceBalanceRowMachine, hEq] using h

private noncomputable def flowBalanceRankMachine : PolyMachine :=
  let n := composePolyMachines balanceEntryDimensionsMachine keepFrameContextMachine
  let off := unarySumMachine n n
  let one := mapWordMachine (fun _ => []) (unaryNatWord 1)
  composePolyMachines (unarySumMachine (unarySumMachine off keepFrameContextMachine) one) countFlagsMachine

private theorem flow_balance_rank_machine_computes (G : Instance) (x : Point G) (i : Fin (pairCutBalanceFlows G).length) :
    flowBalanceRankMachine.computes (balanceEntryWord G x i.val) (natWord ((pairCutFlowLPIndex G i).val + 1)) := by
  have hN := compose_poly_machines_computes _ _ _ _ _ (balance_entry_dimensions_machine_computes G x i.val)
    (keep_frame_context_machine_computes (unaryNatWord G.n)
      (slackContextWord (unaryNatWord G.f) (unaryNatWord G.m)))
  have hi := keep_frame_context_machine_computes (unaryNatWord i.val) (balanceSharedWord G x)
  have hCount := unary_sum_machine_computes (unary_sum_machine_computes (unary_sum_machine_computes hN hN) hi)
    (constant_word_machine_computes (balanceEntryWord G x i.val) (unaryNatWord 1))
  have h := compose_poly_machines_computes _ _ _ _ _ hCount (count_unary_nat_word_machine_computes _)
  simpa only [flowBalanceRankMachine, pairCutFlowLPIndex, two_mul] using h

private noncomputable def flowBalanceFrontMachine : PolyMachine :=
  composePolyMachines balanceEntryFrontSizeMachine zeroCoefficientsMachine

private noncomputable def flowBalanceRowMachine (negative : Bool) : PolyMachine :=
  balanceRowEmitter flowBalanceRankMachine flowBalanceFrontMachine negative

private theorem flow_balance_row_machine_computes (G : Instance) (x : Point G) (s t : G.GadgetVertex)
    (i : Fin (pairCutBalanceFlows G).length) (negative : Bool) :
    (flowBalanceRowMachine negative).computes (balanceEntryWord G x i.val)
      (encodeListedLPRow (pairCutListedRow G x s t (.balance (.inr (pairCutBalanceFlows G)[i.val]) negative))) := by
  have hFront := compose_poly_machines_computes _ _ _ _ _ (balance_entry_front_size_machine_computes G x i.val)
    (zero_coefficients_machine_computes (pairCutFrontOrder G).length)
  have hEq := pair_cut_flow_lp_index_column G i
  have hFront' : flowBalanceFrontMachine.computes (balanceEntryWord G x i.val)
      (pairCutBalanceFrontWord G x s t (slackLPColumnOrder G)[(pairCutFlowLPIndex G i).val] negative) := by
    rw [hEq, pair_cut_flow_balance_front_word]
    exact hFront
  have h := balance_row_emitter_computes G x s t i.val (pairCutFlowLPIndex G i) negative
    (flow_balance_rank_machine_computes G x i) hFront'
  simpa only [flowBalanceRowMachine, hEq] using h

private noncomputable def priceBalanceBlockMachine : PolyMachine :=
  concatenateOutputsMachine (priceBalanceRowMachine false false)
    (concatenateOutputsMachine (priceBalanceRowMachine false true)
      (concatenateOutputsMachine (priceBalanceRowMachine true false) (priceBalanceRowMachine true true)))

private def priceBalanceBlockWord (G : Instance) (x : Point G) (s t : G.GadgetVertex) (v : Fin G.n) : Word :=
  [(false, false), (false, true), (true, false), (true, true)].flatMap fun (b, n) =>
    encodeListedLPRow (pairCutListedRow G x s t (.balance (.inl (v, b)) n))

private theorem price_balance_block_machine_computes (G : Instance) (x : Point G) (s t : G.GadgetVertex) (v : Fin G.n) :
    priceBalanceBlockMachine.computes (balanceEntryWord G x v.val) (priceBalanceBlockWord G x s t v) := by
  have h := price_balance_row_machine_computes G x s t v
  have hRun := concatenate_outputs_machine_computes (h false false)
    (concatenate_outputs_machine_computes (h false true)
      (concatenate_outputs_machine_computes (h true false) (h true true)))
  simpa only [priceBalanceBlockMachine, priceBalanceBlockWord, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] using hRun

private noncomputable def flowBalanceBlockMachine : PolyMachine :=
  concatenateOutputsMachine (flowBalanceRowMachine false) (flowBalanceRowMachine true)

private def flowBalanceBlockWord (G : Instance) (x : Point G) (s t : G.GadgetVertex)
    (a : (Fin G.n × Fin G.n) × SlackNetworkArc G) : Word :=
  encodeListedLPRow (pairCutListedRow G x s t (.balance (.inr a) false)) ++
    encodeListedLPRow (pairCutListedRow G x s t (.balance (.inr a) true))

private theorem flow_balance_block_machine_computes (G : Instance) (x : Point G) (s t : G.GadgetVertex)
    (i : Fin (pairCutBalanceFlows G).length) :
    flowBalanceBlockMachine.computes (balanceEntryWord G x i.val)
      (flowBalanceBlockWord G x s t (pairCutBalanceFlows G)[i.val]) :=
  concatenate_outputs_machine_computes (flow_balance_row_machine_computes G x s t i false)
    (flow_balance_row_machine_computes G x s t i true)

private noncomputable def balanceIndexedGroupMachine (count entry : PolyMachine) : PolyMachine :=
  let copy := mapWordMachine (fun b => [b]) []
  composePolyMachines (pairOutputMachine (composePolyMachines keepFrameContextMachine count) copy)
    (unaryIndexedBatchMachine entry)

private theorem balance_indexed_group_machine_computes (G : Instance) (x : Point G) (count entry : PolyMachine)
    (n : ℕ) (out : Fin n → Word)
    (hCount : count.computes (slackUnaryDimensionsWord G.n G.f G.m) (unaryNatWord n))
    (hEntry : ∀ i : Fin n, entry.computes (balanceEntryWord G x i.val) (out i)) :
    (balanceIndexedGroupMachine count entry).computes (balanceSharedWord G x)
      ((List.finRange n).flatMap out) := by
  let dims := slackUnaryDimensionsWord G.n G.f G.m
  let lp := listedLPFieldsWord (listedBoxedSlackLP G x ∅)
  let input := balanceSharedWord G x
  have hCopy : (mapWordMachine (fun b => [b]) []).computes input input := by
    simpa using map_word_machine_computes (fun b => [b]) [] input
  have hDimCount := compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes dims lp) hCount
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hDimCount hCopy)
    (unary_indexed_batch_machine_computes entry n input out hEntry)

private noncomputable def balanceRowsFromFieldsMachine : PolyMachine :=
  concatenateOutputsMachine (balanceIndexedGroupMachine keepFrameContextMachine priceBalanceBlockMachine)
    (balanceIndexedGroupMachine slackFlowColumnCountMachine flowBalanceBlockMachine)

set_option maxHeartbeats 900000 in
private theorem balance_rows_from_fields_machine_computes (G : Instance) (x : Point G) (s t : G.GadgetVertex) :
    balanceRowsFromFieldsMachine.computes (balanceSharedWord G x)
      (((listBothOrientations (slackLPColumnOrder G)).map (fun (a, b) => PairCutRow.balance a b)).flatMap
        (fun r => encodeListedLPRow (pairCutListedRow G x s t r))) := by
  have hPrices := balance_indexed_group_machine_computes G x keepFrameContextMachine priceBalanceBlockMachine G.n
    (priceBalanceBlockWord G x s t)
    (keep_frame_context_machine_computes (unaryNatWord G.n)
      (slackContextWord (unaryNatWord G.f) (unaryNatWord G.m))) (price_balance_block_machine_computes G x s t)
  have hCount := slack_flow_column_count_machine_computes G
  rw [← pair_cut_balance_flows_length] at hCount
  have hFlows := balance_indexed_group_machine_computes G x slackFlowColumnCountMachine flowBalanceBlockMachine
    (pairCutBalanceFlows G).length (fun i => flowBalanceBlockWord G x s t (pairCutBalanceFlows G)[i.val])
    hCount (flow_balance_block_machine_computes G x s t)
  have hFlowWord := flat_map_fin_range_get_elem (pairCutBalanceFlows G) (flowBalanceBlockWord G x s t)
  rw [hFlowWord] at hFlows
  have hWord :
      (((listBothOrientations (slackLPColumnOrder G)).map (fun (a, b) => PairCutRow.balance a b)).flatMap
        (fun r => encodeListedLPRow (pairCutListedRow G x s t r))) =
      (List.finRange G.n).flatMap (priceBalanceBlockWord G x s t) ++
        (pairCutBalanceFlows G).flatMap (flowBalanceBlockWord G x s t) := by
    simp only [pair_cut_balance_column_order, pairCutBalancePrices, listBothOrientations, List.flatMap_append,
      List.flatMap_map, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    apply congrArg₂ List.append
    · apply congrArg ((List.finRange G.n).flatMap)
      funext v
      simp only [priceBalanceBlockWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    · rfl
  rw [hWord]
  exact concatenate_outputs_machine_computes hPrices hFlows

private noncomputable def pairCutLPBalanceRowsMachine : PolyMachine :=
  composePolyMachines (pairOutputMachine pairCutRequestDimensionsMachine pairCutSlackLPFieldsMachine)
    balanceRowsFromFieldsMachine

private theorem pair_cut_lp_balance_rows_machine_computes (G : Instance) (x : Point G)
    (s t : G.GadgetVertex) (blocks : List (Finset G.GadgetVertex)) :
    pairCutLPBalanceRowsMachine.computes (pairCutRequestWord G x s t blocks)
      (((listBothOrientations (slackLPColumnOrder G)).map (fun (a, b) => PairCutRow.balance a b)).flatMap
        (fun r => encodeListedLPRow (pairCutListedRow G x s t r))) :=
  compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (pair_cut_request_dimensions_machine_computes G x s t blocks)
      (pair_cut_slack_lp_fields_machine_computes G x s t blocks))
    (balance_rows_from_fields_machine_computes G x s t)

end BoundedWeights.ExactLP
