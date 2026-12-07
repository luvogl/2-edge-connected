module

public import Solution.Optimization.ExactLP.Rounding.RootedCutFlowRows
public import Solution.Optimization.ExactLP.Rounding.RootedCutMaskOptimizer
public import Solution.Optimization.ExactLP.Rounding.RootedCutSparseRows
import all Solution.Optimization.ExactLP.Rounding.RootedCutFlowRows
import all Solution.Optimization.ExactLP.Rounding.RootedCutFlows
import all Solution.Optimization.ExactLP.Rounding.RootedCutLP
import all Solution.Optimization.ExactLP.Rounding.RootedCutMaskOptimizer
import all Solution.Optimization.ExactLP.Rounding.RootedCutNetworkEncoding
import all Solution.Optimization.ExactLP.Rounding.RootedCutSparseRows
import all Solution.Optimization.ExactLP.Separation.PairCutSparseEncoding
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.LPCertificate
import all Solution.Optimization.ExactLP.Slack.OptimizationReduction
import all Solution.Optimization.ExactLP.Slack.PotentialReport
import all Solution.Optimization.ExactLP.Slack.ResidualQueries
import Solution.Optimization.ExactLP.Imports

/-! # From an encoded rooted network to its integral minimum-cost arc mask -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

noncomputable section

private theorem rooted_flow_rows_length (n m : ℕ) :
    (rootedFlowRows n m).length = (n + 1) * m + m + n * m + n * (n * 2) + n := by
  simp [rootedFlowRows, List.length_flatMap, Nat.mul_comm, Nat.add_assoc]

private def rootedFlowCopyCountMachine : PolyMachine := unaryProductMachine rootedVertexCountMachine rootedArcCountMachine

private def rootedFlowHeaderMachine : PolyMachine :=
  let two := mapWordMachine (fun _ => []) (unaryNatWord 2)
  let balances := unaryProductMachine rootedVertexCountMachine (unaryProductMachine rootedVertexCountMachine two)
  let boxes := unarySumMachine rootedFlowColumnCountMachine rootedArcCountMachine
  let rows := unarySumMachine (unarySumMachine (unarySumMachine boxes rootedFlowCopyCountMachine) balances) rootedVertexCountMachine
  concatenateOutputsMachine (composePolyMachines rootedFlowColumnCountMachine countFlagsMachine) (composePolyMachines rows countFlagsMachine)

private theorem rooted_flow_header_machine_computes {n m : ℕ} (tail head : Fin m → Fin n) (root : Fin n)
    (demand : ℤ) (enabled : Fin m → Bool) (price : Fin m → ℚ) :
    let lp := rootedFlowLP tail head root demand enabled price
    rootedFlowHeaderMachine.computes (rootedNetworkWord tail head root demand enabled price)
      (natWord lp.1.length ++ natWord lp.2.length) := by
  let input := rootedNetworkWord tail head root demand enabled price
  obtain ⟨hn, hm, _, _, _⟩ := rooted_network_fields_compute tail head root demand enabled price
  have hCol := rooted_flow_column_count_machine_computes tail head root demand enabled price
  have hCopy := unary_product_machine_computes hn hm
  have hBalances := unary_product_machine_computes hn (unary_product_machine_computes hn
    (constant_word_machine_computes input (unaryNatWord 2)))
  have hRow := unary_sum_machine_computes
    (unary_sum_machine_computes (unary_sum_machine_computes (unary_sum_machine_computes hCol hm) hCopy) hBalances) hn
  have h := concatenate_outputs_machine_computes (compose_poly_machines_computes _ _ _ _ _ hCol
    (count_unary_nat_word_machine_computes ((n + 1) * m)))
    (compose_poly_machines_computes _ _ _ _ _ hRow
      (count_unary_nat_word_machine_computes ((n + 1) * m + m + n * m + n * (n * 2) + n)))
  simpa only [rootedFlowHeaderMachine, rootedFlowCopyCountMachine, rootedFlowLP, rootedFlowVector,
    List.length_ofFn, List.length_map, rooted_flow_rows_length] using h

private def rootedArcNegPriceMachine : PolyMachine :=
  composePolyMachines (composePolyMachines (composePolyMachines takeFramePayloadMachine takeFramePayloadMachine)
    takeFramePayloadMachine) negateRationalWordMachine

private theorem rooted_arc_neg_price_machine_computes {n m : ℕ} (tail head : Fin m → Fin n) (enabled : Fin m → Bool)
    (price : Fin m → ℚ) (a : Fin m) :
    rootedArcNegPriceMachine.computes (rootedArcWord tail head enabled price a) (ratWord (-price a)) := by
  let payload := slackContextWord [enabled a] (ratWord (price a))
  have hTail := take_frame_payload_computes (natWord (tail a).val) (slackContextWord (natWord (head a).val) payload)
  have hHead := compose_poly_machines_computes _ _ _ _ _ hTail (take_frame_payload_computes (natWord (head a).val) payload)
  have hPrice := compose_poly_machines_computes _ _ _ _ _ hHead (take_frame_payload_computes [enabled a] (ratWord (price a)))
  exact compose_poly_machines_computes _ _ _ _ _ hPrice (negate_rational_word_machine_computes (price a))

private def rootedFlowObjectiveMachine : PolyMachine :=
  let costs := composePolyMachines rootedArcTableMachine (batchMachine rootedArcNegPriceMachine)
  let zeros := composePolyMachines rootedFlowCopyCountMachine zeroCoefficientsMachine
  concatenateOutputsMachine costs zeros

private theorem rooted_flow_objective_machine_computes {n m : ℕ} (tail head : Fin m → Fin n) (root : Fin n)
    (demand : ℤ) (enabled : Fin m → Bool) (price : Fin m → ℚ) :
    rootedFlowObjectiveMachine.computes (rootedNetworkWord tail head root demand enabled price)
      ((rootedFlowLP tail head root demand enabled price).1.flatMap ratWord) := by
  obtain ⟨hn, hm, _, _, hTable⟩ := rooted_network_fields_compute tail head root demand enabled price
  have hBatch := batch_machine_on_entries rootedArcNegPriceMachine (List.finRange m) (rootedArcWord tail head enabled price)
    (fun a => ratWord (-price a)) (fun a _ => rooted_arc_neg_price_machine_computes tail head enabled price a)
  have hCosts := compose_poly_machines_computes _ _ _ _ _
    (by simpa only [rootedArcWords, List.ofFn_eq_map] using hTable) hBatch
  have hCounts := unary_product_machine_computes hn hm
  have hZeros := compose_poly_machines_computes _ _ _ _ _ hCounts (zero_coefficients_machine_computes (n * m))
  have hObjective : (rootedFlowLP tail head root demand enabled price).1 =
      List.ofFn (fun a => -price a) ++ List.replicate (n * m) 0 := by
    have hGroup := rooted_flow_group_vector (0 : Fin (n + 1)) (fun a => -price a)
    simpa only [rootedFlowLP, Fin.val_zero, Nat.mul_zero, Nat.sub_zero, List.replicate_zero, List.nil_append, Nat.mul_comm m, Nat.zero_mul]
      using hGroup
  rw [hObjective, List.flatMap_append]
  simpa only [rootedFlowObjectiveMachine, rootedFlowCopyCountMachine, List.ofFn_eq_map, List.flatMap_map, Function.comp_def]
    using concatenate_outputs_machine_computes hCosts hZeros

private def rootedNonnegativeEntryMachine : PolyMachine :=
  let total := composePolyMachines takeFramePayloadMachine rootedFlowColumnCountMachine
  composePolyMachines (pairOutputMachine keepFrameContextMachine total) rootedNonnegRowMachine

private def rootedFlowAllRowsMachine : PolyMachine :=
  let lower := rootedIndexedMachine rootedFlowColumnCountMachine rootedNonnegativeEntryMachine
  let upper := rootedIndexedMachine rootedArcCountMachine rootedArcUpperRowMachine
  let capacity := rootedIndexedMachine rootedVertexCountMachine
    (rootedIndexedMachine (composePolyMachines takeFramePayloadMachine rootedArcCountMachine) rootedFlowUpperRowMachine)
  let balance := rootedIndexedMachine rootedVertexCountMachine
    (rootedIndexedMachine (composePolyMachines takeFramePayloadMachine rootedVertexCountMachine)
      (concatenateOutputsMachine (rootedBalanceRowMachine false) (rootedBalanceRowMachine true)))
  let value := rootedIndexedMachine rootedVertexCountMachine rootedValueRowMachine
  concatenateOutputsMachine (concatenateOutputsMachine (concatenateOutputsMachine (concatenateOutputsMachine lower upper) capacity) balance) value

private theorem rooted_flow_all_rows_machine_computes {n m : ℕ} (tail head : Fin m → Fin n) (root : Fin n)
    (demand : ℤ) (enabled : Fin m → Bool) (price : Fin m → ℚ) :
    rootedFlowAllRowsMachine.computes (rootedNetworkWord tail head root demand enabled price)
      ((rootedFlowLP tail head root demand enabled price).2.flatMap encodeListedLPRow) := by
  let net := rootedNetworkWord tail head root demand enabled price
  let emit (row : RootedFlowRow n m) := encodeListedLPRow (rootedListedRow tail head root demand enabled row)
  obtain ⟨hn, hm, _, _, _⟩ := rooted_network_fields_compute tail head root demand enabled price
  have hCol := rooted_flow_column_count_machine_computes tail head root demand enabled price
  have hLower := rooted_indexed_machine_computes hCol (fun i => emit (.nonneg (rootedFlowVariableAt n m i)))
    (fun i => compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _
      (keep_frame_context_machine_computes (unaryNatWord i.val) net)
      (compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes (unaryNatWord i.val) net) hCol))
      (rooted_nonneg_row_machine_computes tail head root demand enabled i))
  have hUpper := rooted_indexed_machine_computes hm (fun a => emit (.arcUpper a))
    (rooted_arc_upper_row_machine_computes tail head root demand enabled price)
  have hCapacity := rooted_indexed_machine_computes hn
    (fun t => (List.finRange m).flatMap (fun a => emit (.flowUpper t a)))
    (fun t => rooted_indexed_machine_computes (compose_poly_machines_computes _ _ _ _ _
      (take_frame_payload_computes (unaryNatWord t.val) net) hm) (fun a => emit (.flowUpper t a))
      (rooted_flow_upper_row_machine_computes tail head root demand enabled price t))
  have hBalance := rooted_indexed_machine_computes hn (fun t => (List.finRange n).flatMap
    (fun v => emit (.balance t v false) ++ emit (.balance t v true)))
    (fun t => rooted_indexed_machine_computes (compose_poly_machines_computes _ _ _ _ _
      (take_frame_payload_computes (unaryNatWord t.val) net) hn)
      (fun v => emit (.balance t v false) ++ emit (.balance t v true))
      (fun v => concatenate_outputs_machine_computes
        (rooted_balance_row_machine_computes tail head root demand enabled price t v false)
        (rooted_balance_row_machine_computes tail head root demand enabled price t v true)))
  have hValue := rooted_indexed_machine_computes hn (fun t => emit (.value t))
    (rooted_value_row_machine_computes tail head root demand enabled price)
  have hAll := concatenate_outputs_machine_computes (concatenate_outputs_machine_computes
    (concatenate_outputs_machine_computes (concatenate_outputs_machine_computes hLower hUpper) hCapacity) hBalance) hValue
  change rootedFlowAllRowsMachine.computes net (((rootedFlowRows n m).map (rootedListedRow tail head root demand enabled)).flatMap
    encodeListedLPRow)
  simpa only [rootedFlowAllRowsMachine, rootedNonnegativeEntryMachine, rootedFlowRows, List.flatMap_map, Function.comp_def,
    List.flatMap_append, List.ofFn_eq_map, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil, emit] using hAll

private def rootedFlowLPEncoder : PolyMachine :=
  concatenateOutputsMachine rootedFlowHeaderMachine (concatenateOutputsMachine rootedFlowObjectiveMachine rootedFlowAllRowsMachine)

private theorem rooted_flow_lp_encoder_computes {n m : ℕ} (tail head : Fin m → Fin n) (root : Fin n)
    (demand : ℤ) (enabled : Fin m → Bool) (price : Fin m → ℚ) :
    rootedFlowLPEncoder.computes (rootedNetworkWord tail head root demand enabled price)
      (listedLPWord (rootedFlowLP tail head root demand enabled price)) := by
  simpa only [rootedFlowLPEncoder, listedLPWord, List.append_assoc] using
    concatenate_outputs_machine_computes (rooted_flow_header_machine_computes tail head root demand enabled price)
      (concatenate_outputs_machine_computes (rooted_flow_objective_machine_computes tail head root demand enabled price)
        (rooted_flow_all_rows_machine_computes tail head root demand enabled price))

private def rootedNetworkMaskMachine : PolyMachine :=
  composePolyMachines (pairOutputMachine rootedArcCountMachine rootedFlowLPEncoder) rootedCutMaskOptimizer

private theorem rooted_network_mask_machine_computes {n m : ℕ} (tail head : Fin m → Fin n) (root : Fin n)
    (demand : ℤ) (enabled : Fin m → Bool) (price : Fin m → ℚ)
    (hf : ∃ p, RootedCutFeasible tail head root demand enabled p) :
    ∃ p : Fin m → ℚ, RootedCutFeasible tail head root demand enabled p ∧ (∀ a, p a = 0 ∨ p a = 1) ∧
      (∀ q, RootedCutFeasible tail head root demand enabled q → (∑ a, price a * p a) ≤ ∑ a, price a * q a) ∧
      rootedNetworkMaskMachine.computes (rootedNetworkWord tail head root demand enabled price)
        (List.ofFn (fun a => decide (0 < p a))) := by
  obtain ⟨_, hm, _, _, _⟩ := rooted_network_fields_compute tail head root demand enabled price
  obtain ⟨p, hp, hIntegral, hOpt, hRun⟩ := rooted_cut_mask_optimizer_computes tail head root demand enabled price hf
  have hEncode := rooted_flow_lp_encoder_computes tail head root demand enabled price
  exact ⟨p, hp, hIntegral, hOpt, compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hm hEncode) hRun⟩

end

end BoundedWeights.ExactLP
