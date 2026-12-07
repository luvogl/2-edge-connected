module

public import Solution.Optimization.ExactLP.Rounding.RootedCutNetworkEncoding
public import Solution.Optimization.ExactLP.Separation.PairCutSparseEncoding
import all Solution.Optimization.ExactLP.Rounding.RootedCutLP
import all Solution.Optimization.ExactLP.Rounding.RootedCutNetworkEncoding
import all Solution.Optimization.ExactLP.Separation.CutCrossingEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutSparseEncoding
import all Solution.Optimization.ExactLP.Slack.BoxedLPCapacityRows
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Slack.ResidualQueries
import all Solution.Optimization.ExactLP.TerminalCover.TerminalMatchingCapacityEncoding
import Solution.Optimization.ExactLP.Imports

/-! # Divergence coefficients for one rooted flow commodity -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

noncomputable section

private def rootedArcDivergenceValue {n m : ℕ} (tail head : Fin m → Fin n)
    (v : Fin n) (negative : Bool) (a : Fin m) : ℚ :=
  if negative then addressCoefficient v.val (head a).val - addressCoefficient v.val (tail a).val
  else addressCoefficient v.val (tail a).val - addressCoefficient v.val (head a).val

private def rootedArcDivergenceMachine (negative : Bool) : PolyMachine :=
  let record := takeFramePayloadMachine
  let tail := composePolyMachines record keepFrameContextMachine
  let head := composePolyMachines (composePolyMachines record takeFramePayloadMachine) keepFrameContextMachine
  let endpoints := if negative then pairOutputMachine tail head else pairOutputMachine head tail
  composePolyMachines (pairOutputMachine endpoints keepFrameContextMachine) arcUpperCoefficientMachine

private theorem rooted_arc_divergence_machine_computes {n m : ℕ} (tail head : Fin m → Fin n) (enabled : Fin m → Bool)
    (price : Fin m → ℚ) (v : Fin n) (negative : Bool) (a : Fin m) :
    (rootedArcDivergenceMachine negative).computes
      (slackContextWord (natWord v.val) (rootedArcWord tail head enabled price a))
      (ratWord (rootedArcDivergenceValue tail head v negative a)) := by
  let record := rootedArcWord tail head enabled price a
  let vWord := natWord v.val
  let tailWord := natWord (tail a).val
  let headWord := natWord (head a).val
  let payload := slackContextWord [enabled a] (ratWord (price a))
  have hRecord := take_frame_payload_computes vWord record
  have hV := keep_frame_context_machine_computes vWord record
  have hTail := compose_poly_machines_computes _ _ _ _ _ hRecord (keep_frame_context_machine_computes tailWord
    (slackContextWord headWord payload))
  have hHead := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hRecord (take_frame_payload_computes tailWord (slackContextWord headWord payload)))
    (keep_frame_context_machine_computes headWord payload)
  cases negative with
  | false =>
    exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _
      (pair_output_machine_computes _ _ _ _ _ hHead hTail) hV)
      (arc_upper_coefficient_machine_computes (head a).val (tail a).val v.val)
  | true =>
    exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _
      (pair_output_machine_computes _ _ _ _ _ hTail hHead) hV)
      (arc_upper_coefficient_machine_computes (tail a).val (head a).val v.val)

private def rootedDivergenceBlockMachine (negative : Bool) : PolyMachine :=
  composePolyMachines frameBatchWithContextMachine (batchMachine (rootedArcDivergenceMachine negative))

private theorem rooted_divergence_block_machine_computes {n m : ℕ} (tail head : Fin m → Fin n) (enabled : Fin m → Bool)
    (price : Fin m → ℚ) (v : Fin n) (negative : Bool) :
    (rootedDivergenceBlockMachine negative).computes
      (slackContextWord (natWord v.val) (wordBatch (rootedArcWords tail head enabled price)))
      ((List.ofFn (rootedArcDivergenceValue tail head v negative)).flatMap ratWord) := by
  have hJobs := frame_batch_with_context_machine_computes (natWord v.val) (rootedArcWords tail head enabled price)
  simp only [rootedArcWords, List.ofFn_eq_map, List.map_map, Function.comp_def] at hJobs
  have hBatch := batch_machine_on_entries (rootedArcDivergenceMachine negative) (List.finRange m)
    (fun a => slackContextWord (natWord v.val) (rootedArcWord tail head enabled price a))
    (fun a => ratWord (rootedArcDivergenceValue tail head v negative a))
    (fun a _ => rooted_arc_divergence_machine_computes tail head enabled price v negative a)
  simpa only [rootedDivergenceBlockMachine, rootedArcWords, List.ofFn_eq_map, List.flatMap_map, Function.comp_def] using
    compose_poly_machines_computes _ _ _ _ _ hJobs hBatch

private def rootedDivergenceCoefficientsMachine (negative : Bool) : PolyMachine :=
  let target := keepFrameContextMachine
  let params := takeFramePayloadMachine
  let vertex := composePolyMachines params keepFrameContextMachine
  let network := composePolyMachines params takeFramePayloadMachine
  let count := composePolyMachines network rootedArcCountMachine
  let total := composePolyMachines network rootedFlowColumnCountMachine
  let table := composePolyMachines network rootedArcTableMachine
  let one := mapWordMachine (fun _ => []) (unaryNatWord 1)
  let before := unaryProductMachine count (unarySumMachine target one)
  let after := composePolyMachines (pairOutputMachine total (unarySumMachine before count)) unaryPairSubtractMachine
  let block := composePolyMachines (pairOutputMachine vertex table) (rootedDivergenceBlockMachine negative)
  concatenateOutputsMachine (composePolyMachines before zeroCoefficientsMachine)
    (concatenateOutputsMachine block (composePolyMachines after zeroCoefficientsMachine))

private theorem rooted_divergence_vector {n m : ℕ} (tail head : Fin m → Fin n) (t v : Fin n) (negative : Bool) :
    rootedFlowVector (fun col =>
      if negative then -rootedFlowDivergenceCoeff tail head t v col else rootedFlowDivergenceCoeff tail head t v col) =
      List.replicate (m * (t.val + 1)) 0 ++ (List.ofFn (rootedArcDivergenceValue tail head v negative) ++
        List.replicate (m * (n - (t.val + 1))) 0) := by
  have hGroup := rooted_flow_group_vector t.succ (rootedArcDivergenceValue tail head v negative)
  simp only [Fin.val_succ] at hGroup
  rw [← hGroup]
  congr 1
  funext col
  by_cases h : col.1 = t.succ <;> cases negative <;>
    simp [rootedFlowDivergenceCoeff, rootedArcDivergenceValue, addressCoefficient, Fin.val_inj, h, neg_sub]

private theorem rooted_divergence_coefficients_machine_computes {n m : ℕ} (tail head : Fin m → Fin n)
    (root : Fin n) (demand : ℤ) (enabled : Fin m → Bool) (price : Fin m → ℚ) (t v : Fin n) (negative : Bool) :
    (rootedDivergenceCoefficientsMachine negative).computes
      (slackContextWord (unaryNatWord t.val)
        (slackContextWord (natWord v.val) (rootedNetworkWord tail head root demand enabled price)))
      ((rootedFlowVector (fun col =>
        if negative then -rootedFlowDivergenceCoeff tail head t v col else rootedFlowDivergenceCoeff tail head t v col)).flatMap ratWord) := by
  let network := rootedNetworkWord tail head root demand enabled price
  let params := slackContextWord (natWord v.val) network
  let ticks := unaryNatWord t.val
  let input := slackContextWord ticks params
  let before := m * (t.val + 1)
  let after := m * (n - (t.val + 1))
  obtain ⟨_, hm, _, _, hTable⟩ := rooted_network_fields_compute tail head root demand enabled price
  have hTarget := keep_frame_context_machine_computes ticks params
  have hParams := take_frame_payload_computes ticks params
  have hNet := compose_poly_machines_computes _ _ _ _ _ hParams (take_frame_payload_computes (natWord v.val) network)
  have hCount := compose_poly_machines_computes _ _ _ _ _ hNet hm
  have hSize := compose_poly_machines_computes _ _ _ _ _ hNet
    (rooted_flow_column_count_machine_computes tail head root demand enabled price)
  have hBefore := unary_product_machine_computes hCount
    (unary_sum_machine_computes hTarget (constant_word_machine_computes input (unaryNatWord 1)))
  have hAfter := unary_pair_subtract_machine_computes ((n + 1) * m) (before + m)
  have hAfterLen : (n + 1) * m - (before + m) = after := by
    change (n + 1) * m - (m * (t.val + 1) + m) = m * (n - (t.val + 1))
    rw [Nat.mul_comm (n + 1) m, show m * (t.val + 1) + m = m * ((t.val + 1) + 1) by simp only [Nat.mul_add, Nat.mul_one],
      ← Nat.mul_sub]
    congr 1
    omega
  rw [hAfterLen] at hAfter
  have hSuffix := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hSize (unary_sum_machine_computes hBefore hCount)) hAfter
  have hBlock := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hParams (keep_frame_context_machine_computes (natWord v.val) network))
    (compose_poly_machines_computes _ _ _ _ _ hNet hTable))
    (rooted_divergence_block_machine_computes tail head enabled price v negative)
  rw [rooted_divergence_vector, List.flatMap_append, List.flatMap_append]
  exact concatenate_outputs_machine_computes
    (compose_poly_machines_computes _ _ _ _ _ hBefore (zero_coefficients_machine_computes before))
    (concatenate_outputs_machine_computes hBlock
      (compose_poly_machines_computes _ _ _ _ _ hSuffix (zero_coefficients_machine_computes after)))

end

end BoundedWeights.ExactLP
