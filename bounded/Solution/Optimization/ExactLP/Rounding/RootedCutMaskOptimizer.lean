module

public import Solution.Optimization.ExactLP.Rounding.RootedCutIntegralOptimizer
import all Solution.Optimization.ExactLP.Flow.DirectedCuts
import all Solution.Optimization.ExactLP.Rounding.RootedCutFlows
import all Solution.Optimization.ExactLP.Rounding.RootedCutLP
import all Solution.Optimization.ExactLP.Rounding.RootedCutIntegralOptimizer
import all Solution.Optimization.ExactLP.Slack.BinaryLPAssignment
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.ObjectiveCoordinateEncoding
import Solution.Optimization.ExactLP.Imports

/-! # Extracting the integral arc set from the flow LP optimum -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

noncomputable section

private def positiveRationalBitMachine : PolyMachine :=
  composePolyMachines (addWordPrefixMachine (ratWord 0)) rationalLessMachine

private theorem positive_rational_bit_machine_computes (q : ℚ) :
    positiveRationalBitMachine.computes (ratWord q) [decide (0 < q)] :=
  compose_poly_machines_computes _ _ _ _ _ (add_word_prefix_machine_computes (ratWord 0) (ratWord q))
    (rational_less_machine_computes 0 q)

private def rootedCutMaskOptimizer : PolyMachine :=
  let optimum := composePolyMachines takeFramePayloadMachine binaryBoundedLPOptimizer
  composePolyMachines (pairOutputMachine keepFrameContextMachine optimum) (mapRationalPrefixMachine positiveRationalBitMachine)

private theorem rooted_flow_capacity_prefix {n m : ℕ} (p : Fin m → ℚ) (f : Fin n → Fin m → ℚ) :
    (rootedFlowVector (rootedFlowAssignment p f)).take m = List.ofFn p := by
  let values := rootedFlowVector (rootedFlowAssignment p f)
  have hLen : m ≤ values.length := by
    simp only [values, rootedFlowVector, List.length_ofFn, Nat.add_mul, Nat.one_mul]
    omega
  change values.take m = List.ofFn p
  apply List.ext_getElem
  · exact (List.length_take_of_le hLen).trans List.length_ofFn.symm
  · intro i hi hj
    let a : Fin m := ⟨i, by simpa only [List.length_ofFn] using hj⟩
    have hi' : i < values.length := a.isLt.trans_le hLen
    have hAt := rooted_flow_capacity_at p f a
    change assignmentAt values i = p a at hAt
    rw [assignment_at_getElem values i hi'] at hAt
    simpa only [List.getElem_take, List.getElem_ofFn, a] using hAt

/-- Given the encoded bounded LP, output exactly its optimal rooted arc mask
in arc order, discarding every auxiliary flow coordinate. -/
private theorem rooted_cut_mask_optimizer_computes {n m : ℕ} (tail head : Fin m → Fin n) (root : Fin n)
    (demand : ℤ) (enabled : Fin m → Bool) (price : Fin m → ℚ)
    (hf : ∃ p, RootedCutFeasible tail head root demand enabled p) :
    let lp := rootedFlowLP tail head root demand enabled price
    ∃ p : Fin m → ℚ, RootedCutFeasible tail head root demand enabled p ∧ (∀ a, p a = 0 ∨ p a = 1) ∧
      (∀ q, RootedCutFeasible tail head root demand enabled q → (∑ a, price a * p a) ≤ ∑ a, price a * q a) ∧
      rootedCutMaskOptimizer.computes (slackContextWord (unaryNatWord m) (listedLPWord lp))
        (List.ofFn (fun a => decide (0 < p a))) := by
  let lp := rootedFlowLP tail head root demand enabled price
  obtain ⟨p, f, hp, hBinary, hMin, hOpt⟩ := rooted_flow_optimizer_computes tail head root demand enabled price hf
  let values := rootedFlowVector (rootedFlowAssignment p f)
  let rest := values.drop m
  have hSplit : List.ofFn p ++ rest = values := by
    rw [← rooted_flow_capacity_prefix p f]
    exact List.take_append_drop m values
  have hMap := map_rational_prefix_machine_computes positiveRationalBitMachine (fun q => [decide (0 < q)])
    positive_rational_bit_machine_computes (List.ofFn p) rest
  rw [hSplit, List.length_ofFn, ← List.map_eq_flatMap, List.map_ofFn] at hMap
  have hOpt' := compose_poly_machines_computes _ _ _ _ _
    (take_frame_payload_computes (unaryNatWord m) (listedLPWord lp)) hOpt
  exact ⟨p, hp, hBinary, hMin, compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (keep_frame_context_machine_computes (unaryNatWord m) (listedLPWord lp)) hOpt')
    hMap⟩

end

end BoundedWeights.ExactLP
