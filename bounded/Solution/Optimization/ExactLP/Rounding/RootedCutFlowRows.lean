module

public import Solution.Optimization.ExactLP.Rounding.RootedCutDivergenceEncoding
import all Solution.Optimization.ExactLP.Rounding.RootedCutDivergenceEncoding
import all Solution.Optimization.ExactLP.Rounding.RootedCutLP
import all Solution.Optimization.ExactLP.Rounding.RootedCutNetworkEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutSparseEncoding
import all Solution.Optimization.ExactLP.Slack.BinaryWordSubtraction
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.LPCertificate
import all Solution.Optimization.ExactLP.Slack.ResidualQueries
import all Solution.Optimization.ExactLP.Slack.ShorePruning
import Solution.Optimization.ExactLP.Imports

/-! # Conservation and value rows of the rooted-cut LP -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

noncomputable section

private def rootedChooseMachine (flag yes no : PolyMachine) : PolyMachine :=
  composePolyMachines (pairOutputMachine flag (pairOutputMachine yes no)) selectFramedWordMachine

private theorem rooted_choose_machine_computes {flag yes no : PolyMachine} {input left right : Word} {b : Bool}
    (hf : flag.computes input [b]) (hl : yes.computes input left) (hr : no.computes input right) :
    (rootedChooseMachine flag yes no).computes input (if b then left else right) :=
  compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hf (pair_output_machine_computes _ _ _ _ _ hl hr))
    (select_framed_word_machine_computes b left right)

private def rootedDifferentMachine (a b : PolyMachine) : PolyMachine :=
  composePolyMachines (composePolyMachines (pairOutputMachine a b) natEqualityMachine) complementBinaryWordMachine

private theorem rooted_different_machine_computes {a b : PolyMachine} {input : Word} {i j : ℕ}
    (ha : a.computes input (natWord i)) (hb : b.computes input (natWord j)) :
    (rootedDifferentMachine a b).computes input [decide (i ≠ j)] := by
  have hSame := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ ha hb)
    (nat_equality_machine_computes i j)
  have hFlip := complement_binary_word_machine_computes [decide (i = j)]
  simp only [List.map_cons, List.map_nil, decide_not] at hFlip ⊢
  exact compose_poly_machines_computes _ _ _ _ _ hSame hFlip

private def rootedConservationCheckMachine (target vertex root : PolyMachine) : PolyMachine :=
  let flags := concatenateOutputsMachine (rootedDifferentMachine target root)
    (concatenateOutputsMachine (rootedDifferentMachine vertex root) (rootedDifferentMachine vertex target))
  composePolyMachines flags allWordMachine

private theorem rooted_conservation_check_machine_computes {target vertex root : PolyMachine} {input : Word} {t v r : ℕ}
    (ht : target.computes input (natWord t)) (hv : vertex.computes input (natWord v)) (hr : root.computes input (natWord r)) :
    (rootedConservationCheckMachine target vertex root).computes input [decide (t ≠ r ∧ v ≠ r ∧ v ≠ t)] := by
  have hFlags := concatenate_outputs_machine_computes (rooted_different_machine_computes ht hr)
    (concatenate_outputs_machine_computes (rooted_different_machine_computes hv hr) (rooted_different_machine_computes hv ht))
  have hAll := all_word_machine_computes [decide (t ≠ r), decide (v ≠ r), decide (v ≠ t)]
  have hFlag : ([decide (t ≠ r), decide (v ≠ r), decide (v ≠ t)] : Word).all id =
      decide (t ≠ r ∧ v ≠ r ∧ v ≠ t) := by
    by_cases ht : t = r <;> by_cases hv : v = r <;> by_cases hw : v = t <;> simp [ht, hv, hw]
  rw [hFlag] at hAll
  exact compose_poly_machines_computes _ _ _ _ _ hFlags hAll

private def rootedZeroRowMachine : PolyMachine :=
  composePolyMachines (composePolyMachines rootedFlowColumnCountMachine zeroCoefficientsMachine) (addWordPrefixMachine (ratWord 0))

private theorem rooted_zero_row_machine_computes {n m : ℕ} (tail head : Fin m → Fin n)
    (root : Fin n) (demand : ℤ) (enabled : Fin m → Bool) (price : Fin m → ℚ) :
    rootedZeroRowMachine.computes (rootedNetworkWord tail head root demand enabled price)
      (encodeListedLPRow (0, List.replicate ((n + 1) * m) 0)) := by
  have hCoeffs := compose_poly_machines_computes _ _ _ _ _
    (rooted_flow_column_count_machine_computes tail head root demand enabled price)
    (zero_coefficients_machine_computes ((n + 1) * m))
  exact compose_poly_machines_computes _ _ _ _ _ hCoeffs (add_word_prefix_machine_computes (ratWord 0) _)

private def rootedBalanceRowMachine (negative : Bool) : PolyMachine :=
  let v := composePolyMachines keepFrameContextMachine countFlagsMachine
  let rest := takeFramePayloadMachine
  let target := composePolyMachines rest keepFrameContextMachine
  let t := composePolyMachines target countFlagsMachine
  let net := composePolyMachines rest takeFramePayloadMachine
  let root := composePolyMachines net rootedRootRankMachine
  let active := rootedConservationCheckMachine t v root
  let coeffs := composePolyMachines (pairOutputMachine target (pairOutputMachine v net))
    (rootedDivergenceCoefficientsMachine negative)
  let row := composePolyMachines coeffs (addWordPrefixMachine (ratWord 0))
  rootedChooseMachine active row (composePolyMachines net rootedZeroRowMachine)

private theorem rooted_balance_row_machine_computes {n m : ℕ} (tail head : Fin m → Fin n)
    (root : Fin n) (demand : ℤ) (enabled : Fin m → Bool) (price : Fin m → ℚ)
    (t v : Fin n) (negative : Bool) :
    (rootedBalanceRowMachine negative).computes
      (slackContextWord (unaryNatWord v.val)
        (slackContextWord (unaryNatWord t.val) (rootedNetworkWord tail head root demand enabled price)))
      (encodeListedLPRow (rootedListedRow tail head root demand enabled (.balance t v negative))) := by
  let network := rootedNetworkWord tail head root demand enabled price
  let args := slackContextWord (unaryNatWord t.val) network
  let coeff := rootedFlowVector (fun col =>
    if negative then -rootedFlowDivergenceCoeff tail head t v col else rootedFlowDivergenceCoeff tail head t v col)
  let zero := encodeListedLPRow (0, List.replicate ((n + 1) * m) 0)
  obtain ⟨_, _, hRoot, _, _⟩ := rooted_network_fields_compute tail head root demand enabled price
  have hRest := take_frame_payload_computes (unaryNatWord v.val) args
  have hV := compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes (unaryNatWord v.val) args)
    (count_unary_nat_word_machine_computes v.val)
  have hTarget := compose_poly_machines_computes _ _ _ _ _ hRest (keep_frame_context_machine_computes (unaryNatWord t.val) network)
  have hNet := compose_poly_machines_computes _ _ _ _ _ hRest (take_frame_payload_computes (unaryNatWord t.val) network)
  have hT := compose_poly_machines_computes _ _ _ _ _ hTarget (count_unary_nat_word_machine_computes t.val)
  have hCheck := rooted_conservation_check_machine_computes hT hV (compose_poly_machines_computes _ _ _ _ _ hNet hRoot)
  have hDiv := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hTarget (pair_output_machine_computes _ _ _ _ _ hV hNet))
    (rooted_divergence_coefficients_machine_computes tail head root demand enabled price t v negative)
  have hRow := compose_poly_machines_computes _ _ _ _ _ hDiv (add_word_prefix_machine_computes (ratWord 0) (coeff.flatMap ratWord))
  have hZero := compose_poly_machines_computes _ _ _ _ _ hNet (rooted_zero_row_machine_computes tail head root demand enabled price)
  have hSelect := rooted_choose_machine_computes hCheck hRow hZero
  have hWord : (if decide (t.val ≠ root.val ∧ v.val ≠ root.val ∧ v.val ≠ t.val) then ratWord 0 ++ coeff.flatMap ratWord else zero) =
      encodeListedLPRow (rootedListedRow tail head root demand enabled (.balance t v negative)) := by
    by_cases h : t = root ∨ v = root ∨ v = t
    · have hOff : ¬ (t ≠ root ∧ v ≠ root ∧ v ≠ t) := by tauto
      simp [Fin.val_inj, h, hOff, rootedListedRow, rootedFlowRowRhs, rootedFlowRowCoeff, rootedFlowVector, Function.comp_def, zero]
    · have hOn : t ≠ root ∧ v ≠ root ∧ v ≠ t := by tauto
      simp [Fin.val_inj, hOn, rootedListedRow, rootedFlowRowRhs, rootedFlowRowCoeff, coeff,
        encodeListedLPRow, rootedFlowVector, Function.comp_def]
  rw [hWord] at hSelect
  exact hSelect

private def rootedValueRowMachine : PolyMachine :=
  let target := keepFrameContextMachine
  let t := composePolyMachines target countFlagsMachine
  let net := takeFramePayloadMachine
  let root := composePolyMachines net rootedRootRankMachine
  let active := rootedDifferentMachine t root
  let coeffs := composePolyMachines (pairOutputMachine target (pairOutputMachine root net)) (rootedDivergenceCoefficientsMachine false)
  let row := concatenateOutputsMachine (composePolyMachines net rootedDemandMachine) coeffs
  rootedChooseMachine active row (composePolyMachines net rootedZeroRowMachine)

private theorem rooted_value_row_machine_computes {n m : ℕ} (tail head : Fin m → Fin n)
    (root : Fin n) (demand : ℤ) (enabled : Fin m → Bool) (price : Fin m → ℚ) (t : Fin n) :
    rootedValueRowMachine.computes
      (slackContextWord (unaryNatWord t.val) (rootedNetworkWord tail head root demand enabled price))
      (encodeListedLPRow (rootedListedRow tail head root demand enabled (.value t))) := by
  let network := rootedNetworkWord tail head root demand enabled price
  let coeff := rootedFlowVector (rootedFlowDivergenceCoeff tail head t root)
  let zero := encodeListedLPRow (0, List.replicate ((n + 1) * m) 0)
  obtain ⟨_, _, hRoot, hDemand, _⟩ := rooted_network_fields_compute tail head root demand enabled price
  have hTarget := keep_frame_context_machine_computes (unaryNatWord t.val) network
  have hNet := take_frame_payload_computes (unaryNatWord t.val) network
  have hT := compose_poly_machines_computes _ _ _ _ _ hTarget (count_unary_nat_word_machine_computes t.val)
  have hRank := compose_poly_machines_computes _ _ _ _ _ hNet hRoot
  have hDiv := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hTarget (pair_output_machine_computes _ _ _ _ _ hRank hNet))
    (rooted_divergence_coefficients_machine_computes tail head root demand enabled price t root false)
  have hRow := concatenate_outputs_machine_computes (compose_poly_machines_computes _ _ _ _ _ hNet hDemand) hDiv
  have hZero := compose_poly_machines_computes _ _ _ _ _ hNet (rooted_zero_row_machine_computes tail head root demand enabled price)
  have hSelect := rooted_choose_machine_computes (rooted_different_machine_computes hT hRank) hRow hZero
  simp only [Bool.false_eq_true, ite_false] at hSelect
  have hWord : (if decide (t.val ≠ root.val) then ratWord demand ++ coeff.flatMap ratWord else zero) =
      encodeListedLPRow (rootedListedRow tail head root demand enabled (.value t)) := by
    by_cases h : t = root <;>
      simp [Fin.val_inj, h, rootedListedRow, rootedFlowRowRhs, rootedFlowRowCoeff, rootedFlowVector, Function.comp_def,
        coeff, zero, encodeListedLPRow]
  change (rootedChooseMachine _ _ _).computes _ (if decide (t.val ≠ root.val) then ratWord demand ++ coeff.flatMap ratWord else zero) at hSelect
  rw [hWord] at hSelect
  exact hSelect

end

end BoundedWeights.ExactLP
