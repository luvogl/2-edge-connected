module

public import Solution.Optimization.ExactLP.Rounding.RootedCutNetworkEncoding
public import Solution.Optimization.ExactLP.Separation.PairCutSparseEncoding
import all Solution.Optimization.ExactLP.Rounding.RootedCutNetworkEncoding
import all Solution.Optimization.ExactLP.Rounding.RootedCutLP
import all Solution.Optimization.ExactLP.Separation.PairCutSparseEncoding
import all Solution.Optimization.ExactLP.Slack.BoxedLPCapacityRows
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Slack.LPCertificate
import all Solution.Optimization.ExactLP.Slack.ResidualQueries
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionRows
import Solution.Optimization.ExactLP.Imports

/-! # Box and capacity rows of the rooted-cut LP -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

noncomputable section

private def rootedSparseRowMachine : PolyMachine :=
  concatenateOutputsMachine keepFrameContextMachine (composePolyMachines takeFramePayloadMachine differenceCoefficientsMachine)

private theorem rooted_sparse_row_machine_computes (rhs : ℚ) (width pos neg : ℕ) :
    rootedSparseRowMachine.computes (slackContextWord (ratWord rhs) (differenceFieldsWord width pos neg))
      (encodeListedLPRow (rhs, differenceCoefficients width pos neg)) :=
  concatenate_outputs_machine_computes (keep_frame_context_machine_computes _ _)
    (compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes _ _)
      (difference_coefficients_machine_computes width pos neg))

private theorem rooted_flow_address_eq_unit {n m : ℕ} (i : Fin ((n + 1) * m)) (key : RootedFlowVariable n m) :
    addressCoefficient i.val ((rootedFlowVariableAt n m).symm key).val = rootedFlowUnit key (rootedFlowVariableAt n m i) := by
  have he : i = (rootedFlowVariableAt n m).symm key ↔ rootedFlowVariableAt n m i = key := by
    constructor
    · intro h
      rw [h, Equiv.apply_symm_apply]
    · intro h
      exact (Equiv.eq_symm_apply _).mpr h
  simp only [addressCoefficient, rootedFlowUnit, Fin.val_inj, he]

private theorem rooted_flow_sparse_coefficients {n m : ℕ} (pos neg : Option (RootedFlowVariable n m)) :
    let width := (n + 1) * m
    let rank (key : Option (RootedFlowVariable n m)) := key.elim width fun k => ((rootedFlowVariableAt n m).symm k).val
    differenceCoefficients width (rank pos) (rank neg) =
      rootedFlowVector (fun col => pos.elim 0 (fun key => rootedFlowUnit key col) -
        neg.elim 0 (fun key => rootedFlowUnit key col)) := by
  let width := (n + 1) * m
  let rank (key : Option (RootedFlowVariable n m)) := key.elim width fun k => ((rootedFlowVariableAt n m).symm k).val
  change differenceCoefficients width (rank pos) (rank neg) = _
  simp only [differenceCoefficients, rootedFlowVector, List.ofFn_inj, Function.comp_def]
  funext i
  have hAddr (k : Option (RootedFlowVariable n m)) :
      addressCoefficient i.val (rank k) = k.elim 0 (fun key => rootedFlowUnit key (rootedFlowVariableAt n m i)) := by
    cases k with
    | none => simp [rank, addressCoefficient, Nat.ne_of_lt i.isLt]
    | some k => exact rooted_flow_address_eq_unit i k
  rw [hAddr, hAddr]

private def rootedNonnegRowMachine : PolyMachine :=
  let width := takeFramePayloadMachine
  let absent := composePolyMachines width countFlagsMachine
  let col := composePolyMachines keepFrameContextMachine countFlagsMachine
  let fields := pairOutputMachine width (pairOutputMachine absent col)
  composePolyMachines (pairOutputMachine (mapWordMachine (fun _ => []) (ratWord 0)) fields) rootedSparseRowMachine

private theorem rooted_nonneg_row_machine_computes {n m : ℕ} (tail head : Fin m → Fin n) (root : Fin n)
    (demand : ℤ) (enabled : Fin m → Bool) (i : Fin ((n + 1) * m)) :
    rootedNonnegRowMachine.computes (slackContextWord (unaryNatWord i.val) (unaryNatWord ((n + 1) * m)))
      (encodeListedLPRow (rootedListedRow tail head root demand enabled (.nonneg (rootedFlowVariableAt n m i)))) := by
  let width := (n + 1) * m
  let ticks := unaryNatWord width
  let input := slackContextWord (unaryNatWord i.val) ticks
  have hWidth := take_frame_payload_computes (unaryNatWord i.val) ticks
  have hAbsent := compose_poly_machines_computes _ _ _ _ _ hWidth (count_unary_nat_word_machine_computes width)
  have hCol := compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes (unaryNatWord i.val) ticks)
    (count_unary_nat_word_machine_computes i.val)
  have hFields := pair_output_machine_computes _ _ _ _ _ hWidth (pair_output_machine_computes _ _ _ _ _ hAbsent hCol)
  have hRow := rooted_sparse_row_machine_computes 0 width i.val width
  have hCoeff := rooted_flow_sparse_coefficients (some (rootedFlowVariableAt n m i)) none
  simp only [Option.elim_some, Option.elim_none, Equiv.symm_apply_apply, sub_zero] at hCoeff
  rw [hCoeff] at hRow
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (constant_word_machine_computes input (ratWord 0)) hFields) hRow

private def rootedArcUpperRowMachine : PolyMachine :=
  let label := keepFrameContextMachine
  let network := takeFramePayloadMachine
  let width := composePolyMachines network rootedFlowColumnCountMachine
  let absent := composePolyMachines width countFlagsMachine
  let rank := composePolyMachines label countFlagsMachine
  let arcs := composePolyMachines network rootedArcTableMachine
  let record := composePolyMachines (pairOutputMachine label arcs) unaryWordBatchAtMachine
  let flag := composePolyMachines
    (composePolyMachines (composePolyMachines record takeFramePayloadMachine) takeFramePayloadMachine) keepFrameContextMachine
  let rhs := composePolyMachines flag (directionIndicatorMachine (-1))
  let fields := pairOutputMachine width (pairOutputMachine rank absent)
  composePolyMachines (pairOutputMachine rhs fields) rootedSparseRowMachine

private theorem rooted_arc_upper_row_machine_computes {n m : ℕ} (tail head : Fin m → Fin n) (root : Fin n)
    (demand : ℤ) (enabled : Fin m → Bool) (price : Fin m → ℚ) (a : Fin m) :
    rootedArcUpperRowMachine.computes (slackContextWord (unaryNatWord a.val) (rootedNetworkWord tail head root demand enabled price))
      (encodeListedLPRow (rootedListedRow tail head root demand enabled (.arcUpper a))) := by
  let network := rootedNetworkWord tail head root demand enabled price
  let ticks := unaryNatWord a.val
  let width := (n + 1) * m
  let rhs := if enabled a then (-1 : ℚ) else 0
  obtain ⟨_, _, _, _, hArcs⟩ := rooted_network_fields_compute tail head root demand enabled price
  have hNet := take_frame_payload_computes ticks network
  have hLabel := keep_frame_context_machine_computes ticks network
  have hWidth := compose_poly_machines_computes _ _ _ _ _ hNet
    (rooted_flow_column_count_machine_computes tail head root demand enabled price)
  have hRank := compose_poly_machines_computes _ _ _ _ _ hLabel (count_unary_nat_word_machine_computes a.val)
  have hAbsent := compose_poly_machines_computes _ _ _ _ _ hWidth (count_unary_nat_word_machine_computes width)
  have hFields := pair_output_machine_computes _ _ _ _ _ hWidth (pair_output_machine_computes _ _ _ _ _ hRank hAbsent)
  have hRecord := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hLabel (compose_poly_machines_computes _ _ _ _ _ hNet hArcs))
    (rooted_arc_at_computes tail head enabled price a)
  let payload := slackContextWord [enabled a] (ratWord (price a))
  have hHead := compose_poly_machines_computes _ _ _ _ _ hRecord
    (take_frame_payload_computes (natWord (tail a).val) (slackContextWord (natWord (head a).val) payload))
  have hPayload := compose_poly_machines_computes _ _ _ _ _ hHead (take_frame_payload_computes (natWord (head a).val) payload)
  have hFlag := compose_poly_machines_computes _ _ _ _ _ hPayload (keep_frame_context_machine_computes [enabled a] (ratWord (price a)))
  have hRhs := compose_poly_machines_computes _ _ _ _ _ hFlag (direction_indicator_machine_computes (-1) (enabled a))
  have hRow := rooted_sparse_row_machine_computes rhs width width a.val
  have hCoeff := rooted_flow_sparse_coefficients (n := n) none (some (0, a))
  simp only [Option.elim_some, Option.elim_none, rooted_flow_rank, Fin.val_zero, Nat.mul_zero, Nat.add_zero, zero_sub] at hCoeff
  rw [hCoeff] at hRow
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hRhs hFields) hRow

private def rootedFlowUpperRowMachine : PolyMachine :=
  let label := keepFrameContextMachine
  let args := takeFramePayloadMachine
  let network := composePolyMachines args takeFramePayloadMachine
  let target := composePolyMachines args keepFrameContextMachine
  let count := composePolyMachines network rootedArcCountMachine
  let one := mapWordMachine (fun _ => []) (unaryNatWord 1)
  let offset := unaryProductMachine count (unarySumMachine target one)
  let first := composePolyMachines label countFlagsMachine
  let next := composePolyMachines (unarySumMachine label offset) countFlagsMachine
  let width := composePolyMachines network rootedFlowColumnCountMachine
  let fields := pairOutputMachine width (pairOutputMachine next first)
  composePolyMachines (pairOutputMachine (mapWordMachine (fun _ => []) (ratWord 0)) fields) rootedSparseRowMachine

private theorem rooted_flow_upper_row_machine_computes {n m : ℕ} (tail head : Fin m → Fin n) (root : Fin n)
    (demand : ℤ) (enabled : Fin m → Bool) (price : Fin m → ℚ) (t : Fin n) (a : Fin m) :
    rootedFlowUpperRowMachine.computes (slackContextWord (unaryNatWord a.val)
      (slackContextWord (unaryNatWord t.val) (rootedNetworkWord tail head root demand enabled price)))
      (encodeListedLPRow (rootedListedRow tail head root demand enabled (.flowUpper t a))) := by
  let network := rootedNetworkWord tail head root demand enabled price
  let args := slackContextWord (unaryNatWord t.val) network
  let input := slackContextWord (unaryNatWord a.val) args
  let width := (n + 1) * m
  obtain ⟨_, hArcs, _, _, _⟩ := rooted_network_fields_compute tail head root demand enabled price
  have hLabel := keep_frame_context_machine_computes (unaryNatWord a.val) args
  have hArgs := take_frame_payload_computes (unaryNatWord a.val) args
  have hTarget := compose_poly_machines_computes _ _ _ _ _ hArgs (keep_frame_context_machine_computes (unaryNatWord t.val) network)
  have hNet := compose_poly_machines_computes _ _ _ _ _ hArgs (take_frame_payload_computes (unaryNatWord t.val) network)
  have hOffset := unary_product_machine_computes (compose_poly_machines_computes _ _ _ _ _ hNet hArcs)
    (unary_sum_machine_computes hTarget (constant_word_machine_computes input (unaryNatWord 1)))
  have hFirst := compose_poly_machines_computes _ _ _ _ _ hLabel (count_unary_nat_word_machine_computes a.val)
  have hNext := compose_poly_machines_computes _ _ _ _ _ (unary_sum_machine_computes hLabel hOffset)
    (count_unary_nat_word_machine_computes (a.val + m * (t.val + 1)))
  have hWidth := compose_poly_machines_computes _ _ _ _ _ hNet
    (rooted_flow_column_count_machine_computes tail head root demand enabled price)
  have hFields := pair_output_machine_computes _ _ _ _ _ hWidth (pair_output_machine_computes _ _ _ _ _ hNext hFirst)
  have hRow := rooted_sparse_row_machine_computes 0 width a.val (a.val + m * (t.val + 1))
  have hCoeff := rooted_flow_sparse_coefficients (some (0, a)) (some (t.succ, a))
  simp only [Option.elim_some, rooted_flow_rank, Fin.val_zero, Nat.mul_zero, Nat.add_zero, Fin.val_succ] at hCoeff
  rw [hCoeff] at hRow
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (constant_word_machine_computes input (ratWord 0)) hFields) hRow

end

end BoundedWeights.ExactLP
