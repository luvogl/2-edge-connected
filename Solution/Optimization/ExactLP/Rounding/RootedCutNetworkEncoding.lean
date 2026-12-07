module

public import Solution.Optimization.ExactLP.Rounding.RootedCutLP
public import Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Rounding.RootedCutLP
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Slack.ResidualQueries
import Solution.Optimization.ExactLP.Imports

/-! # Binary input for a weighted rooted network -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

noncomputable section

private def rootedArcWord {n m : ℕ} (tail head : Fin m → Fin n) (enabled : Fin m → Bool)
    (price : Fin m → ℚ) (a : Fin m) : Word :=
  slackContextWord (natWord (tail a).val)
    (slackContextWord (natWord (head a).val) (slackContextWord [enabled a] (ratWord (price a))))

private def rootedArcWords {n m : ℕ} (tail head : Fin m → Fin n) (enabled : Fin m → Bool)
    (price : Fin m → ℚ) : List Word :=
  List.ofFn (rootedArcWord tail head enabled price)

private def rootedNetworkWord {n m : ℕ} (tail head : Fin m → Fin n) (root : Fin n)
    (demand : ℤ) (enabled : Fin m → Bool) (price : Fin m → ℚ) : Word :=
  slackContextWord (slackContextWord (unaryNatWord n) (unaryNatWord m))
    (slackContextWord (slackContextWord (natWord root.val) (ratWord demand))
      (wordBatch (rootedArcWords tail head enabled price)))

private def rootedListedRow {n m : ℕ} (tail head : Fin m → Fin n) (root : Fin n)
    (demand : ℤ) (enabled : Fin m → Bool) (row : RootedFlowRow n m) : ℚ × List ℚ :=
  (rootedFlowRowRhs root demand enabled row, rootedFlowVector (rootedFlowRowCoeff tail head root row))

private def rootedVertexCountMachine : PolyMachine := composePolyMachines keepFrameContextMachine keepFrameContextMachine

private def rootedArcCountMachine : PolyMachine := composePolyMachines keepFrameContextMachine takeFramePayloadMachine

private def rootedNetworkParametersMachine : PolyMachine := composePolyMachines takeFramePayloadMachine keepFrameContextMachine

private def rootedArcTableMachine : PolyMachine := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine

private def rootedRootRankMachine : PolyMachine := composePolyMachines rootedNetworkParametersMachine keepFrameContextMachine

private def rootedDemandMachine : PolyMachine := composePolyMachines rootedNetworkParametersMachine takeFramePayloadMachine

private def rootedFlowColumnCountMachine : PolyMachine :=
  unaryProductMachine rootedArcCountMachine (unarySumMachine rootedVertexCountMachine (mapWordMachine (fun _ => []) [true]))

private theorem rooted_network_fields_compute {n m : ℕ} (tail head : Fin m → Fin n) (root : Fin n)
    (demand : ℤ) (enabled : Fin m → Bool) (price : Fin m → ℚ) :
    let input := rootedNetworkWord tail head root demand enabled price
    rootedVertexCountMachine.computes input (unaryNatWord n) ∧
    rootedArcCountMachine.computes input (unaryNatWord m) ∧
    rootedRootRankMachine.computes input (natWord root.val) ∧
    rootedDemandMachine.computes input (ratWord demand) ∧
    rootedArcTableMachine.computes input (wordBatch (rootedArcWords tail head enabled price)) := by
  let dims := slackContextWord (unaryNatWord n) (unaryNatWord m)
  let params := slackContextWord (natWord root.val) (ratWord (demand : ℚ))
  let arcs := wordBatch (rootedArcWords tail head enabled price)
  have hSizes := keep_frame_context_machine_computes dims (slackContextWord params arcs)
  have hData := take_frame_payload_computes dims (slackContextWord params arcs)
  have hParams := compose_poly_machines_computes _ _ _ _ _ hData (keep_frame_context_machine_computes params arcs)
  exact ⟨compose_poly_machines_computes _ _ _ _ _ hSizes (keep_frame_context_machine_computes _ _),
    compose_poly_machines_computes _ _ _ _ _ hSizes (take_frame_payload_computes _ _),
    compose_poly_machines_computes _ _ _ _ _ hParams (keep_frame_context_machine_computes _ _),
    compose_poly_machines_computes _ _ _ _ _ hParams (take_frame_payload_computes _ _),
    compose_poly_machines_computes _ _ _ _ _ hData (take_frame_payload_computes params arcs)⟩

private theorem rooted_flow_column_count_machine_computes {n m : ℕ} (tail head : Fin m → Fin n) (root : Fin n)
    (demand : ℤ) (enabled : Fin m → Bool) (price : Fin m → ℚ) :
    rootedFlowColumnCountMachine.computes (rootedNetworkWord tail head root demand enabled price) (unaryNatWord ((n + 1) * m)) := by
  obtain ⟨hn, hm, _, _, _⟩ := rooted_network_fields_compute tail head root demand enabled price
  simpa only [rootedFlowColumnCountMachine, unaryNatWord, List.replicate_succ, List.replicate_zero, Nat.mul_comm m] using
    unary_product_machine_computes hm
    (unary_sum_machine_computes hn (constant_word_machine_computes _ (unaryNatWord 1)))

private theorem rooted_arc_at_computes {n m : ℕ} (tail head : Fin m → Fin n) (enabled : Fin m → Bool)
    (price : Fin m → ℚ) (a : Fin m) :
    unaryWordBatchAtMachine.computes
      (slackContextWord (unaryNatWord a.val) (wordBatch (rootedArcWords tail head enabled price)))
      (rootedArcWord tail head enabled price a) := by
  have hi : a.val < (rootedArcWords tail head enabled price).length := by
    simpa only [rootedArcWords, List.length_ofFn] using a.isLt
  simpa only [rootedArcWords, List.getElem_ofFn, Fin.eta] using
    unary_word_batch_at_machine_computes (rootedArcWords tail head enabled price) a.val hi

private theorem rooted_flow_rank {n m : ℕ} (g : Fin (n + 1)) (a : Fin m) :
    ((rootedFlowVariableAt n m).symm (g, a)).val = a.val + m * g.val := rfl

private theorem rooted_flow_group_vector {n m : ℕ} (g : Fin (n + 1)) (f : Fin m → ℚ) :
    rootedFlowVector (fun key : RootedFlowVariable n m => if key.1 = g then f key.2 else 0) =
      List.replicate (m * g.val) 0 ++ (List.ofFn f ++ List.replicate (m * (n - g.val)) 0) := by
  let left := List.replicate (m * g.val) (0 : ℚ)
  let middle := List.ofFn f
  let right := List.replicate (m * (n - g.val)) (0 : ℚ)
  change rootedFlowVector _ = left ++ (middle ++ right)
  have hLeft : left.length = m * g.val := List.length_replicate
  have hMiddle : middle.length = m := List.length_ofFn
  apply List.ext_getElem
  · simp only [rootedFlowVector, List.length_ofFn, List.length_append, hLeft, hMiddle, right, List.length_replicate]
    have h : g.val + (1 + (n - g.val)) = n + 1 := by omega
    calc
      (n + 1) * m = m * (g.val + (1 + (n - g.val))) := by rw [h, Nat.mul_comm]
      _ = _ := by simp only [Nat.mul_add, Nat.mul_one]
  · intro i hi hj
    let index : Fin ((n + 1) * m) := ⟨i, by simpa only [rootedFlowVector, List.length_ofFn] using hi⟩
    let key := rootedFlowVariableAt n m index
    have hRank : i = key.2.val + m * key.1.val := by
      have hb := rooted_flow_rank key.1 key.2
      change ((rootedFlowVariableAt n m).symm key).val = _ at hb
      rwa [show (rootedFlowVariableAt n m).symm key = index from Equiv.symm_apply_apply _ _] at hb
    simp only [rootedFlowVector, List.getElem_ofFn, Function.comp_apply]
    change (if key.1 = g then f key.2 else 0) = _
    rcases lt_trichotomy key.1.val g.val with ht | ht | ht
    · have hb := Nat.mul_le_mul_left m (Nat.succ_le_of_lt ht)
      rw [Nat.mul_succ] at hb
      have hlt : i < left.length := by have := key.2.isLt; omega
      rw [List.getElem_append_left hlt]
      have hne : key.1 ≠ g := fun he => ht.ne (congrArg Fin.val he)
      simp [left, hne]
    · have he : key.1 = g := Fin.ext ht
      have hOffset : m * key.1.val = m * g.val := congrArg (m * ·) ht
      have hb : i - left.length = key.2.val := by omega
      rw [List.getElem_append_right (by omega : left.length ≤ i),
        List.getElem_append_left (by rw [hb, hMiddle]; exact key.2.isLt)]
      simp only [he, ite_true, middle, List.getElem_ofFn]
      exact congrArg f (Fin.ext hb.symm)
    · have hb := Nat.mul_le_mul_left m (Nat.succ_le_of_lt ht)
      rw [Nat.mul_succ] at hb
      have hlt : middle.length ≤ i - left.length := by omega
      rw [List.getElem_append_right (by omega : left.length ≤ i), List.getElem_append_right hlt]
      have hne : key.1 ≠ g := fun he => ht.ne (congrArg Fin.val he).symm
      simp [right, hne]

private def rootedIndexedMachine (count entry : PolyMachine) : PolyMachine :=
  composePolyMachines (pairOutputMachine count (mapWordMachine (fun b => [b]) [])) (unaryIndexedBatchMachine entry)

private theorem rooted_indexed_machine_computes {count entry : PolyMachine} {input : Word} {n : ℕ}
    (hc : count.computes input (unaryNatWord n)) (output : Fin n → Word)
    (hEntry : ∀ i, entry.computes (slackContextWord (unaryNatWord i.val) input) (output i)) :
    (rootedIndexedMachine count entry).computes input ((List.finRange n).flatMap output) := by
  have hCopy := map_word_machine_computes (fun b => [b]) [] input
  rw [List.flatMap_singleton', List.append_nil] at hCopy
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hc hCopy)
    (unary_indexed_batch_machine_computes entry n input output hEntry)

end

end BoundedWeights.ExactLP
