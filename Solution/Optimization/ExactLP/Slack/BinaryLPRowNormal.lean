module

public import Solution.Optimization.ExactLP.Slack.BinaryLPRowSelection
public import Solution.Optimization.ExactLP.Slack.BinaryRationalVectorTests
import all Solution.Optimization.ExactLP.Slack.BinaryLPRowSelection
import all Solution.Optimization.ExactLP.Slack.BinaryRationalVectorTests
import Solution.Optimization.ExactLP.Imports

/-! # Dense normals for the selected box or listed constraint -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def binaryLPBoxNormal {n : ℕ} (axis : Fin n) (upper : Bool) (i : Fin n) : BinaryRationalWord :=
  binaryRationalWordOfRat (if i = axis then (if upper then 1 else -1) else 0)

private noncomputable def binaryLPBoxNormalEntryMachine : PolyMachine :=
  let index := composePolyMachines keepFrameContextMachine countFlagsMachine
  let address := takeFramePayloadMachine
  let axis := composePolyMachines address dropHeadMachine
  let upper := composePolyMachines address headBitMachine
  let yes := mapWordMachine (fun _ => []) (binaryRationalWordOfRat 1).wire
  let no := mapWordMachine (fun _ => []) (binaryRationalWordOfRat (-1)).wire
  let direction := composePolyMachines (pairOutputMachine upper (pairOutputMachine yes no)) selectFramedWordMachine
  let zero := mapWordMachine (fun _ => []) (binaryRationalWordOfRat 0).wire
  let equal := composePolyMachines (pairOutputMachine index axis) natEqualityMachine
  let coefficient := composePolyMachines (pairOutputMachine equal (pairOutputMachine direction zero)) selectFramedWordMachine
  composePolyMachines coefficient batchEntryMachine

private theorem binary_lp_box_normal_entry_machine_computes {n : ℕ} (axis i : Fin n) (upper : Bool) :
    binaryLPBoxNormalEntryMachine.computes (slackContextWord (unaryNatWord i.val) (upper :: natWord axis.val))
      (batchEntryWord (binaryLPBoxNormal axis upper i).wire) := by
  let address := upper :: natWord axis.val
  let input := slackContextWord (unaryNatWord i.val) address
  have hIndex := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (unaryNatWord i.val) address) (count_unary_nat_word_machine_computes i.val)
  have hAddress := take_frame_payload_computes (unaryNatWord i.val) address
  have hAxis := compose_poly_machines_computes _ _ _ _ _ hAddress (drop_head_machine_computes address)
  have hUpper := compose_poly_machines_computes _ _ _ _ _ hAddress (head_bit_machine_computes upper (natWord axis.val))
  have hEq := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hIndex hAxis)
    (nat_equality_machine_computes i.val axis.val)
  have hEquiv : decide (i.val = axis.val) = decide (i = axis) :=
    Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, Fin.val_inj])
  rw [hEquiv] at hEq
  have hPick := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hUpper
    (pair_output_machine_computes _ _ _ _ _ (constant_word_machine_computes input (binaryRationalWordOfRat 1).wire)
      (constant_word_machine_computes input (binaryRationalWordOfRat (-1)).wire)))
    (select_framed_word_machine_computes upper (binaryRationalWordOfRat 1).wire (binaryRationalWordOfRat (-1)).wire)
  have hDirection : (if upper then (binaryRationalWordOfRat 1).wire else (binaryRationalWordOfRat (-1)).wire) =
      (binaryRationalWordOfRat (if upper then 1 else -1)).wire := by cases upper <;> rfl
  rw [hDirection] at hPick
  have hSelect := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hEq
    (pair_output_machine_computes _ _ _ _ _ hPick (constant_word_machine_computes input (binaryRationalWordOfRat 0).wire)))
    (select_framed_word_machine_computes (decide (i = axis))
      (binaryRationalWordOfRat (if upper then 1 else -1)).wire (binaryRationalWordOfRat 0).wire)
  have hWire : (if decide (i = axis) then (binaryRationalWordOfRat (if upper then 1 else -1)).wire
        else (binaryRationalWordOfRat 0).wire) = (binaryLPBoxNormal axis upper i).wire := by
    by_cases h : i = axis <;> simp only [h, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false, binaryLPBoxNormal]
  rw [hWire] at hSelect
  exact compose_poly_machines_computes _ _ _ _ _ hSelect (batch_entry_machine_computes (binaryLPBoxNormal axis upper i).wire)

private theorem binary_lp_box_normal_machine_computes {n : ℕ} (axis : Fin n) (upper : Bool) :
    (unaryIndexedBatchMachine binaryLPBoxNormalEntryMachine).computes (slackContextWord (unaryNatWord n) (upper :: natWord axis.val))
      (binaryRationalVectorWire (binaryLPBoxNormal axis upper)) := by
  have h := unary_indexed_batch_machine_computes binaryLPBoxNormalEntryMachine n (upper :: natWord axis.val)
    (fun i => batchEntryWord (binaryLPBoxNormal axis upper i).wire) (fun i => binary_lp_box_normal_entry_machine_computes axis i upper)
  simpa only [binaryRationalVectorWire, List.ofFn_eq_map, wordBatch, List.flatMap_map] using h

private theorem binary_lp_box_normal_value {n : ℕ} (axis : Fin n) (upper : Bool) :
    (fun i => (binaryLPBoxNormal axis upper i).value) = Pi.single axis (if upper then 1 else -1) := by
  funext i
  simp only [binaryLPBoxNormal, binary_rational_word_of_rat_value, Pi.single_apply]

private noncomputable def binaryLPQueryNormalEntryMachine : PolyMachine :=
  composePolyMachines (composePolyMachines keepFrameContextMachine negateBinaryRationalMachine) batchEntryMachine

private noncomputable def binaryLPQueryNormalMachine : PolyMachine :=
  composePolyMachines (composePolyMachines takeFramePayloadMachine takeFramePayloadMachine)
    (batchMachine binaryLPQueryNormalEntryMachine)

/-- The lower-bound row is tested with its listed coefficients. The cut
normal points in the opposite direction. -/
private theorem binary_lp_query_normal_machine_computes (query : BinaryRationalRowQuery) (h : query.valid) :
    binaryLPQueryNormalMachine.computes query.wire
      (wordBatch ((query.coordinates.map fun p => p.1.negated).map BinaryRationalWord.wire)) := by
  let terms := wordBatch (query.coordinates.map binaryRationalPairWire)
  have hTerms := compose_poly_machines_computes _ _ _ _ _
    (take_frame_payload_computes query.tolerance.wire (slackContextWord query.rhs.wire terms))
    (take_frame_payload_computes query.rhs.wire terms)
  have hBatch := batch_machine_on_entries binaryLPQueryNormalEntryMachine query.coordinates binaryRationalPairWire
    (fun p => batchEntryWord p.1.negated.wire) (fun p hp =>
      compose_poly_machines_computes _ _ _ _ _
        (compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes p.1.wire p.2.wire)
          (negate_binary_rational_machine_computes p.1 (h.2.2 p hp).1).2.2) (batch_entry_machine_computes p.1.negated.wire))
  have hWire : query.coordinates.flatMap (fun p => batchEntryWord p.1.negated.wire) =
      wordBatch ((query.coordinates.map fun p => p.1.negated).map BinaryRationalWord.wire) := by
    simp only [wordBatch, List.map_map, List.flatMap_map, Function.comp_def]
  rw [hWire] at hBatch
  exact compose_poly_machines_computes _ _ _ _ _ hTerms hBatch

private def binaryLPListedNormal (lp : ListedRationalLP) (hr : ListedLPRectangular lp) (row : Fin lp.2.length)
    (j : Fin lp.1.length) : BinaryRationalWord :=
  (binaryRationalWordOfRat (listedLPCoefficients lp hr row j)).negated

private theorem binary_lp_listed_normal_value (lp : ListedRationalLP) (hr : ListedLPRectangular lp) (row : Fin lp.2.length) :
    (fun j => (binaryLPListedNormal lp hr row j).value) = -listedLPCoefficients lp hr row := by
  funext j
  rw [binaryLPListedNormal, (negate_binary_rational_machine_computes _ (binary_rational_word_of_rat_valid _)).2.1,
    binary_rational_word_of_rat_value, Pi.neg_apply]

end BoundedWeights.ExactLP
