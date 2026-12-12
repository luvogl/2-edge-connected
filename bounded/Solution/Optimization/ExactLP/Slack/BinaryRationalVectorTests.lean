module

public import Solution.Optimization.ExactLP.Slack.EllipsoidMatrixVector
import all Solution.Optimization.ExactLP.Slack.EllipsoidMatrixVector
import Solution.Optimization.ExactLP.Imports

/-! # Negation and zero tests for the encoded cut normals -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def BinaryRationalWord.negated (q : BinaryRationalWord) : BinaryRationalWord :=
  ⟨match q.numerator with
    | [] => []
    | sign :: digits => (!sign) :: digits, q.denominator⟩

private noncomputable def negateBinaryRationalMachine : PolyMachine :=
  pairOutputMachine (composePolyMachines keepFrameContextMachine negateSignedBinaryWordMachine) takeFramePayloadMachine

private theorem negate_binary_rational_machine_computes (q : BinaryRationalWord) (hq : q.valid) :
    q.negated.valid ∧ q.negated.value = -q.value ∧ negateBinaryRationalMachine.computes q.wire q.negated.wire := by
  obtain ⟨sign, digits, hNum⟩ := List.exists_cons_of_ne_nil hq.1
  have hNeg : q.negated.numerator = (!sign) :: digits := by simp only [BinaryRationalWord.negated, hNum]
  have hDen : q.negated.denominator = q.denominator := rfl
  refine ⟨⟨by rw [hNeg]; exact List.cons_ne_nil _ _, hq.2⟩, ?_, ?_⟩
  · simp only [BinaryRationalWord.value, hNeg, hDen, negate_signed_binary_word_value, ← hNum, Int.cast_neg, neg_div]
  · have hRun := keep_frame_context_machine_computes q.numerator q.denominator
    have hResult := negate_signed_binary_word_machine_computes sign digits
    rw [← hNum, ← hNeg] at hResult
    exact pair_output_machine_computes _ _ _ _ _ (compose_poly_machines_computes _ _ _ _ _ hRun hResult)
      (take_frame_payload_computes q.numerator q.denominator)

private noncomputable def binaryRationalZeroMachine : PolyMachine :=
  let input := mapWordMachine (fun b => [b]) []
  let zero := mapWordMachine (fun _ => []) (binaryRationalWordOfRat 0).wire
  let below := composePolyMachines (pairOutputMachine input zero) binaryRationalLessMachine
  let above := composePolyMachines (pairOutputMachine zero input) binaryRationalLessMachine
  composePolyMachines (composePolyMachines (concatenateOutputsMachine below above) complementBinaryWordMachine) allWordMachine

private theorem binary_rational_zero_machine_computes (q : BinaryRationalWord) (hq : q.valid) :
    binaryRationalZeroMachine.computes q.wire [decide (q.value = 0)] := by
  let zero := binaryRationalWordOfRat 0
  have hZero := constant_word_machine_computes q.wire zero.wire
  have hZeroV := binary_rational_word_of_rat_valid 0
  have hValue : zero.value = 0 := binary_rational_word_of_rat_value 0
  have hInput := map_word_machine_computes (fun b => [b]) [] q.wire
  rw [List.flatMap_singleton', List.append_nil] at hInput
  have hBelow := binary_rational_less_machine_computes q zero hq hZeroV
  have hAbove := binary_rational_less_machine_computes zero q hZeroV hq
  rw [hValue] at hBelow hAbove
  have hFlags := concatenate_outputs_machine_computes
    (compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hInput hZero) hBelow)
    (compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hZero hInput) hAbove)
  have hRun := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hFlags
      (complement_binary_word_machine_computes [decide (q.value < 0), decide (0 < q.value)]))
    (all_word_machine_computes [!decide (q.value < 0), !decide (0 < q.value)])
  have hTest : [!decide (q.value < 0), !decide (0 < q.value)].all id = decide (q.value = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_cons, List.all_nil, Bool.and_true, id_eq, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, not_lt]
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => by rw [h]; exact ⟨le_rfl, le_rfl⟩⟩
  rwa [hTest] at hRun

private noncomputable def binaryRationalBatchZeroMachine : PolyMachine :=
  composePolyMachines (batchMachine binaryRationalZeroMachine) allWordMachine

private theorem binary_rational_batch_zero_machine_computes (qs : List BinaryRationalWord)
    (hq : ∀ q ∈ qs, q.valid) :
    binaryRationalBatchZeroMachine.computes (wordBatch (qs.map BinaryRationalWord.wire))
      [decide (∀ q ∈ qs, q.value = 0)] := by
  have hBits := batch_machine_on_entries binaryRationalZeroMachine qs BinaryRationalWord.wire
    (fun q => [decide (q.value = 0)]) (fun q hmem => binary_rational_zero_machine_computes q (hq q hmem))
  have hTest : (qs.flatMap (fun q => [decide (q.value = 0)])).all id = decide (∀ q ∈ qs, q.value = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_flatMap, List.mem_singleton, id_eq, decide_eq_true_eq]
    constructor
    · intro h q hq
      simpa only [decide_eq_true_eq] using h (decide (q.value = 0)) ⟨q, hq, rfl⟩
    · rintro h _ ⟨q, hq, rfl⟩
      exact decide_eq_true (h q hq)
  have hAll := all_word_machine_computes (qs.flatMap (fun q => [decide (q.value = 0)]))
  rw [hTest] at hAll
  exact compose_poly_machines_computes _ _ _ _ _ hBits hAll

private theorem binary_rational_vector_zero_machine_computes {n : ℕ} (qs : Fin n → BinaryRationalWord)
    (hq : ∀ i, (qs i).valid) :
    binaryRationalBatchZeroMachine.computes (binaryRationalVectorWire qs) [decide ((fun i => (qs i).value) = 0)] := by
  have hRun := binary_rational_batch_zero_machine_computes (List.ofFn qs) (by
    intro q hq'
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq'
    exact hq i)
  have hZero : (∀ q ∈ List.ofFn qs, q.value = 0) ↔ (fun i => (qs i).value) = 0 := by
    constructor
    · intro he
      funext i
      exact he (qs i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    · intro he q hq
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
      exact congrFun he i
  have hTest : decide (∀ q ∈ List.ofFn qs, q.value = 0) = decide ((fun i => (qs i).value) = 0) :=
    Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hZero)
  rw [hTest] at hRun
  simpa only [binaryRationalVectorWire, List.map_ofFn, Function.comp_def] using hRun

private noncomputable def binaryRationalOneVectorMachine : PolyMachine :=
  mapWordMachine (fun _ => batchEntryWord (binaryRationalWordOfRat 1).wire) []

private theorem binary_rational_one_vector_machine_computes (n : ℕ) :
    binaryRationalOneVectorMachine.computes (unaryNatWord n)
      (binaryRationalVectorWire (fun _ : Fin n => binaryRationalWordOfRat 1)) := by
  simpa only [binaryRationalOneVectorMachine, binaryRationalVectorWire, wordBatch, List.ofFn_const,
    unaryNatWord, List.flatMap_replicate, List.append_nil] using
    map_word_machine_computes (fun _ => batchEntryWord (binaryRationalWordOfRat 1).wire) [] (unaryNatWord n)

end BoundedWeights.ExactLP
