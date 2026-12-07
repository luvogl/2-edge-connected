module

public import Solution.Optimization.ExactLP.Slack.BinaryLPRowNormal
import all Solution.Optimization.ExactLP.Slack.BinaryLPRowNormal
import Solution.Optimization.ExactLP.Imports

/-! # Classifying the selected row and providing a nonzero wire normal -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def absentLPRowQuery : BinaryRationalRowQuery :=
  ⟨binaryRationalWordOfRat 0, binaryRationalWordOfRat 0, []⟩

private def absentLPRowWord : Word :=
  slackContextWord [false] absentLPRowQuery.wire

private noncomputable def binaryLPRowNormalCandidateMachine : PolyMachine :=
  let count := keepFrameContextMachine
  let record := takeFramePayloadMachine
  let label := composePolyMachines record keepFrameContextMachine
  let isBox := composePolyMachines label headBitMachine
  let tail := composePolyMachines label dropHeadMachine
  let defaultAddress := mapWordMachine (fun _ => []) (true :: natWord 0)
  let address := composePolyMachines (pairOutputMachine isBox (pairOutputMachine tail defaultAddress)) selectFramedWordMachine
  let box := composePolyMachines (pairOutputMachine count address) (unaryIndexedBatchMachine binaryLPBoxNormalEntryMachine)
  let query := composePolyMachines record takeFramePayloadMachine
  let listed := composePolyMachines query binaryLPQueryNormalMachine
  composePolyMachines (pairOutputMachine isBox (pairOutputMachine box listed)) selectFramedWordMachine

set_option maxHeartbeats 800000 in
private theorem binary_lp_row_normal_candidate_machine_computes {n : ℕ} (axis : Fin n) (upper isBox : Bool)
    (tail : Word) (query : BinaryRationalRowQuery) (hQuery : query.valid)
    (hAddress : (if isBox then tail else true :: natWord 0) = upper :: natWord axis.val) :
    binaryLPRowNormalCandidateMachine.computes
      (slackContextWord (unaryNatWord n) (slackContextWord (isBox :: tail) query.wire))
      (if isBox then binaryRationalVectorWire (binaryLPBoxNormal axis upper)
       else wordBatch ((query.coordinates.map fun p => p.1.negated).map BinaryRationalWord.wire)) := by
  let label := isBox :: tail
  let record := slackContextWord label query.wire
  let input := slackContextWord (unaryNatWord n) record
  have hCount := keep_frame_context_machine_computes (unaryNatWord n) record
  have hRecord := take_frame_payload_computes (unaryNatWord n) record
  have hLabel := compose_poly_machines_computes _ _ _ _ _ hRecord (keep_frame_context_machine_computes label query.wire)
  have hBox := compose_poly_machines_computes _ _ _ _ _ hLabel (head_bit_machine_computes isBox tail)
  have hTail := compose_poly_machines_computes _ _ _ _ _ hLabel (drop_head_machine_computes label)
  have hDefault := constant_word_machine_computes input (true :: natWord 0)
  have hChoose := select_framed_word_machine_computes isBox tail (true :: natWord 0)
  rw [hAddress] at hChoose
  have hAddr := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hBox (pair_output_machine_computes _ _ _ _ _ hTail hDefault)) hChoose
  have hUnit := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hCount hAddr)
    (binary_lp_box_normal_machine_computes axis upper)
  have hQueryBytes := compose_poly_machines_computes _ _ _ _ _ hRecord (take_frame_payload_computes label query.wire)
  have hListed := compose_poly_machines_computes _ _ _ _ _ hQueryBytes (binary_lp_query_normal_machine_computes query hQuery)
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hBox (pair_output_machine_computes _ _ _ _ _ hUnit hListed))
    (select_framed_word_machine_computes isBox (binaryRationalVectorWire (binaryLPBoxNormal axis upper))
      (wordBatch ((query.coordinates.map fun p => p.1.negated).map BinaryRationalWord.wire)))

private noncomputable def binaryLPSelectedNormalCandidateMachine : PolyMachine :=
  let selected := takeFramePayloadMachine
  let found := composePolyMachines selected headBitMachine
  let body := composePolyMachines selected dropHeadMachine
  let blank := mapWordMachine (fun _ => []) absentLPRowWord
  let record := composePolyMachines (pairOutputMachine found (pairOutputMachine body blank)) selectFramedWordMachine
  let candidate := composePolyMachines (pairOutputMachine keepFrameContextMachine record) binaryLPRowNormalCandidateMachine
  pairOutputMachine keepFrameContextMachine (pairOutputMachine found candidate)

private theorem binary_lp_selected_normal_candidate_machine_computes (n : ℕ) (found : Bool) (body candidate : Word)
    (hCandidate : binaryLPRowNormalCandidateMachine.computes
      (slackContextWord (unaryNatWord n) (if found then body else absentLPRowWord)) candidate) :
    binaryLPSelectedNormalCandidateMachine.computes (slackContextWord (unaryNatWord n) (found :: body))
      (slackContextWord (unaryNatWord n) (slackContextWord [found] candidate)) := by
  let input := slackContextWord (unaryNatWord n) (found :: body)
  have hCount := keep_frame_context_machine_computes (unaryNatWord n) (found :: body)
  have hSelected := take_frame_payload_computes (unaryNatWord n) (found :: body)
  have hFound := compose_poly_machines_computes _ _ _ _ _ hSelected (head_bit_machine_computes found body)
  have hBody := compose_poly_machines_computes _ _ _ _ _ hSelected (drop_head_machine_computes (found :: body))
  have hRecord := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hFound
      (pair_output_machine_computes _ _ _ _ _ hBody (constant_word_machine_computes input absentLPRowWord)))
    (select_framed_word_machine_computes found body absentLPRowWord)
  have hRun := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hCount hRecord) hCandidate
  exact pair_output_machine_computes _ _ _ _ _ hCount (pair_output_machine_computes _ _ _ _ _ hFound hRun)

private noncomputable def binaryLPClassifyNormalMachine : PolyMachine :=
  let payload := takeFramePayloadMachine
  let candidate := composePolyMachines payload takeFramePayloadMachine
  let zero := composePolyMachines candidate binaryRationalBatchZeroMachine
  let hasCut := composePolyMachines zero complementBinaryWordMachine
  let inside := composePolyMachines (composePolyMachines payload keepFrameContextMachine) complementBinaryWordMachine
  let fallback := composePolyMachines keepFrameContextMachine binaryRationalOneVectorMachine
  let normal := composePolyMachines (pairOutputMachine zero (pairOutputMachine fallback candidate)) selectFramedWordMachine
  pairOutputMachine (concatenateOutputsMachine hasCut inside) normal

/-- The unused normal in a terminal case is a valid nonzero vector. This
allows the cut computation to be composed with an ordinary word selector. -/
private theorem binary_lp_classify_normal_machine_computes (n : ℕ) (found isZero : Bool) (candidate : Word)
    (hZero : binaryRationalBatchZeroMachine.computes candidate [isZero]) :
    binaryLPClassifyNormalMachine.computes (slackContextWord (unaryNatWord n) (slackContextWord [found] candidate))
      (slackContextWord [!isZero, !found]
        (if isZero then binaryRationalVectorWire (fun _ : Fin n => binaryRationalWordOfRat 1) else candidate)) := by
  let payload := slackContextWord [found] candidate
  let fallback := binaryRationalVectorWire (fun _ : Fin n => binaryRationalWordOfRat 1)
  have hCount := keep_frame_context_machine_computes (unaryNatWord n) payload
  have hPayload := take_frame_payload_computes (unaryNatWord n) payload
  have hCandidate := compose_poly_machines_computes _ _ _ _ _ hPayload (take_frame_payload_computes [found] candidate)
  have hFound := compose_poly_machines_computes _ _ _ _ _ hPayload (keep_frame_context_machine_computes [found] candidate)
  have hIsZero := compose_poly_machines_computes _ _ _ _ _ hCandidate hZero
  have hCut := compose_poly_machines_computes _ _ _ _ _ hIsZero (complement_binary_word_machine_computes [isZero])
  have hInside := compose_poly_machines_computes _ _ _ _ _ hFound (complement_binary_word_machine_computes [found])
  have hFallback := compose_poly_machines_computes _ _ _ _ _ hCount (binary_rational_one_vector_machine_computes n)
  have hNormal := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hIsZero (pair_output_machine_computes _ _ _ _ _ hFallback hCandidate))
    (select_framed_word_machine_computes isZero fallback candidate)
  exact pair_output_machine_computes _ _ _ _ _ (concatenate_outputs_machine_computes hCut hInside) hNormal

private def binaryLPRegionIsCut {n : ℕ} : LPRegionQuery n → Bool
  | .inside | .empty => false
  | .cut _ => true

private def binaryLPRegionAnswer {n : ℕ} : LPRegionQuery n → Bool
  | .inside => true
  | .empty | .cut _ => false

private def binaryLPRegionFlags {n : ℕ} (query : LPRegionQuery n) : Word :=
  [binaryLPRegionIsCut query, binaryLPRegionAnswer query]

private def binaryLPRegionNormalValue {n : ℕ} (query : LPRegionQuery n) (normal : Fin n → BinaryRationalWord) : Prop :=
  match query with
  | .inside | .empty => True
  | .cut g => (fun i => (normal i).value) = g

private noncomputable def binaryLPSelectedNormalMachine : PolyMachine :=
  composePolyMachines binaryLPSelectedNormalCandidateMachine binaryLPClassifyNormalMachine

private def queryFromExplicitRowRef {n m : ℕ} (coeff : Matrix (Fin m) (Fin n) ℚ) :
    Option (BinaryLPRowRef n m) → LPRegionQuery n
  | none => .inside
  | some (.box axis upper) => .cut (Pi.single axis (if upper then 1 else -1))
  | some (.listed row) => if coeff row = 0 then .empty else .cut (-coeff row)

/-- Interpret the selected box or listed constraint with the recorded
coefficients. The row checks may use different bounds and tolerances. -/
private theorem binary_explicit_selected_normal_machine_computes {n m : ℕ}
    (hn : 0 < n) (coeff : Matrix (Fin m) (Fin n) ℚ) (x : Fin n → BinaryRationalWord)
    (rowQuery : BinaryLPRowRef n m → BinaryRationalRowQuery) (hValid : ∀ ref, (rowQuery ref).valid)
    (hListed : ∀ row, (rowQuery (.listed row)).coordinates =
      List.ofFn (fun j => (binaryRationalWordOfRat (coeff row j), x j)))
    (selected : Option (BinaryLPRowRef n m)) :
    let query := queryFromExplicitRowRef coeff selected
    ∃ normal : Fin n → BinaryRationalWord, (∀ i, (normal i).valid) ∧
      (fun i => (normal i).value) ≠ 0 ∧ binaryLPRegionNormalValue query normal ∧
      binaryLPSelectedNormalMachine.computes
        (slackContextWord (unaryNatWord n) (firstMatchingWord (fun ref => slackContextWord ref.label (rowQuery ref).wire) selected))
        (slackContextWord (binaryLPRegionFlags query) (binaryRationalVectorWire normal)) := by
  let zeroAxis : Fin n := ⟨0, hn⟩
  let fallback := fun _ : Fin n => binaryRationalWordOfRat 1
  have hFallback : ∀ i, (fallback i).valid := fun _ => binary_rational_word_of_rat_valid 1
  have hFallbackNonzero : (fun i => (fallback i).value) ≠ 0 := by
    intro h
    have h0 : (fallback zeroAxis).value = 0 := congrFun h zeroAxis
    change (binaryRationalWordOfRat 1).value = 0 at h0
    rw [binary_rational_word_of_rat_value] at h0
    norm_num at h0
  cases selected with
  | none =>
    have hDummy : absentLPRowQuery.valid :=
      ⟨binary_rational_word_of_rat_valid 0, binary_rational_word_of_rat_valid 0, by simp [absentLPRowQuery]⟩
    have hCandidate := binary_lp_row_normal_candidate_machine_computes zeroAxis true false [] absentLPRowQuery hDummy rfl
    have hChosen := binary_lp_selected_normal_candidate_machine_computes n false [] [] hCandidate
    have hZero := binary_rational_batch_zero_machine_computes [] (by simp)
    have hClassify := binary_lp_classify_normal_machine_computes n false true [] hZero
    exact ⟨fallback, hFallback, hFallbackNonzero, trivial, compose_poly_machines_computes _ _ _ _ _ hChosen hClassify⟩
  | some ref =>
    let body := slackContextWord ref.label (rowQuery ref).wire
    have hQuery := hValid ref
    cases ref with
    | box axis upper =>
      let v := binaryLPBoxNormal axis upper
      let query := rowQuery (.box axis upper)
      have hv : ∀ i, (v i).valid := fun _ => binary_rational_word_of_rat_valid _
      have hV := binary_lp_box_normal_value axis upper
      have hNonzero : (fun i => (v i).value) ≠ 0 := by
        intro h
        have he : (v axis).value = (0 : ℚ) := congrFun h axis
        simp only [v, binaryLPBoxNormal, ite_true, binary_rational_word_of_rat_value] at he
        cases upper <;> norm_num at he
      have hCandidate := binary_lp_row_normal_candidate_machine_computes axis upper true
        (upper :: natWord axis.val) query hQuery rfl
      have hChosen := binary_lp_selected_normal_candidate_machine_computes n true body (binaryRationalVectorWire v) hCandidate
      have hZero := binary_rational_vector_zero_machine_computes v hv
      rw [decide_eq_false hNonzero] at hZero
      have hClassify := binary_lp_classify_normal_machine_computes n true false (binaryRationalVectorWire v) hZero
      exact ⟨v, hv, hNonzero, hV, compose_poly_machines_computes _ _ _ _ _ hChosen hClassify⟩
    | listed row =>
      let v (j : Fin n) := (binaryRationalWordOfRat (coeff row j)).negated
      let query := rowQuery (.listed row)
      have hv : ∀ i, (v i).valid := fun _ => (negate_binary_rational_machine_computes _ (binary_rational_word_of_rat_valid _)).1
      have hV : (fun j => (v j).value) = -coeff row := by
        funext j
        dsimp only [v, Pi.neg_apply]
        rw [(negate_binary_rational_machine_computes _ (binary_rational_word_of_rat_valid _)).2.1,
          binary_rational_word_of_rat_value]
      have hCandidate := binary_lp_row_normal_candidate_machine_computes zeroAxis true false
        (natWord row.val) query hQuery rfl
      have hWire : wordBatch ((query.coordinates.map fun p => p.1.negated).map BinaryRationalWord.wire) =
          binaryRationalVectorWire v := by
        simp only [query, hListed, List.map_ofFn, Function.comp_def, binaryRationalVectorWire, v]
      have hSelected := binary_lp_selected_normal_candidate_machine_computes n true body (binaryRationalVectorWire v) (by
        rw [← hWire]
        exact hCandidate)
      have hZero := binary_rational_vector_zero_machine_computes v hv
      by_cases he : coeff row = 0
      · have hEq : (fun i => (v i).value) = 0 := by rw [hV, he, neg_zero]
        rw [decide_eq_true hEq] at hZero
        have hClassify := binary_lp_classify_normal_machine_computes n true true (binaryRationalVectorWire v) hZero
        refine ⟨fallback, hFallback, hFallbackNonzero, ?_⟩
        simpa only [queryFromExplicitRowRef, ite_eq_left he, binaryLPRegionNormalValue, binaryLPRegionFlags, binaryLPRegionIsCut,
          binaryLPRegionAnswer, fallback, ite_true, Bool.not_true, true_and, binaryLPSelectedNormalMachine,
          firstMatchingWord, body] using
          compose_poly_machines_computes _ _ _ _ _ hSelected hClassify
      · have hNe : (fun i => (v i).value) ≠ 0 := by
          rw [hV]
          exact neg_ne_zero.mpr he
        rw [decide_eq_false hNe] at hZero
        have hClassify := binary_lp_classify_normal_machine_computes n true false (binaryRationalVectorWire v) hZero
        refine ⟨v, hv, hNe, ?_, ?_⟩
        · simpa only [queryFromExplicitRowRef, ite_eq_right he, binaryLPRegionNormalValue] using hV
        · simpa only [queryFromExplicitRowRef, ite_eq_right he, binaryLPRegionFlags, binaryLPRegionIsCut, binaryLPRegionAnswer,
            Bool.false_eq_true, ite_false, Bool.not_false, Bool.not_true, binaryLPSelectedNormalMachine,
            firstMatchingWord, body] using
            compose_poly_machines_computes _ _ _ _ _ hSelected hClassify

private theorem binary_lp_selected_normal_machine_computes (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (hn : 0 < lp.1.length) (x : Fin lp.1.length → BinaryRationalWord) (hx : ∀ j, (x j).valid)
    (selected : Option (BinaryLPRowRef lp.1.length lp.2.length)) :
    let query := queryFromBinaryLPRowRef lp hr selected
    ∃ normal : Fin lp.1.length → BinaryRationalWord, (∀ i, (normal i).valid) ∧
      (fun i => (normal i).value) ≠ 0 ∧ binaryLPRegionNormalValue query normal ∧
      binaryLPSelectedNormalMachine.computes
        (slackContextWord (unaryNatWord lp.1.length) (firstMatchingWord (binaryLPRowWire lp hr x) selected))
        (slackContextWord (binaryLPRegionFlags query) (binaryRationalVectorWire normal)) := by
  have hDecision : queryFromBinaryLPRowRef lp hr selected = queryFromExplicitRowRef (listedLPCoefficients lp hr) selected := by
    cases selected with
    | none => rfl
    | some ref => cases ref <;> rfl
  dsimp only
  rw [hDecision]
  exact binary_explicit_selected_normal_machine_computes hn (listedLPCoefficients lp hr) x
    (binaryLPRowQuery lp hr x) (binary_lp_row_query_valid lp hr x hx) (fun _ => rfl) selected

end BoundedWeights.ExactLP
