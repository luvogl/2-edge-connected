module

public import Solution.Optimization.ExactLP.Machines.BinaryArithmetic
public import Solution.Optimization.ExactLP.Slack.ResidualIncidence
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Machines.BinaryArithmetic
import all Solution.Optimization.ExactLP.Slack.ResidualIncidence

/-! # Residual comparisons and indexed LP operand lookup -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset
open Function Turing

private def residualComparisonOperands {E : Type*} (capacity flow : E → ℚ) (arc : E × Bool) : ℚ × ℚ :=
  if arc.2 then (0, flow arc.1) else (flow arc.1, capacity arc.1)

private theorem residual_comparison_operands_correct {E : Type*} (capacity flow : E → ℚ) (arc : E × Bool) :
    decide ((residualComparisonOperands capacity flow arc).1 < (residualComparisonOperands capacity flow arc).2) =
      residualPositive capacity flow arc := by
  obtain ⟨edge, backward⟩ := arc
  cases backward <;> rfl

private def residualComparisonQuery {n : ℕ} {E : Type*} (tail head : E → Fin n)
    (capacity flow : E → ℚ) (arc : E × Bool) : Word :=
  let args := residualComparisonOperands capacity flow arc
  slackContextWord (natWord (residualTail tail head arc).val) (ratWord args.1 ++ ratWord args.2)

private noncomputable def residualComparisonEntryMachine : PolyMachine :=
  composePolyMachines (composePolyMachines (framePolyMachine rationalLessMachine true) swapFrameMachine) batchEntryMachine

private theorem residual_comparison_entry_machine_computes {n : ℕ} {E : Type*} (tail head : E → Fin n)
    (capacity flow : E → ℚ) (arc : E × Bool) :
    residualComparisonEntryMachine.computes (residualComparisonQuery tail head capacity flow arc)
      (batchEntryWord (binaryEndpointQueryWord (residualPositive capacity flow arc) (residualTail tail head arc).val)) := by
  let args := residualComparisonOperands capacity flow arc
  let index := natWord (residualTail tail head arc).val
  let active := residualPositive capacity flow arc
  have hLess := rational_less_machine_computes args.1 args.2
  rw [show decide (args.1 < args.2) = active from residual_comparison_operands_correct capacity flow arc] at hLess
  have hTest := frame_machine_maps_payload rationalLessMachine index _ _ hLess
  have hSwap := swap_frame_machine_computes index [active]
  have hOut : slackContextWord [active] index = binaryEndpointQueryWord active (residualTail tail head arc).val := by
    simp only [slackContextWord, binaryEndpointQueryWord, batchEntryWord, List.append_assoc, List.cons_append, index]
  rw [hOut] at hSwap
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hTest hSwap) (batch_entry_machine_computes _)

private def residualComparisonPacket {n : ℕ} {E : Type*} (arcs : List (E × Bool)) (tail head : E → Fin n)
    (capacity flow : E → ℚ) (sizing : Word) : Word :=
  slackContextWord sizing
    (slackContextWord (wordBatch (arcs.map (residualComparisonQuery tail head capacity flow)))
      (endpointQueriesWord (residualHeadQueries arcs tail head)))

private noncomputable def residualComparisonPacketMachine : PolyMachine :=
  framePolyMachine (mapFrameContextMachine (batchMachine residualComparisonEntryMachine)) true

/-- Compute every residual flag from the encoded rational operands while
preserving vertex indices, the reachability seed, and arc order. -/
private theorem residual_comparison_packet_machine_computes {n : ℕ} {E : Type*} (arcs : List (E × Bool))
    (tail head : E → Fin n) (capacity flow : E → ℚ) (sizing : Word) :
    residualComparisonPacketMachine.computes (residualComparisonPacket arcs tail head capacity flow sizing)
      (residualIndexPacket arcs tail head capacity flow sizing) := by
  let test := residualComparisonQuery tail head capacity flow
  let result (arc : E × Bool) := batchEntryWord
    (binaryEndpointQueryWord (residualPositive capacity flow arc) (residualTail tail head arc).val)
  let heads := endpointQueriesWord (residualHeadQueries arcs tail head)
  have hBatch := batch_machine_on_entries residualComparisonEntryMachine arcs test result
    (fun arc _ => residual_comparison_entry_machine_computes tail head capacity flow arc)
  have hOut : arcs.flatMap result = endpointQueriesWord (residualTailQueries arcs tail head capacity flow) := by
    simp only [endpointQueriesWord, residualTailQueries, List.map_map, wordBatch, List.flatMap_map, Function.comp_def, result]
  rw [hOut] at hBatch
  exact frame_machine_maps_payload _ sizing _ _ (map_frame_context_computes _ _ heads _ hBatch)

private def slackLPFlowComparisonPacket (G : Instance) (x : Point G) (X : SlackFlowColumn G → ℚ)
    (z s : Fin G.n) : Word :=
  residualComparisonPacket (slackResidualArcOrder G) (slackNetworkTail G s) (slackNetworkHead G z)
    (splitSlackNetworkCapacity G x (fun v => X (.inl (v, false))) (fun v => X (.inl (v, true))) s)
    (fun a => X (.inr ((z, s), a))) (vertexMask {z})

private def slackFlowComparisonBatchWord (G : Instance) (x : Point G) (Z : Shore G) (X : SlackFlowColumn G → ℚ) : Word :=
  wordBatch ((slackFlowShorePairs Z).map (fun p => slackLPFlowComparisonPacket G x X p.1 p.2))

private noncomputable def slackFlowComparisonBatchMachine : PolyMachine :=
  batchMachine (composePolyMachines residualComparisonPacketMachine batchEntryMachine)

private theorem slack_flow_comparison_batch_machine_computes (G : Instance) (x : Point G) (Z : Shore G)
    (X : SlackFlowColumn G → ℚ) :
    slackFlowComparisonBatchMachine.computes (slackFlowComparisonBatchWord G x Z X) (slackFlowIndexBatchWord G x Z X) := by
  let input (p : Fin G.n × Fin G.n) := slackLPFlowComparisonPacket G x X p.1 p.2
  let output (p : Fin G.n × Fin G.n) := batchEntryWord (slackLPFlowIndexPacket G x X p.1 p.2)
  let m := composePolyMachines residualComparisonPacketMachine batchEntryMachine
  have h := batch_machine_on_entries m (slackFlowShorePairs Z) input output (fun p _ =>
    compose_poly_machines_computes _ _ _ _ _
      (residual_comparison_packet_machine_computes (slackResidualArcOrder G)
        (slackNetworkTail G p.2) (slackNetworkHead G p.1) _ _ (vertexMask {p.1}))
      (batch_entry_machine_computes (slackLPFlowIndexPacket G x X p.1 p.2)))
  simpa only [slackFlowComparisonBatchMachine, slackFlowComparisonBatchWord, slackFlowIndexBatchWord,
    input, output, wordBatch, List.flatMap_map, Function.comp_def] using h

private theorem slack_certificate_from_comparison_preparer (prepare : PolyMachine)
    (hPrepare : ∀ (G : Instance) (x : Point G) (Z : Shore G) (body : Word) (X : SlackFlowColumn G → ℚ),
      readSlackLPAssignment G body = some (X, []) →
      prepare.computes (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) body)
        (slackContextWord (slackFlowReportContext G Z (slackPotentialFromAssignment G X))
          (slackFlowComparisonBatchWord G x Z X))) :
    ∃ finish : PolyMachine, ∀ (G : Instance) (x : Point G) (Z : Shore G) (body report : Word),
      slackCertificateFromLPWord G x Z body = some report →
      finish.computes (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) body) report := by
  let pack := composePolyMachines prepare (framePolyMachine slackFlowComparisonBatchMachine true)
  apply slack_certificate_from_residual_index_preparer pack
  intro G x Z body X hRead
  let context := slackFlowReportContext G Z (slackPotentialFromAssignment G X)
  exact compose_poly_machines_computes _ _ _ _ _ (hPrepare G x Z body X hRead)
    (frame_machine_maps_payload slackFlowComparisonBatchMachine context _ _
      (slack_flow_comparison_batch_machine_computes G x Z X))

private inductive LookupEntryStack
  | wire | entries
  deriving DecidableEq

private instance : Fintype LookupEntryStack where
  elems := {.wire, .entries}
  complete k := by cases k <;> simp

private inductive LookupEntryPhase
  | count | erase | print
  deriving DecidableEq

private instance : Fintype LookupEntryPhase where
  elems := {.count, .erase, .print}
  complete p := by cases p <;> simp

private abbrev LookupEntryStmt := TM2.Stmt (fun _ : LookupEntryStack => Bool) LookupEntryPhase (Option Bool)
private abbrev LookupEntryCfg := TM2.Cfg (fun _ : LookupEntryStack => Bool) LookupEntryPhase (Option Bool)

private def leGoto (p : LookupEntryPhase) : LookupEntryStmt := .goto fun _ => p
private def lePop (k : LookupEntryStack) (q : LookupEntryStmt) : LookupEntryStmt := .pop k (fun _ bit => bit) q

private def lookupEntryProgram : LookupEntryPhase → LookupEntryStmt
  | .count => lePop .wire (.branch Option.isSome
      (.branch (·.getD false) (.push .entries (fun _ => false) (leGoto .count)) (leGoto .erase)) .halt)
  | .erase => lePop .wire (.branch Option.isSome (leGoto .erase) (leGoto .print))
  | .print => lePop .entries (.branch Option.isSome (.push .wire (fun _ => false) (leGoto .print)) .halt)

private abbrev lookupEntryTM : FinTM2 where
  K := LookupEntryStack
  k₀ := .wire
  k₁ := .wire
  Γ := fun _ => Bool
  Λ := LookupEntryPhase
  main := .count
  σ := Option Bool
  initialState := none
  m := lookupEntryProgram

private def leStacks (wire entries : Word) : LookupEntryStack → Word
  | .wire => wire
  | .entries => entries

private theorem le_set_wire (w e v : Word) : update (leStacks w e) .wire v = leStacks v e := by
  funext k
  cases k <;> rfl

private theorem le_set_entries (w e v : Word) : update (leStacks w e) .entries v = leStacks w v := by
  funext k
  cases k <;> rfl

private abbrev leAt (phase : LookupEntryPhase) (cache : Option Bool) (w e : Word) : LookupEntryCfg :=
  ⟨some phase, cache, leStacks w e⟩

private abbrev leRun : Option LookupEntryCfg → Option LookupEntryCfg := fun c => c.bind lookupEntryTM.step

private theorem le_run_after {a b c : LookupEntryCfg} {n : ℕ}
    (hab : lookupEntryTM.step a = some b) (hbc : leRun^[n] (some b) = some c) :
    leRun^[n + 1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change leRun^[n] (lookupEntryTM.step a) = some c
  rwa [hab]

private theorem le_count_runs (i : ℕ) (w entries : Word) (cache : Option Bool) :
    leRun^[i + 1] (some (leAt .count cache (shoreSelectorIndex i ++ w) entries)) =
      some (leAt .erase (some false) w (List.replicate i false ++ entries)) := by
  induction i generalizing entries cache with
  | zero =>
    change some (TM2.stepAux (lookupEntryProgram .count) _ _) = _
    simp [lookupEntryProgram, lePop, leGoto, TM2.stepAux, leStacks, le_set_wire, shoreSelectorIndex]
  | succ i ih =>
    have h : lookupEntryTM.step (leAt .count cache (true :: (shoreSelectorIndex i ++ w)) entries) =
        some (leAt .count (some true) (shoreSelectorIndex i ++ w) (false :: entries)) := by
      change some (TM2.stepAux (lookupEntryProgram .count) _ _) = _
      simp [lookupEntryProgram, lePop, leGoto, TM2.stepAux, leStacks, le_set_wire, le_set_entries]
    apply le_run_after h
    simpa only [List.replicate_succ', List.append_assoc, List.singleton_append] using ih (false :: entries) (some true)

private theorem le_erase_runs (w entries : Word) (cache : Option Bool) :
    leRun^[w.length + 1] (some (leAt .erase cache w entries)) =
      some (leAt .print none [] entries) := by
  induction w generalizing cache with
  | nil =>
    change some (TM2.stepAux (lookupEntryProgram .erase) _ _) = _
    simp [lookupEntryProgram, lePop, leGoto, TM2.stepAux, leStacks, le_set_wire]
  | cons b w ih =>
    have h : lookupEntryTM.step (leAt .erase cache (b :: w) entries) =
        some (leAt .erase (some b) w entries) := by
      change some (TM2.stepAux (lookupEntryProgram .erase) _ _) = _
      simp [lookupEntryProgram, lePop, leGoto, TM2.stepAux, leStacks, le_set_wire]
    exact le_run_after h (ih (some b))

private theorem le_print_runs (i : ℕ) (w : Word) (cache : Option Bool) :
    leRun^[i + 1] (some (leAt .print cache w (List.replicate i false))) =
      some (haltList lookupEntryTM (List.replicate i false ++ w)) := by
  induction i generalizing w cache with
  | zero =>
    change some (TM2.stepAux (lookupEntryProgram .print) _ _) = _
    simp only [lookupEntryProgram, lePop, TM2.stepAux, leStacks, List.replicate_zero, List.head?_nil, List.tail_nil,
      Option.isSome_none, Bool.cond_false, le_set_entries, List.nil_append]
    have hs : (haltList lookupEntryTM w).stk = leStacks w [] := by
      funext k
      cases k <;> simp [haltList, leStacks]
    exact congrArg (fun S => some (⟨none, none, S⟩ : LookupEntryCfg)) hs.symm
  | succ i ih =>
    have h : lookupEntryTM.step (leAt .print cache w (false :: List.replicate i false)) =
        some (leAt .print (some false) (false :: w) (List.replicate i false)) := by
      change some (TM2.stepAux (lookupEntryProgram .print) _ _) = _
      simp [lookupEntryProgram, lePop, leGoto, TM2.stepAux, leStacks, le_set_wire, le_set_entries]
    apply le_run_after h
    exact (ih (false :: w) (some false)).trans (by rw [List.replicate_succ', List.append_assoc, List.singleton_append]; rfl)

private noncomputable def unaryLookupEntriesMachine : PolyMachine where
  tm := lookupEntryTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  timeBound := Polynomial.C 2 * Polynomial.X + Polynomial.C 1

/-- Turn a unary index into one empty batch entry for each preceding item. -/
private theorem unary_lookup_entries_machine_computes (i : ℕ) (tail : Word) :
    unaryLookupEntriesMachine.computes (shoreSelectorIndex i ++ tail) (List.replicate i false) := by
  let w := shoreSelectorIndex i ++ tail
  let steps := i + 1 + (tail.length + 1) + (i + 1)
  refine ⟨⟨⟨steps, ?_⟩, ?_⟩⟩
  · have hi : initList lookupEntryTM w = leAt .count none w [] := by
      have hs : (initList lookupEntryTM w).stk = leStacks w [] := by
        funext k
        cases k <;> simp [initList, leStacks]
      exact congrArg (fun S => (⟨some .count, none, S⟩ : LookupEntryCfg)) hs
    have hCount := le_count_runs i tail [] none
    have hErase := le_erase_runs tail (List.replicate i false) (some false)
    have hPrint := le_print_runs i [] none
    rw [List.append_nil] at hCount hPrint
    change leRun^[steps] (some (initList lookupEntryTM (w.map (Equiv.refl Bool).symm))) =
      some (haltList lookupEntryTM ((List.replicate i false).map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, hi, steps]
    rw [Function.iterate_add_apply, hCount, Function.iterate_add_apply, hErase]
    exact hPrint
  · have hw : w.length = i + 1 + tail.length := by
      simp only [w, shoreSelectorIndex, List.length_append, List.length_replicate, List.length_singleton]
    simp only [unaryLookupEntriesMachine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change steps ≤ 2 * w.length + 1
    dsimp only [steps]
    omega

private noncomputable def takeRationalMachine : PolyMachine :=
  let numerator := composePolyMachines rationalNumeratorMachine batchEntryMachine
  let denominator := composePolyMachines rationalDenominatorMachine batchEntryMachine
  let magnitudes := composePolyMachines (pairOutputMachine numerator denominator) stripPrefixMachine
  composePolyMachines (pairOutputMachine headBitMachine magnitudes) stripPrefixMachine

private theorem take_rational_machine_computes (q : ℚ) (tail : Word) :
    takeRationalMachine.computes (ratWord q ++ tail) (ratWord q) := by
  let num := batchEntryWord (rationalNumeratorBits q)
  let den := batchEntryWord (rationalDenominatorBits q)
  let sign := [decide (q.num < 0)]
  have hNum := compose_poly_machines_computes _ _ _ _ _
    (rational_numerator_machine_computes q tail) (batch_entry_machine_computes (rationalNumeratorBits q))
  have hDen := compose_poly_machines_computes _ _ _ _ _
    (rational_denominator_machine_computes q tail) (batch_entry_machine_computes (rationalDenominatorBits q))
  have h := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (rational_sign_machine_computes q tail)
      (compose_poly_machines_computes _ _ _ _ _
        (pair_output_machine_computes _ _ _ _ _ hNum hDen) (strip_prefix_machine_computes num den)))
    (strip_prefix_machine_computes sign (num ++ den))
  have hWord : sign ++ (num ++ den) = ratWord q := by
    simp only [sign, num, den, batchEntryWord, rationalNumeratorBits, rationalDenominatorBits, ratWord,
      intWord, natWord, List.cons_append, List.nil_append, List.append_assoc]
  rw [hWord] at h
  exact h

private noncomputable def recordDropStepMachine (drop : PolyMachine) : PolyMachine :=
  composePolyMachines keepFrameContextMachine drop

private theorem record_skip_trace {A : Type*} (drop : PolyMachine) (encode : A → Word)
    (hDrop : ∀ a rest, drop.computes (encode a ++ rest) rest)
    (records : List A) (rest : Word) (i : ℕ) (hi : i ≤ records.length) :
    NonincreasingWordFold (recordDropStepMachine drop) (records.flatMap encode ++ rest)
      (List.replicate i ([] : Word)) ((records.drop i).flatMap encode ++ rest) := by
  induction i generalizing records with
  | zero => exact .nil _
  | succ i ih =>
    cases records with
    | nil => simp at hi
    | cons a records =>
      have hi' : i ≤ records.length := by simpa only [List.length_cons, Nat.succ_le_succ_iff] using hi
      let tail := records.flatMap encode ++ rest
      have hStep : (recordDropStepMachine drop).computes (slackContextWord (encode a ++ tail) []) tail :=
        compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes (encode a ++ tail) [])
          (hDrop a tail)
      have hWidth : tail.length ≤ (encode a ++ tail).length := by
        simp only [tail, List.length_append]
        omega
      simpa only [List.flatMap_cons, List.append_assoc, List.drop_succ_cons, List.replicate_succ, tail] using
        WordFoldTrace.cons (width := fun before after => after ≤ before) hStep hWidth (ih records hi')

private noncomputable def rationalLookupStepMachine : PolyMachine :=
  recordDropStepMachine dropRationalMachine

private theorem rational_skip_trace (values : List ℚ) (i : ℕ) (hi : i ≤ values.length) :
    NonincreasingWordFold rationalLookupStepMachine (values.flatMap ratWord)
      (List.replicate i ([] : Word)) ((values.drop i).flatMap ratWord) := by
  simpa only [rationalLookupStepMachine, List.append_nil] using
    record_skip_trace dropRationalMachine ratWord drop_rational_machine_computes values [] i hi

private theorem word_batch_empty_entries (i : ℕ) : wordBatch (List.replicate i ([] : Word)) = List.replicate i false := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change false :: wordBatch (List.replicate i ([] : Word)) = false :: List.replicate i false
    rw [ih]

private theorem rational_list_encoding_length (values : List ℚ) : values.length ≤ (values.flatMap ratWord).length := by
  induction values with
  | nil => rfl
  | cons q values ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append, rat_word_length]
    omega

private noncomputable def prepareIndexedLookupMachine : PolyMachine :=
  pairOutputMachine takeFramePayloadMachine (composePolyMachines boundedBinaryIndexMachine unaryLookupEntriesMachine)

private theorem prepare_indexed_lookup_machine_computes (i : ℕ) (body : Word) (hi : i ≤ body.length) :
    prepareIndexedLookupMachine.computes (natWord i ++ body)
      (slackContextWord body (wordBatch (List.replicate i ([] : Word)))) := by
  have hBody := take_frame_payload_computes (Computability.encodeNat i) body
  have hIn : slackContextWord (Computability.encodeNat i) body = natWord i ++ body := by
    simp only [slackContextWord, natWord, List.append_assoc, List.cons_append, List.nil_append]
  rw [hIn] at hBody
  have hCounter := bounded_binary_index_machine_computes i body hi
  have hEntries := unary_lookup_entries_machine_computes i body
  rw [← word_batch_empty_entries] at hEntries
  exact pair_output_machine_computes _ _ _ _ _ hBody
    (compose_poly_machines_computes _ _ _ _ _ hCounter hEntries)

private noncomputable def rationalLookupMachine : PolyMachine :=
  composePolyMachines (composePolyMachines prepareIndexedLookupMachine (wordFoldMachine rationalLookupStepMachine))
    takeRationalMachine

/-- Select the rational at a binary index from a concatenation of canonical
rational words, returning the entire canonical word of the selected value. -/
private theorem rational_lookup_machine_computes (values : List ℚ) (i : ℕ) (hi : i < values.length) :
    rationalLookupMachine.computes (natWord i ++ values.flatMap ratWord) (ratWord values[i]) := by
  have hPrep := prepare_indexed_lookup_machine_computes i (values.flatMap ratWord)
    (hi.le.trans (rational_list_encoding_length values))
  have hSkip := word_fold_machine_computes_nonincreasing _ _ _ _ (rational_skip_trace values i hi.le)
  have hTake := take_rational_machine_computes values[i] ((values.drop (i + 1)).flatMap ratWord)
  rw [List.drop_eq_getElem_cons hi, List.flatMap_cons] at hSkip
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hPrep hSkip) hTake

private def slackLPAssignmentWord (G : Instance) (X : SlackFlowColumn G → ℚ) : Word :=
  (slackLPColumnOrder G).flatMap fun a => ratWord (X a)

private theorem slack_lp_column_lookup_machine_computes (G : Instance) (X : SlackFlowColumn G → ℚ)
    (a : SlackFlowColumn G) :
    rationalLookupMachine.computes (natWord ((slackLPColumnOrder G).idxOf a) ++ slackLPAssignmentWord G X)
      (ratWord (X a)) := by
  let cols := slackLPColumnOrder G
  let values := cols.map X
  have hi : cols.idxOf a < cols.length := List.idxOf_lt_length_of_mem (slack_lp_column_order_complete G a)
  have hv : cols.idxOf a < values.length := by simpa only [values, List.length_map] using hi
  have hLookup := rational_lookup_machine_computes values (cols.idxOf a) hv
  simpa only [slackLPAssignmentWord, values, cols, List.flatMap_map, Function.comp_def, List.getElem_map,
    List.getElem_idxOf hi] using hLookup

private noncomputable def rationalLookupBatchMachine : PolyMachine :=
  composePolyMachines sharedBatchMachine (batchMachine (composePolyMachines rationalLookupMachine batchEntryMachine))

/-- Broadcast the serialized assignment to every column query and return
the requested rational words in query order, including repeated queries. -/
private theorem slack_lp_column_lookup_batch_machine_computes (G : Instance) (X : SlackFlowColumn G → ℚ)
    (queries : List (SlackFlowColumn G)) :
    rationalLookupBatchMachine.computes (slackContextWord (slackLPAssignmentWord G X)
      (wordBatch (queries.map fun a => natWord ((slackLPColumnOrder G).idxOf a))))
      (wordBatch (queries.map fun a => ratWord (X a))) := by
  let input (a : SlackFlowColumn G) := natWord ((slackLPColumnOrder G).idxOf a) ++ slackLPAssignmentWord G X
  let output (a : SlackFlowColumn G) := batchEntryWord (ratWord (X a))
  let indices := queries.map fun a => natWord ((slackLPColumnOrder G).idxOf a)
  have hShare : sharedBatchMachine.computes (slackContextWord (slackLPAssignmentWord G X) (wordBatch indices))
      (wordBatch (queries.map input)) := by
    simpa only [sharedBatchWord, List.map_map, Function.comp_def, indices, input] using
      shared_batch_machine_computes (slackLPAssignmentWord G X) indices
  have hBatch := batch_machine_on_entries (composePolyMachines rationalLookupMachine batchEntryMachine)
    queries input output (fun a _ => compose_poly_machines_computes _ _ _ _ _
      (slack_lp_column_lookup_machine_computes G X a) (batch_entry_machine_computes (ratWord (X a))))
  have hOut : queries.flatMap output = wordBatch (queries.map fun a => ratWord (X a)) := by
    simp only [wordBatch, List.flatMap_map, output]
  rw [hOut] at hBatch
  exact compose_poly_machines_computes _ _ _ _ _ hShare hBatch

private theorem guide_coordinate_lookup_machine_computes (G : Instance) (x : Point G) (e : Fin G.m) :
    rationalLookupMachine.computes (natWord e.val ++ pointWord x) (ratWord (x e)) := by
  have hi : e.val < (List.ofFn x).length := by simpa only [List.length_ofFn] using e.isLt
  simpa only [pointWord, List.getElem_ofFn, Fin.eta] using rational_lookup_machine_computes (List.ofFn x) e.val hi

private theorem list_cartesian_get_some {α β : Type*} (xs : List α) (ys : List β)
    (i j : ℕ) {a : α} {b : β} (hi : xs[i]? = some a) (hj : ys[j]? = some b) :
    (listCartesian xs ys)[i * ys.length + j]? = some (a, b) := by
  have hj' := (List.getElem?_eq_some_iff.mp hj).1
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    change ((ys.map fun y => (x, y)) ++ listCartesian xs ys)[i * ys.length + j]? = _
    cases i with
    | zero =>
      have hx : x = a := Option.some.inj hi
      have hb : j < (ys.map fun y => (x, y)).length := by simpa only [List.length_map] using hj'
      rw [Nat.zero_mul, Nat.zero_add, List.getElem?_append_left hb, List.getElem?_map, hj, hx]
      rfl
    | succ i =>
      have hIndex : (i + 1) * ys.length + j = ys.length + (i * ys.length + j) := by
        rw [Nat.succ_mul]
        omega
      rw [hIndex]
      rw [List.getElem?_append_right (by simp only [List.length_map]; omega), List.length_map, Nat.add_sub_cancel_left]
      exact ih i hi

private theorem list_orientations_as_cartesian {α : Type*} (xs : List α) :
    listBothOrientations xs = listCartesian xs [false, true] := rfl

private theorem list_orientations_length {α : Type*} (xs : List α) :
    (listBothOrientations xs).length = 2 * xs.length := by
  rw [list_orientations_as_cartesian, list_cartesian_length, List.length_cons, List.length_singleton, Nat.mul_comm]

private theorem list_orientations_get_some {α : Type*} (xs : List α) (i : ℕ) (orientation : Bool)
    {a : α} (hi : xs[i]? = some a) :
    (listBothOrientations xs)[2 * i + orientation.toNat]? = some (a, orientation) := by
  have hb : ([false, true] : List Bool)[orientation.toNat]? = some orientation := by cases orientation <;> rfl
  have h := list_cartesian_get_some xs [false, true] i orientation.toNat hi hb
  simpa only [← list_orientations_as_cartesian, List.length_cons, List.length_nil, Nat.mul_comm i] using h

private theorem finite_range_get_some {n : ℕ} (v : Fin n) : (List.finRange n)[v.val]? = some v := by
  have h : v.val < (List.finRange n).length := by simpa only [List.length_finRange] using v.isLt
  simp only [List.getElem?_eq_getElem h, List.getElem_finRange]
  rfl

private theorem nodup_sum_list_append {α β : Type*} (xs : List α) (ys : List β)
    (hx : xs.Nodup) (hy : ys.Nodup) :
    ((xs.map (Sum.inl : α → α ⊕ β)) ++ ys.map Sum.inr).Nodup := by
  refine List.nodup_append.mpr ⟨hx.map Sum.inl_injective, hy.map Sum.inr_injective, ?_⟩
  intro a ha b hb
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
  exact Sum.inl_ne_inr

private theorem nodup_list_orientations {α : Type*} (xs : List α) (h : xs.Nodup) :
    (listBothOrientations xs).Nodup :=
  list_orientations_as_cartesian xs ▸ h.product (by decide : ([false, true] : List Bool).Nodup)

private theorem dedup_orientation_labels {α : Type*} [DecidableEq α] (xs : List α) (h : xs.Nodup) :
    ((listBothOrientations xs).map Prod.fst).dedup = xs := by
  have hForget : (listBothOrientations xs).map Prod.fst = xs.flatMap (fun a => [a, a]) := by
    simp only [listBothOrientations, List.map_flatMap, List.map_cons, List.map_nil]
  rw [hForget]
  clear hForget
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha : a ∉ xs := (List.nodup_cons.mp h).1
    have hTail : a ∉ xs.flatMap (fun b => [b, b]) := by
      intro hm
      obtain ⟨b, hb, he⟩ := List.mem_flatMap.mp hm
      have he' : a = b := by simpa only [List.mem_cons, List.mem_nil_iff, or_false, or_self] using he
      exact ha (he'.symm ▸ hb)
    change (a :: a :: xs.flatMap (fun b => [b, b])).dedup = _
    rw [List.dedup_cons_of_mem (List.mem_cons_self), List.dedup_cons_of_notMem hTail, ih (List.nodup_cons.mp h).2]

private def originalSlackEdgeOrder (G : Instance) : List (Edge G) :=
  (List.finRange G.f).map Sum.inl ++ (List.finRange G.m).map Sum.inr

private def slackFlowArcOrderWithoutDuplicates (G : Instance) : List (SlackNetworkArc G) :=
  (listBothOrientations (originalSlackEdgeOrder G)).map Sum.inl ++
    (listBothOrientations (List.finRange G.n)).map Sum.inr

private theorem slack_flow_arc_order_nodup' (G : Instance) : (slackFlowArcOrderWithoutDuplicates G).Nodup :=
  nodup_sum_list_append _ _
    (nodup_list_orientations _ (nodup_sum_list_append _ _ (List.nodup_finRange G.f) (List.nodup_finRange G.m)))
    (nodup_list_orientations _ (List.nodup_finRange G.n))

private theorem slack_flow_arc_order_eq (G : Instance) : slackFlowArcOrder G = slackFlowArcOrderWithoutDuplicates G :=
  dedup_orientation_labels _ (slack_flow_arc_order_nodup' G)

private theorem slack_flow_arc_order_length (G : Instance) :
    (slackFlowArcOrder G).length = 2 * (G.f + G.m) + 2 * G.n := by
  simp only [slack_flow_arc_order_eq, slackFlowArcOrderWithoutDuplicates, List.length_append, List.length_map,
    list_orientations_length, originalSlackEdgeOrder, List.length_finRange]

private theorem slack_column_order_eq (G : Instance) :
    slackLPColumnOrder G =
      ((listBothOrientations (List.finRange G.n)).map Sum.inl ++
        (listCartesian (listCartesian (List.finRange G.n) (List.finRange G.n)) (slackFlowArcOrder G)).map Sum.inr) := by
  have hVertices := List.nodup_finRange G.n
  have hArcs : (slackFlowArcOrder G).Nodup := slack_flow_arc_order_eq G ▸ slack_flow_arc_order_nodup' G
  have h := nodup_sum_list_append _ _ (nodup_list_orientations _ hVertices) ((hVertices.product hVertices).product hArcs)
  exact List.dedup_eq_self.mpr h

private def slackPhysicalEdgeOffset {G : Instance} : Edge G → ℕ
  | .inl edge => edge.val
  | .inr edge => G.f + edge.val

private theorem slack_physical_edge_get_some (G : Instance) (edge : Edge G) :
    (originalSlackEdgeOrder G)[slackPhysicalEdgeOffset edge]? = some edge := by
  cases edge with
  | inl e =>
    have h : e.val < ((List.finRange G.f).map (Sum.inl : Fin G.f → Edge G)).length := by
      simpa only [List.length_map, List.length_finRange] using e.isLt
    unfold originalSlackEdgeOrder slackPhysicalEdgeOffset
    rw [List.getElem?_append_left h, List.getElem?_map, finite_range_get_some]
    rfl
  | inr e =>
    have h : ((List.finRange G.f).map (Sum.inl : Fin G.f → Edge G)).length ≤ G.f + e.val := by
      simp only [List.length_map, List.length_finRange]
      omega
    unfold originalSlackEdgeOrder slackPhysicalEdgeOffset
    rw [List.getElem?_append_right h, List.length_map, List.length_finRange, Nat.add_sub_cancel_left,
      List.getElem?_map, finite_range_get_some]
    rfl

private def slackFlowArcOffset {G : Instance} : SlackNetworkArc G → ℕ
  | .inl (edge, orientation) => 2 * slackPhysicalEdgeOffset edge + orientation.toNat
  | .inr (v, sign) => 2 * (G.f + G.m) + (2 * v.val + sign.toNat)

private theorem slack_flow_arc_get_some (G : Instance) (arc : SlackNetworkArc G) :
    (slackFlowArcOrder G)[slackFlowArcOffset arc]? = some arc := by
  rw [slack_flow_arc_order_eq]
  cases arc with
  | inl arc =>
    obtain ⟨edge, orientation⟩ := arc
    have h := list_orientations_get_some (originalSlackEdgeOrder G) (slackPhysicalEdgeOffset edge) orientation
      (slack_physical_edge_get_some G edge)
    have hi := (List.getElem?_eq_some_iff.mp h).1
    unfold slackFlowArcOrderWithoutDuplicates slackFlowArcOffset
    rw [List.getElem?_append_left (by simpa only [List.length_map] using hi), List.getElem?_map, h]
    rfl
  | inr a =>
    obtain ⟨v, sign⟩ := a
    let left := (listBothOrientations (originalSlackEdgeOrder G)).map (Sum.inl : Arc G → SlackNetworkArc G)
    have hLength : left.length = 2 * (G.f + G.m) := by
      simp only [left, List.length_map, list_orientations_length, originalSlackEdgeOrder, List.length_append,
        List.length_finRange]
    change (left ++ (listBothOrientations (List.finRange G.n)).map Sum.inr)[2 * (G.f + G.m) + (2 * v.val + sign.toNat)]? = _
    rw [List.getElem?_append_right (by rw [hLength]; omega), hLength, Nat.add_sub_cancel_left, List.getElem?_map]
    rw [list_orientations_get_some _ _ _ (finite_range_get_some v)]
    rfl

private def slackLPColumnOffset {G : Instance} : SlackFlowColumn G → ℕ
  | .inl (v, sign) => 2 * v.val + sign.toNat
  | .inr ((z, s), arc) => 2 * G.n + ((z.val * G.n + s.val) * (2 * (G.f + G.m) + 2 * G.n) + slackFlowArcOffset arc)

private theorem slack_lp_column_get_some (G : Instance) (column : SlackFlowColumn G) :
    (slackLPColumnOrder G)[slackLPColumnOffset column]? = some column := by
  rw [slack_column_order_eq]
  cases column with
  | inl col =>
    obtain ⟨v, sign⟩ := col
    have h := list_orientations_get_some (List.finRange G.n) v.val sign (finite_range_get_some v)
    have hi := (List.getElem?_eq_some_iff.mp h).1
    unfold slackLPColumnOffset
    rw [List.getElem?_append_left (by simpa only [List.length_map] using hi), List.getElem?_map, h]
    rfl
  | inr col =>
    obtain ⟨⟨z, s⟩, arc⟩ := col
    let left := (listBothOrientations (List.finRange G.n)).map (Sum.inl : Fin G.n × Bool → SlackFlowColumn G)
    have hLength : left.length = 2 * G.n := by
      simp only [left, List.length_map, list_orientations_length, List.length_finRange]
    have hPair := list_cartesian_get_some (List.finRange G.n) (List.finRange G.n) z.val s.val
      (finite_range_get_some z) (finite_range_get_some s)
    rw [List.length_finRange] at hPair
    have hFlow := list_cartesian_get_some _ (slackFlowArcOrder G) (z.val * G.n + s.val) (slackFlowArcOffset arc)
      hPair (slack_flow_arc_get_some G arc)
    rw [slack_flow_arc_order_length] at hFlow
    change (left ++ (listCartesian (listCartesian (List.finRange G.n) (List.finRange G.n)) (slackFlowArcOrder G)).map
      Sum.inr)[2 * G.n + ((z.val * G.n + s.val) * (2 * (G.f + G.m) + 2 * G.n) + slackFlowArcOffset arc)]? = _
    rw [List.getElem?_append_right (by rw [hLength]; omega), hLength, Nat.add_sub_cancel_left, List.getElem?_map, hFlow]
    rfl

/-- The LP begins with the two potential coordinates per vertex, then
has one fixed-size arc block for each ordered vertex pair. -/
private theorem slack_lp_column_offset_eq (G : Instance) (column : SlackFlowColumn G) :
    (slackLPColumnOrder G).idxOf column = slackLPColumnOffset column := by
  obtain ⟨hIndex, hColumn⟩ := List.getElem?_eq_some_iff.mp (slack_lp_column_get_some G column)
  calc
    _ = (slackLPColumnOrder G).idxOf (slackLPColumnOrder G)[slackLPColumnOffset column] :=
      congrArg ((slackLPColumnOrder G).idxOf) hColumn.symm
    _ = _ := (slack_lp_column_order_nodup G).idxOf_getElem _ hIndex

private def operandQueryPrefix (vertex left right : ℕ) : Word :=
  batchEntryWord (natWord vertex) ++ batchEntryWord (natWord left) ++ batchEntryWord (natWord right)

private theorem operand_query_prefix_append (vertex left right : ℕ) (table : Word) :
    operandQueryPrefix vertex left right ++ table = slackContextWord (natWord vertex)
      (slackContextWord (natWord left) (slackContextWord (natWord right) table)) := by
  simp only [operandQueryPrefix, batchEntryWord, slackContextWord, List.append_assoc, List.cons_append]

private noncomputable def operandIndexMachine (right : Bool) : PolyMachine :=
  let field := if right then composePolyMachines takeFramePayloadMachine keepFrameContextMachine else keepFrameContextMachine
  composePolyMachines takeFramePayloadMachine field

private noncomputable def operandTableMachine : PolyMachine :=
  composePolyMachines takeFramePayloadMachine (composePolyMachines takeFramePayloadMachine takeFramePayloadMachine)

private noncomputable def operandLookupInputMachine (right : Bool) : PolyMachine :=
  composePolyMachines (pairOutputMachine (operandIndexMachine right) operandTableMachine) stripPrefixMachine

private theorem operand_lookup_input_machine_computes (vertex left right : ℕ) (table : Word) (second : Bool) :
    (operandLookupInputMachine second).computes (operandQueryPrefix vertex left right ++ table)
      (natWord (if second then right else left) ++ table) := by
  rw [operand_query_prefix_append]
  let last := slackContextWord (natWord right) table
  let fields := slackContextWord (natWord left) last
  have hFields := take_frame_payload_computes (natWord vertex) fields
  have hLast := take_frame_payload_computes (natWord left) last
  have hTable := compose_poly_machines_computes _ _ _ _ _ hFields
    (compose_poly_machines_computes _ _ _ _ _ hLast (take_frame_payload_computes (natWord right) table))
  have hIndex : (operandIndexMachine second).computes (slackContextWord (natWord vertex) fields)
      (natWord (if second then right else left)) := by
    cases second
    · exact compose_poly_machines_computes _ _ _ _ _ hFields (keep_frame_context_machine_computes (natWord left) last)
    · exact compose_poly_machines_computes _ _ _ _ _ hFields
        (compose_poly_machines_computes _ _ _ _ _ hLast (keep_frame_context_machine_computes (natWord right) table))
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hIndex hTable)
    (strip_prefix_machine_computes (natWord (if second then right else left)) table)

private noncomputable def residualOperandEntryMachine : PolyMachine :=
  let operand := fun b => composePolyMachines (operandLookupInputMachine b) rationalLookupMachine
  let values := composePolyMachines (pairOutputMachine (operand false) (operand true)) stripPrefixMachine
  composePolyMachines (pairOutputMachine keepFrameContextMachine values) batchEntryMachine

private theorem residual_operand_entry_machine_computes (values : List ℚ) (vertex left right : ℕ)
    (hl : left < values.length) (hr : right < values.length) :
    residualOperandEntryMachine.computes (operandQueryPrefix vertex left right ++ values.flatMap ratWord)
      (batchEntryWord (slackContextWord (natWord vertex) (ratWord values[left] ++ ratWord values[right]))) := by
  let table := values.flatMap ratWord
  have hLeft := operand_lookup_input_machine_computes vertex left right table false
  have hRight := operand_lookup_input_machine_computes vertex left right table true
  simp only [Bool.false_eq_true, ite_false, ite_true] at hLeft hRight
  have hValues := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _
      (compose_poly_machines_computes _ _ _ _ _ hLeft (rational_lookup_machine_computes values left hl))
      (compose_poly_machines_computes _ _ _ _ _ hRight (rational_lookup_machine_computes values right hr)))
    (strip_prefix_machine_computes (ratWord values[left]) (ratWord values[right]))
  have hVertex := keep_frame_context_machine_computes (natWord vertex)
    (slackContextWord (natWord left) (slackContextWord (natWord right) table))
  rw [← operand_query_prefix_append] at hVertex
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hVertex hValues) (batch_entry_machine_computes _)

private def slackOperandValues (G : Instance) (x : Point G) (X : SlackFlowColumn G → ℚ) : List ℚ :=
  0 :: 1 :: (List.ofFn x ++ (slackLPColumnOrder G).map X)

private def slackOperandTableWord (G : Instance) (x : Point G) (X : SlackFlowColumn G → ℚ) : Word :=
  (slackOperandValues G x X).flatMap ratWord

private noncomputable def slackOperandTableMachine : PolyMachine :=
  composePolyMachines stripPrefixMachine (addWordPrefixMachine (ratWord 0 ++ ratWord 1))

private theorem slack_operand_table_machine_computes (G : Instance) (x : Point G) (X : SlackFlowColumn G → ℚ) :
    slackOperandTableMachine.computes (slackContextWord (pointWord x) (slackLPAssignmentWord G X))
      (slackOperandTableWord G x X) := by
  have h := compose_poly_machines_computes _ _ _ _ _
    (strip_prefix_machine_computes (pointWord x) (slackLPAssignmentWord G X))
    (add_word_prefix_machine_computes (ratWord 0 ++ ratWord 1) (pointWord x ++ slackLPAssignmentWord G X))
  simpa only [slackOperandTableMachine, slackOperandTableWord, slackOperandValues, List.flatMap_cons, pointWord, slackLPAssignmentWord,
    List.flatMap_append, List.flatMap_map, Function.comp_def, List.append_assoc] using h

private inductive SlackOperandReference (G : Instance)
  | zero | one | guide (edge : Fin G.m) | column (a : SlackFlowColumn G)

private def slackOperandValue {G : Instance} (x : Point G) (X : SlackFlowColumn G → ℚ) :
    SlackOperandReference G → ℚ
  | .zero => 0
  | .one => 1
  | .guide edge => x edge
  | .column a => X a

private def slackOperandOffset {G : Instance} : SlackOperandReference G → ℕ
  | .zero => 0
  | .one => 1
  | .guide edge => edge.val + 2
  | .column a => G.m + slackLPColumnOffset a + 2

private theorem slack_operand_get_some (G : Instance) (x : Point G) (X : SlackFlowColumn G → ℚ)
    (ref : SlackOperandReference G) :
    (slackOperandValues G x X)[slackOperandOffset ref]? = some (slackOperandValue x X ref) := by
  cases ref with
  | zero => rfl
  | one => rfl
  | guide e =>
    have h : e.val < (List.ofFn x).length := by simpa only [List.length_ofFn] using e.isLt
    change (List.ofFn x ++ (slackLPColumnOrder G).map X)[e.val]? = some (x e)
    rw [List.getElem?_append_left h, List.getElem?_eq_getElem h, List.getElem_ofFn]
  | column a =>
    change (List.ofFn x ++ (slackLPColumnOrder G).map X)[G.m + slackLPColumnOffset a]? = some (X a)
    rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega), List.length_ofFn, Nat.add_sub_cancel_left,
      List.getElem?_map, slack_lp_column_get_some]
    rfl

private def slackCapacityReference (G : Instance) (s : Fin G.n) : SlackNetworkArc G → SlackOperandReference G
  | .inl arc => if (G.arcEnds arc).2 = s then .zero else
      match arc.1 with
      | .inl _ => .one
      | .inr e => .guide e
  | .inr p => .column (.inl p)

private theorem slack_capacity_reference_correct (G : Instance) (x : Point G) (X : SlackFlowColumn G → ℚ)
    (s : Fin G.n) (a : SlackNetworkArc G) :
    slackOperandValue x X (slackCapacityReference G s a) =
      splitSlackNetworkCapacity G x (fun v => X (.inl (v, false))) (fun v => X (.inl (v, true))) s a := by
  cases a with
  | inl arc =>
    simp only [slackCapacityReference, splitSlackNetworkCapacity, Sum.elim_inl, rootedArcPoint]
    split
    · rfl
    · cases arc.1 <;> rfl
  | inr pair =>
    obtain ⟨v, sign⟩ := pair
    cases sign <;> rfl

private def slackComparisonReferences (G : Instance) (z s : Fin G.n) (arc : SlackNetworkArc G × Bool) :
    SlackOperandReference G × SlackOperandReference G :=
  let flow := SlackOperandReference.column (.inr ((z, s), arc.1))
  if arc.2 then (.zero, flow) else (flow, slackCapacityReference G s arc.1)

private theorem slack_comparison_references_correct (G : Instance) (x : Point G) (X : SlackFlowColumn G → ℚ)
    (z s : Fin G.n) (arc : SlackNetworkArc G × Bool) :
    let refs := slackComparisonReferences G z s arc
    (slackOperandValue x X refs.1, slackOperandValue x X refs.2) =
      residualComparisonOperands
        (splitSlackNetworkCapacity G x (fun v => X (.inl (v, false))) (fun v => X (.inl (v, true))) s)
        (fun a => X (.inr ((z, s), a))) arc := by
  obtain ⟨a, backward⟩ := arc
  cases backward
  · change (X (.inr ((z, s), a)), slackOperandValue x X (slackCapacityReference G s a)) = _
    rw [slack_capacity_reference_correct]
    rfl
  · rfl

private def slackFlowOperandQueryPrefix (G : Instance) (z s : Fin G.n) (arc : SlackNetworkArc G × Bool) : Word :=
  let refs := slackComparisonReferences G z s arc
  operandQueryPrefix (residualTail (slackNetworkTail G s) (slackNetworkHead G z) arc).val
    (slackOperandOffset refs.1) (slackOperandOffset refs.2)

private theorem slack_flow_operand_entry_machine_computes (G : Instance) (x : Point G) (X : SlackFlowColumn G → ℚ)
    (z s : Fin G.n) (arc : SlackNetworkArc G × Bool) :
    residualOperandEntryMachine.computes (slackFlowOperandQueryPrefix G z s arc ++ slackOperandTableWord G x X)
      (batchEntryWord (residualComparisonQuery (slackNetworkTail G s) (slackNetworkHead G z)
        (splitSlackNetworkCapacity G x (fun v => X (.inl (v, false))) (fun v => X (.inl (v, true))) s)
        (fun a => X (.inr ((z, s), a))) arc)) := by
  let refs := slackComparisonReferences G z s arc
  let values := slackOperandValues G x X
  let vertex := (residualTail (slackNetworkTail G s) (slackNetworkHead G z) arc).val
  obtain ⟨hl, hvLeft⟩ := List.getElem?_eq_some_iff.mp (slack_operand_get_some G x X refs.1)
  obtain ⟨hr, hvRight⟩ := List.getElem?_eq_some_iff.mp (slack_operand_get_some G x X refs.2)
  have hLookup := residual_operand_entry_machine_computes values vertex _ _ hl hr
  rw [hvLeft, hvRight] at hLookup
  have hRefs := slack_comparison_references_correct G x X z s arc
  dsimp only at hRefs
  have hLeft := congrArg Prod.fst hRefs
  have hRight := congrArg Prod.snd hRefs
  change slackOperandValue x X refs.1 = _ at hLeft
  change slackOperandValue x X refs.2 = _ at hRight
  rw [hLeft, hRight] at hLookup
  exact hLookup

private def slackFlowOperandPacket (G : Instance) (x : Point G) (X : SlackFlowColumn G → ℚ) (z s : Fin G.n) : Word :=
  slackContextWord (vertexMask {z}) (slackContextWord
    (slackContextWord (slackOperandTableWord G x X) (wordBatch ((slackResidualArcOrder G).map (slackFlowOperandQueryPrefix G z s))))
    (endpointQueriesWord (residualHeadQueries (slackResidualArcOrder G) (slackNetworkTail G s) (slackNetworkHead G z))))

private noncomputable def slackFlowOperandPacketMachine : PolyMachine :=
  framePolyMachine (mapFrameContextMachine
    (composePolyMachines sharedBatchMachine (batchMachine residualOperandEntryMachine))) true

/-- Read the two operands of every residual comparison from the guide and
LP assignment table. The queries carry only their column positions. -/
private theorem slack_flow_operand_packet_machine_computes (G : Instance) (x : Point G) (X : SlackFlowColumn G → ℚ)
    (z s : Fin G.n) :
    slackFlowOperandPacketMachine.computes (slackFlowOperandPacket G x X z s) (slackLPFlowComparisonPacket G x X z s) := by
  let arcs := slackResidualArcOrder G
  let table := slackOperandTableWord G x X
  let capacity := splitSlackNetworkCapacity G x (fun v => X (.inl (v, false))) (fun v => X (.inl (v, true))) s
  let flow := fun a => X (.inr ((z, s), a))
  let tail := slackNetworkTail G s
  let head := slackNetworkHead G z
  let prefixes := arcs.map (slackFlowOperandQueryPrefix G z s)
  let input (arc : SlackNetworkArc G × Bool) := slackFlowOperandQueryPrefix G z s arc ++ table
  let out := residualComparisonQuery tail head capacity flow
  let heads := endpointQueriesWord (residualHeadQueries arcs tail head)
  have hShare : sharedBatchMachine.computes (slackContextWord table (wordBatch prefixes)) (wordBatch (arcs.map input)) := by
    simpa only [sharedBatchWord, prefixes, List.map_map, Function.comp_def, input] using
      shared_batch_machine_computes table prefixes
  have hLookup := batch_machine_on_entries residualOperandEntryMachine arcs input (fun a => batchEntryWord (out a))
    (fun a _ => slack_flow_operand_entry_machine_computes G x X z s a)
  have hOut : arcs.flatMap (fun a => batchEntryWord (out a)) = wordBatch (arcs.map out) := by
    simp only [wordBatch, List.flatMap_map]
  rw [hOut] at hLookup
  have hCore := compose_poly_machines_computes _ _ _ _ _ hShare hLookup
  exact frame_machine_maps_payload _ (vertexMask {z}) _ _ (map_frame_context_computes _ _ heads _ hCore)

private def operandJobPrefix (seed queries heads : Word) : Word :=
  batchEntryWord seed ++ batchEntryWord queries ++ batchEntryWord heads

private theorem operand_job_prefix_append (seed queries heads table : Word) :
    operandJobPrefix seed queries heads ++ table = slackContextWord seed
      (slackContextWord queries (slackContextWord heads table)) := by
  simp only [operandJobPrefix, batchEntryWord, slackContextWord, List.append_assoc, List.cons_append]

private noncomputable def assembleOperandJobMachine : PolyMachine :=
  let queries := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let heads := composePolyMachines takeFramePayloadMachine (composePolyMachines takeFramePayloadMachine keepFrameContextMachine)
  let table := operandTableMachine
  pairOutputMachine keepFrameContextMachine (pairOutputMachine (pairOutputMachine table queries) heads)

private theorem assemble_operand_job_machine_computes (seed queries heads table : Word) :
    assembleOperandJobMachine.computes (operandJobPrefix seed queries heads ++ table)
      (slackContextWord seed (slackContextWord (slackContextWord table queries) heads)) := by
  rw [operand_job_prefix_append]
  let last := slackContextWord heads table
  let rest := slackContextWord queries last
  have hSeed := keep_frame_context_machine_computes seed rest
  have hRest := take_frame_payload_computes seed rest
  have hLast := take_frame_payload_computes queries last
  have hQueries := compose_poly_machines_computes _ _ _ _ _ hRest (keep_frame_context_machine_computes queries last)
  have hHeads := compose_poly_machines_computes _ _ _ _ _ hRest
    (compose_poly_machines_computes _ _ _ _ _ hLast (keep_frame_context_machine_computes heads table))
  have hTable := compose_poly_machines_computes _ _ _ _ _ hRest
    (compose_poly_machines_computes _ _ _ _ _ hLast (take_frame_payload_computes heads table))
  exact pair_output_machine_computes _ _ _ _ _ hSeed
    (pair_output_machine_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hTable hQueries) hHeads)

private def slackOperandJobPrefix (G : Instance) (z s : Fin G.n) : Word :=
  operandJobPrefix (vertexMask {z}) (wordBatch ((slackResidualArcOrder G).map (slackFlowOperandQueryPrefix G z s)))
    (endpointQueriesWord (residualHeadQueries (slackResidualArcOrder G) (slackNetworkTail G s) (slackNetworkHead G z)))

private noncomputable def slackOperandJobsMachine : PolyMachine :=
  let input := mapFrameContextMachine slackOperandTableMachine
  let entries := composePolyMachines assembleOperandJobMachine (composePolyMachines slackFlowOperandPacketMachine batchEntryMachine)
  composePolyMachines (composePolyMachines input sharedBatchMachine) (batchMachine entries)

private def slackOperandJobsWord (G : Instance) (x : Point G) (Z : Shore G) (X : SlackFlowColumn G → ℚ) : Word :=
  slackContextWord (slackContextWord (pointWord x) (slackLPAssignmentWord G X))
    (wordBatch ((slackFlowShorePairs Z).map fun p => slackOperandJobPrefix G p.1 p.2))

/-- Use one copy of the serialized guide and assignment as input for
all residual lookup jobs, broadcasting the table after constructing it. -/
private theorem slack_operand_jobs_machine_computes (G : Instance) (x : Point G) (Z : Shore G) (X : SlackFlowColumn G → ℚ) :
    slackOperandJobsMachine.computes (slackOperandJobsWord G x Z X) (slackFlowComparisonBatchWord G x Z X) := by
  let sources := slackFlowShorePairs Z
  let table := slackOperandTableWord G x X
  let prefixes := sources.map fun p => slackOperandJobPrefix G p.1 p.2
  let input (p : Fin G.n × Fin G.n) := slackOperandJobPrefix G p.1 p.2 ++ table
  let output (p : Fin G.n × Fin G.n) := batchEntryWord (slackLPFlowComparisonPacket G x X p.1 p.2)
  let m := composePolyMachines assembleOperandJobMachine (composePolyMachines slackFlowOperandPacketMachine batchEntryMachine)
  have hTable := map_frame_context_computes slackOperandTableMachine _ (wordBatch prefixes) table
    (slack_operand_table_machine_computes G x X)
  have hShare : sharedBatchMachine.computes (slackContextWord table (wordBatch prefixes))
      (wordBatch (sources.map input)) := by
    simpa only [sharedBatchWord, prefixes, List.map_map, Function.comp_def, input] using
      shared_batch_machine_computes table prefixes
  have hEntry (p : Fin G.n × Fin G.n) : m.computes (input p) (output p) := by
    have hPacket : assembleOperandJobMachine.computes (input p) (slackFlowOperandPacket G x X p.1 p.2) :=
      assemble_operand_job_machine_computes _ _ _ table
    exact compose_poly_machines_computes _ _ _ _ _ hPacket (compose_poly_machines_computes _ _ _ _ _
      (slack_flow_operand_packet_machine_computes G x X p.1 p.2)
      (batch_entry_machine_computes (slackLPFlowComparisonPacket G x X p.1 p.2)))
  have hBatch := batch_machine_on_entries m sources input output (fun p _ => hEntry p)
  have hOut : sources.flatMap output = slackFlowComparisonBatchWord G x Z X := by
    simp only [slackFlowComparisonBatchWord, wordBatch, List.flatMap_map, output, sources]
  rw [hOut] at hBatch
  exact compose_poly_machines_computes _ _ _ _ _ (compose_poly_machines_computes _ _ _ _ _ hTable hShare) hBatch

private theorem slack_certificate_from_operand_job_preparer (prepare : PolyMachine)
    (hPrepare : ∀ (G : Instance) (x : Point G) (Z : Shore G) (body : Word) (X : SlackFlowColumn G → ℚ),
      readSlackLPAssignment G body = some (X, []) →
      prepare.computes (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) body)
        (slackContextWord (slackFlowReportContext G Z (slackPotentialFromAssignment G X))
          (slackOperandJobsWord G x Z X))) :
    ∃ finish : PolyMachine, ∀ (G : Instance) (x : Point G) (Z : Shore G) (body report : Word),
      slackCertificateFromLPWord G x Z body = some report →
      finish.computes (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) body) report := by
  let pack := composePolyMachines prepare (framePolyMachine slackOperandJobsMachine true)
  apply slack_certificate_from_comparison_preparer pack
  intro G x Z body X hRead
  let context := slackFlowReportContext G Z (slackPotentialFromAssignment G X)
  exact compose_poly_machines_computes _ _ _ _ _ (hPrepare G x Z body X hRead)
    (frame_machine_maps_payload slackOperandJobsMachine context _ _ (slack_operand_jobs_machine_computes G x Z X))

end BoundedWeights.ExactLP
