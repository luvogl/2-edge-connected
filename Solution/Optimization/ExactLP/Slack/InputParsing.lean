module

public import Solution.Optimization.ExactLP.Slack.OperandLookup
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Slack.OperandLookup

/-! # Parsing the serialized graph, guide, shore, and LP input -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset
open Function Turing

private abbrev UnaryHeaderStmt := TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool)
private abbrev UnaryHeaderCfg := TM2.Cfg (fun _ : Unit => Bool) Unit (Option Bool)

private def dropUnaryHeaderStmt : UnaryHeaderStmt :=
  .pop () (fun _ b => b) (.branch (·.getD false) (.goto fun _ => ()) (.load (fun _ => none) .halt))

private abbrev dropUnaryHeaderTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m := fun _ => dropUnaryHeaderStmt

private abbrev dropUnaryAt (cache : Option Bool) (w : Word) : UnaryHeaderCfg :=
  ⟨some (), cache, fun _ => w⟩

private abbrev dropUnaryRun : Option UnaryHeaderCfg → Option UnaryHeaderCfg := fun cfg => cfg.bind dropUnaryHeaderTM.step

private theorem drop_unary_header_runs (n : ℕ) (rest : Word) (cache : Option Bool) :
    dropUnaryRun^[n + 1] (some (dropUnaryAt cache (shoreSelectorIndex n ++ rest))) = some (haltList dropUnaryHeaderTM rest) := by
  induction n generalizing cache with
  | zero =>
    change some (TM2.stepAux dropUnaryHeaderStmt cache (fun _ => false :: rest)) = _
    simp only [dropUnaryHeaderStmt, TM2.stepAux, List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons,
      unit_stack_update]
    have hs : (haltList dropUnaryHeaderTM rest).stk = fun _ => rest := by funext k; cases k; rfl
    exact congrArg (fun stk => some (⟨none, none, stk⟩ : UnaryHeaderCfg)) hs.symm
  | succ n ih =>
    have h : dropUnaryHeaderTM.step (dropUnaryAt cache (true :: (shoreSelectorIndex n ++ rest))) =
        some (dropUnaryAt (some true) (shoreSelectorIndex n ++ rest)) := by
      change some (TM2.stepAux dropUnaryHeaderStmt _ _) = _
      simp [dropUnaryHeaderStmt, TM2.stepAux, unit_stack_update]
    change dropUnaryRun^[n + 1 + 1] (some (dropUnaryAt cache (true :: (shoreSelectorIndex n ++ rest)))) = _
    rw [Function.iterate_succ_apply]
    change dropUnaryRun^[n + 1] (dropUnaryHeaderTM.step _) = _
    rw [h]
    exact ih (some true)

private noncomputable def dropUnaryHeaderMachine : PolyMachine where
  tm := dropUnaryHeaderTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  timeBound := Polynomial.X

private theorem drop_unary_header_machine_computes (n : ℕ) (rest : Word) :
    dropUnaryHeaderMachine.computes (shoreSelectorIndex n ++ rest) rest := by
  let wire := shoreSelectorIndex n ++ rest
  refine ⟨⟨⟨n + 1, ?_⟩, ?_⟩⟩
  · have hi : initList dropUnaryHeaderTM wire = dropUnaryAt none wire := by
      have hs : (initList dropUnaryHeaderTM wire).stk = fun _ => wire := by funext k; cases k; rfl
      exact congrArg (fun stk => (⟨some (), none, stk⟩ : UnaryHeaderCfg)) hs
    change dropUnaryRun^[n + 1] (some (initList dropUnaryHeaderTM (wire.map (Equiv.refl Bool).symm))) =
      some (haltList dropUnaryHeaderTM (rest.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, hi]
    exact drop_unary_header_runs n rest none
  · simp [dropUnaryHeaderMachine, shoreSelectorIndex]

private inductive TrimSuffixStack
  | wire | fieldCount | suffixCount | saved
  deriving DecidableEq

private instance : Fintype TrimSuffixStack where
  elems := {.wire, .fieldCount, .suffixCount, .saved}
  complete k := by cases k <;> simp

private inductive TrimSuffixPhase
  | length | discard (suffix : Bool) | reversePayload | print
  deriving DecidableEq

private instance : Fintype TrimSuffixPhase where
  elems := {.length, .discard false, .discard true, .reversePayload, .print}
  complete p := by cases p <;> simp

private abbrev TrimSuffixStmt := TM2.Stmt (fun _ : TrimSuffixStack => Bool) TrimSuffixPhase (Option Bool)
private abbrev TrimSuffixCfg := TM2.Cfg (fun _ : TrimSuffixStack => Bool) TrimSuffixPhase (Option Bool)

private def tsGoto (p : TrimSuffixPhase) : TrimSuffixStmt := .goto fun _ => p
private def tsPop (k : TrimSuffixStack) (q : TrimSuffixStmt) : TrimSuffixStmt := .pop k (fun _ b => b) q

private def trimSuffixProgram : TrimSuffixPhase → TrimSuffixStmt
  | .length => tsPop .wire (.branch Option.isSome
      (.branch (·.getD false) (.push .fieldCount (fun _ => true) (.push .suffixCount (fun _ => true) (tsGoto .length)))
        (tsGoto (.discard false))) .halt)
  | .discard suffix => tsPop (if suffix then .suffixCount else .fieldCount) (.branch Option.isSome
      (tsPop (if suffix then .saved else .wire) (.branch Option.isSome (tsGoto (.discard suffix)) .halt))
      (tsGoto (if suffix then .print else .reversePayload)))
  | .reversePayload => tsPop .wire (.branch Option.isSome (.push .saved (·.getD false) (tsGoto .reversePayload))
      (tsGoto (.discard true)))
  | .print => tsPop .saved (.branch Option.isSome (.push .wire (·.getD false) (tsGoto .print)) .halt)

private abbrev trimSuffixTM : FinTM2 where
  K := TrimSuffixStack
  k₀ := .wire
  k₁ := .wire
  Γ := fun _ => Bool
  Λ := TrimSuffixPhase
  main := .length
  σ := Option Bool
  initialState := none
  m := trimSuffixProgram

private def tsStacks (wire fieldCount suffixCount saved : Word) : TrimSuffixStack → Word
  | .wire => wire
  | .fieldCount => fieldCount
  | .suffixCount => suffixCount
  | .saved => saved

private theorem ts_set_wire (w f s r v : Word) :
    update (tsStacks w f s r) .wire v = tsStacks v f s r := by funext k; cases k <;> rfl
private theorem ts_set_field (w f s r v : Word) :
    update (tsStacks w f s r) .fieldCount v = tsStacks w v s r := by funext k; cases k <;> rfl
private theorem ts_set_suffix (w f s r v : Word) :
    update (tsStacks w f s r) .suffixCount v = tsStacks w f v r := by funext k; cases k <;> rfl
private theorem ts_set_saved (w f s r v : Word) :
    update (tsStacks w f s r) .saved v = tsStacks w f s v := by funext k; cases k <;> rfl

private abbrev tsAt (phase : TrimSuffixPhase) (cache : Option Bool) (w f s r : Word) : TrimSuffixCfg :=
  ⟨some phase, cache, tsStacks w f s r⟩

private abbrev tsRun : Option TrimSuffixCfg → Option TrimSuffixCfg := fun cfg => cfg.bind trimSuffixTM.step

private theorem ts_run_after {a b c : TrimSuffixCfg} {n : ℕ}
    (hab : trimSuffixTM.step a = some b) (hbc : tsRun^[n] (some b) = some c) :
    tsRun^[n + 1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change tsRun^[n] (trimSuffixTM.step a) = some c
  rwa [hab]

private theorem ts_read_length (n : ℕ) (w field suffix : Word) (cache : Option Bool) :
    tsRun^[n + 1] (some (tsAt .length cache (List.replicate n true ++ false :: w) field suffix [])) =
      some (tsAt (.discard false) (some false) w (List.replicate n true ++ field) (List.replicate n true ++ suffix) []) := by
  induction n generalizing field suffix cache with
  | zero =>
    change some (TM2.stepAux (trimSuffixProgram .length) _ _) = _
    simp [trimSuffixProgram, tsPop, tsGoto, TM2.stepAux, tsStacks, ts_set_wire]
  | succ n ih =>
    let tail := List.replicate n true ++ false :: w
    have h : trimSuffixTM.step (tsAt .length cache (true :: tail) field suffix []) =
        some (tsAt .length (some true) tail (true :: field) (true :: suffix) []) := by
      change some (TM2.stepAux (trimSuffixProgram .length) _ _) = _
      simp [trimSuffixProgram, tsPop, tsGoto, TM2.stepAux, tsStacks, ts_set_wire, ts_set_field, ts_set_suffix]
    apply ts_run_after h
    simpa only [tail, List.replicate_succ', List.append_assoc, List.singleton_append] using
      ih (true :: field) (true :: suffix) (some true)

private theorem ts_discard_field (field w suffix : Word) (cache : Option Bool) :
    tsRun^[field.length + 1] (some (tsAt (.discard false) cache (field ++ w) (List.replicate field.length true) suffix [])) =
      some (tsAt .reversePayload none w [] suffix []) := by
  induction field generalizing cache with
  | nil =>
    change some (TM2.stepAux (trimSuffixProgram (.discard false)) _ _) = _
    simp [trimSuffixProgram, tsPop, tsGoto, TM2.stepAux, tsStacks, ts_set_field]
  | cons b field ih =>
    have h : trimSuffixTM.step (tsAt (.discard false) cache (b :: (field ++ w))
        (true :: List.replicate field.length true) suffix []) =
        some (tsAt (.discard false) (some b) (field ++ w) (List.replicate field.length true) suffix []) := by
      change some (TM2.stepAux (trimSuffixProgram (.discard false)) _ _) = _
      simp [trimSuffixProgram, tsPop, tsGoto, TM2.stepAux, tsStacks, ts_set_wire, ts_set_field]
    simp only [List.length_cons, List.replicate_succ, List.cons_append]
    exact ts_run_after h (ih (some b))

private theorem ts_reverse_runs (w suffix saved : Word) (cache : Option Bool) :
    tsRun^[w.length + 1] (some (tsAt .reversePayload cache w [] suffix saved)) =
      some (tsAt (.discard true) none [] [] suffix (w.reverse ++ saved)) := by
  induction w generalizing saved cache with
  | nil =>
    change some (TM2.stepAux (trimSuffixProgram .reversePayload) _ _) = _
    simp [trimSuffixProgram, tsPop, tsGoto, TM2.stepAux, tsStacks, ts_set_wire]
  | cons b w ih =>
    have h : trimSuffixTM.step (tsAt .reversePayload cache (b :: w) [] suffix saved) =
        some (tsAt .reversePayload (some b) w [] suffix (b :: saved)) := by
      change some (TM2.stepAux (trimSuffixProgram .reversePayload) _ _) = _
      simp [trimSuffixProgram, tsPop, tsGoto, TM2.stepAux, tsStacks, ts_set_wire, ts_set_saved]
    apply ts_run_after h
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using ih (b :: saved) (some b)

private theorem ts_discard_suffix (suffix rest : Word) (cache : Option Bool) :
    tsRun^[suffix.length + 1]
      (some (tsAt (.discard true) cache [] [] (List.replicate suffix.length true) (suffix ++ rest))) =
      some (tsAt .print none [] [] [] rest) := by
  induction suffix generalizing cache with
  | nil =>
    change some (TM2.stepAux (trimSuffixProgram (.discard true)) _ _) = _
    simp [trimSuffixProgram, tsPop, tsGoto, TM2.stepAux, tsStacks, ts_set_suffix]
  | cons b suffix ih =>
    have h : trimSuffixTM.step (tsAt (.discard true) cache [] [] (true :: List.replicate suffix.length true)
        (b :: (suffix ++ rest))) =
        some (tsAt (.discard true) (some b) [] [] (List.replicate suffix.length true) (suffix ++ rest)) := by
      change some (TM2.stepAux (trimSuffixProgram (.discard true)) _ _) = _
      simp [trimSuffixProgram, tsPop, tsGoto, TM2.stepAux, tsStacks, ts_set_suffix, ts_set_saved]
    simp only [List.length_cons, List.replicate_succ, List.cons_append]
    exact ts_run_after h (ih (some b))

private theorem ts_print_runs (w saved : Word) (cache : Option Bool) :
    tsRun^[saved.length + 1] (some (tsAt .print cache w [] [] saved)) =
      some (haltList trimSuffixTM (saved.reverse ++ w)) := by
  induction saved generalizing w cache with
  | nil =>
    change some (TM2.stepAux (trimSuffixProgram .print) _ _) = _
    simp only [trimSuffixProgram, tsPop, TM2.stepAux, tsStacks, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, ts_set_saved, List.reverse_nil, List.nil_append]
    have hs : (haltList trimSuffixTM w).stk = tsStacks w [] [] [] := by funext k; cases k <;> rfl
    exact congrArg (fun stk => some (⟨none, none, stk⟩ : TrimSuffixCfg)) hs.symm
  | cons b saved ih =>
    have h : trimSuffixTM.step (tsAt .print cache w [] [] (b :: saved)) =
        some (tsAt .print (some b) (b :: w) [] [] saved) := by
      change some (TM2.stepAux (trimSuffixProgram .print) _ _) = _
      simp [trimSuffixProgram, tsPop, tsGoto, TM2.stepAux, tsStacks, ts_set_wire, ts_set_saved]
    apply ts_run_after h
    exact (ih (b :: w) (some b)).trans (by rw [List.reverse_cons, List.append_assoc, List.singleton_append]; rfl)

private noncomputable def trimSuffixMachine : PolyMachine where
  tm := trimSuffixTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  timeBound := Polynomial.C 2 * Polynomial.X + Polynomial.C 3

/-- Remove a suffix of the length given by the first field. The operation
uses only its length, so the field may also contain the suffix itself. -/
private theorem trim_suffix_machine_computes (marker start suffix : Word) (hWidth : marker.length = suffix.length) :
    trimSuffixMachine.computes (slackContextWord marker (start ++ suffix)) start := by
  let w := slackContextWord marker (start ++ suffix)
  let steps := start.length + 1 + (suffix.length + 1) + ((start ++ suffix).length + 1) +
    (marker.length + 1) + (marker.length + 1)
  refine ⟨⟨⟨steps, ?_⟩, ?_⟩⟩
  · have hi : initList trimSuffixTM w = tsAt .length none w [] [] [] := by
      have hh : (initList trimSuffixTM w).stk = tsStacks w [] [] [] := by funext k; cases k <;> rfl
      exact congrArg (fun stk => (⟨some .length, none, stk⟩ : TrimSuffixCfg)) hh
    have h₁ := ts_read_length marker.length (marker ++ (start ++ suffix)) [] [] none
    have h₂ := ts_discard_field marker (start ++ suffix) (List.replicate marker.length true) (some false)
    have h₃ := ts_reverse_runs (start ++ suffix) (List.replicate marker.length true) [] none
    have h₄ := ts_discard_suffix suffix.reverse start.reverse none
    have h₅ := ts_print_runs [] start.reverse none
    simp only [List.append_nil] at h₁ h₃ h₅
    simp only [List.reverse_append] at h₃
    simp only [List.length_reverse, List.reverse_reverse] at h₄ h₅
    rw [← hWidth] at h₄
    change tsRun^[steps] (some (initList trimSuffixTM (w.map (Equiv.refl Bool).symm))) =
      some (haltList trimSuffixTM (start.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, hi, steps]
    change tsRun^[_] (some (tsAt .length none
      (List.replicate marker.length true ++ false :: (marker ++ (start ++ suffix))) [] [] [])) = _
    have ht : start.length + 1 + (suffix.length + 1) =
        start.length + 1 + (marker.length + 1) := by rw [hWidth]
    rw [ht, Function.iterate_add_apply, h₁, Function.iterate_add_apply, h₂, Function.iterate_add_apply, h₃,
      Function.iterate_add_apply, h₄]
    exact h₅
  · have hw := slack_context_word_length marker (start ++ suffix)
    change w.length = _ at hw
    simp only [trimSuffixMachine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change steps ≤ 2 * w.length + 3
    dsimp only [steps]
    simp only [List.length_append] at hw ⊢
    omega

private theorem nat_word_append_context (n : ℕ) (tail : Word) :
    natWord n ++ tail = slackContextWord (Computability.encodeNat n) tail := by
  simp only [natWord, slackContextWord, List.append_assoc, List.cons_append, List.nil_append]

private noncomputable def dropEncodedEdgeMachine : PolyMachine :=
  composePolyMachines takeFramePayloadMachine takeFramePayloadMachine

private theorem drop_encoded_edge_machine_computes (edge : ℕ × ℕ) (tail : Word) :
    dropEncodedEdgeMachine.computes (encodeEdgeWord edge ++ tail) tail := by
  have he : encodeEdgeWord edge ++ tail =
      slackContextWord (Computability.encodeNat edge.1) (slackContextWord (Computability.encodeNat edge.2) tail) := by
    rw [encodeEdgeWord, List.append_assoc, nat_word_append_context, nat_word_append_context]
  rw [he]
  exact compose_poly_machines_computes _ _ _ _ _
    (take_frame_payload_computes (Computability.encodeNat edge.1) (slackContextWord (Computability.encodeNat edge.2) tail))
    (take_frame_payload_computes (Computability.encodeNat edge.2) tail)

private def graphEdgeEndpoints (G : Instance) : List (ℕ × ℕ) :=
  (slackGraphData G).freeEdges ++ (slackGraphData G).candidateEdges

private theorem graph_edge_endpoints_length (G : Instance) :
    (graphEdgeEndpoints G).length = G.f + G.m := by
  simp only [graphEdgeEndpoints, slackGraphData, List.length_append, List.length_ofFn]

private theorem encoded_edges_length (edges : List (ℕ × ℕ)) : edges.length ≤ (edges.flatMap encodeEdgeWord).length := by
  induction edges with
  | nil => exact le_rfl
  | cons p edges ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append, encodeEdgeWord, nat_word_length]
    omega

private theorem graph_word_fields (G : Instance) (rest : Word) :
    graphWord G ++ rest =
      shoreSelectorIndex G.n ++ (natWord G.f ++ (natWord G.m ++ ((graphEdgeEndpoints G).flatMap encodeEdgeWord ++ rest))) := by
  let encode (p : Fin G.n × Fin G.n) := natWord p.1.val ++ natWord p.2.val
  have hFields (k : ℕ) (e : Fin k → Fin G.n × Fin G.n) :
      (List.ofFn e).flatMap encode =
        (List.ofFn (fun i => ((e i).1.val, (e i).2.val))).flatMap encodeEdgeWord := by
    change _ = (List.ofFn ((fun p : Fin G.n × Fin G.n => (p.1.val, p.2.val)) ∘ e)).flatMap encodeEdgeWord
    rw [← List.map_ofFn, List.flatMap_map]
    rfl
  change ((List.replicate G.n true ++ [false] ++ natWord G.f ++ natWord G.m ++
    (List.ofFn G.free).flatMap encode ++ (List.ofFn G.link).flatMap encode) ++ rest) = _
  rw [hFields G.f G.free, hFields G.m G.link]
  simp only [shoreSelectorIndex, graphEdgeEndpoints, slackGraphData, List.flatMap_append, List.append_assoc]

private noncomputable def binaryCountEntriesMachine : PolyMachine :=
  composePolyMachines boundedBinaryIndexMachine unaryLookupEntriesMachine

private theorem binary_count_entries_machine_computes (n : ℕ) (body : Word) (h : n ≤ body.length) :
    binaryCountEntriesMachine.computes (natWord n ++ body) (wordBatch (List.replicate n ([] : Word))) := by
  have hCount := unary_lookup_entries_machine_computes n body
  rw [← word_batch_empty_entries] at hCount
  exact compose_poly_machines_computes _ _ _ _ _ (bounded_binary_index_machine_computes n body h) hCount

private noncomputable def paidCountEntriesMachine : PolyMachine :=
  composePolyMachines takeFramePayloadMachine binaryCountEntriesMachine

private theorem paid_count_entries_machine_computes (f m : ℕ) (body : Word) (hm : m ≤ body.length) :
    paidCountEntriesMachine.computes (natWord f ++ (natWord m ++ body)) (wordBatch (List.replicate m ([] : Word))) := by
  rw [nat_word_append_context f]
  exact compose_poly_machines_computes _ _ _ _ _
    (take_frame_payload_computes (Computability.encodeNat f) (natWord m ++ body))
    (binary_count_entries_machine_computes m body hm)

private noncomputable def prepareEdgeSkipMachine : PolyMachine :=
  let counts := composePolyMachines (pairOutputMachine binaryCountEntriesMachine paidCountEntriesMachine) stripPrefixMachine
  pairOutputMachine dropEncodedEdgeMachine counts

private theorem prepare_edge_skip_machine_computes (f m : ℕ) (body : Word) (hf : f ≤ body.length) (hm : m ≤ body.length) :
    prepareEdgeSkipMachine.computes (natWord f ++ (natWord m ++ body))
      (slackContextWord body (wordBatch (List.replicate (f + m) ([] : Word)))) := by
  have hFree := binary_count_entries_machine_computes f (natWord m ++ body) (by rw [List.length_append]; omega)
  have hPaid := paid_count_entries_machine_computes f m body hm
  let left := wordBatch (List.replicate f ([] : Word))
  let right := wordBatch (List.replicate m ([] : Word))
  have hBoth := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hFree hPaid)
    (strip_prefix_machine_computes left right)
  have hEntries : left ++ right = wordBatch (List.replicate (f + m) ([] : Word)) := by
    simp only [left, right, word_batch_empty_entries]
    rw [List.replicate_add]
  rw [hEntries] at hBoth
  have hBody := drop_encoded_edge_machine_computes (f, m) body
  simp only [encodeEdgeWord, List.append_assoc] at hBody
  exact pair_output_machine_computes _ _ _ _ _ hBody hBoth

private noncomputable def prepareGraphEdgeSkipMachine : PolyMachine :=
  composePolyMachines dropUnaryHeaderMachine prepareEdgeSkipMachine

private theorem prepare_graph_edge_skip_machine_computes (G : Instance) (rest : Word) :
    prepareGraphEdgeSkipMachine.computes (graphWord G ++ rest)
      (slackContextWord ((graphEdgeEndpoints G).flatMap encodeEdgeWord ++ rest)
        (wordBatch (List.replicate (G.f + G.m) ([] : Word)))) := by
  let edges := graphEdgeEndpoints G
  let body := edges.flatMap encodeEdgeWord ++ rest
  have hSize : G.f + G.m ≤ body.length := by
    have h := encoded_edges_length edges
    rw [show edges.length = G.f + G.m from graph_edge_endpoints_length G] at h
    simp only [body, List.length_append]
    omega
  have hHeader := drop_unary_header_machine_computes G.n (natWord G.f ++ (natWord G.m ++ body))
  have hInput := graph_word_fields G rest
  change graphWord G ++ rest = shoreSelectorIndex G.n ++ (natWord G.f ++ (natWord G.m ++ body)) at hInput
  rw [← hInput] at hHeader
  have hPrep := prepare_edge_skip_machine_computes G.f G.m body (by omega) (by omega)
  exact compose_poly_machines_computes _ _ _ _ _ hHeader hPrep

private noncomputable def graphSuffixMachine : PolyMachine :=
  composePolyMachines prepareGraphEdgeSkipMachine (wordFoldMachine (recordDropStepMachine dropEncodedEdgeMachine))

/-- Skip the graph's delimiters and precisely the edge records named by
its two counts. The guide and all following fields remain on the wire. -/
private theorem graph_suffix_machine_computes (G : Instance) (rest : Word) :
    graphSuffixMachine.computes (graphWord G ++ rest) rest := by
  let edges := graphEdgeEndpoints G
  have hEdges : G.f + G.m = edges.length := (graph_edge_endpoints_length G).symm
  have hTrace := record_skip_trace dropEncodedEdgeMachine encodeEdgeWord drop_encoded_edge_machine_computes
    edges rest (G.f + G.m) hEdges.le
  rw [List.drop_eq_nil_of_le hEdges.ge] at hTrace
  have hSkip := word_fold_machine_computes_nonincreasing _ _ _ _ hTrace
  simp only [List.flatMap_nil, List.nil_append] at hSkip
  exact compose_poly_machines_computes _ _ _ _ _ (prepare_graph_edge_skip_machine_computes G rest) hSkip

private noncomputable def graphPaidEntriesMachine : PolyMachine :=
  composePolyMachines dropUnaryHeaderMachine paidCountEntriesMachine

private theorem graph_paid_entries_machine_computes (G : Instance) (rest : Word) :
    graphPaidEntriesMachine.computes (graphWord G ++ rest) (wordBatch (List.replicate G.m ([] : Word))) := by
  let body := (graphEdgeEndpoints G).flatMap encodeEdgeWord ++ rest
  have hCount := encoded_edges_length (graphEdgeEndpoints G)
  rw [graph_edge_endpoints_length] at hCount
  have hm : G.m ≤ body.length := by simp only [body, List.length_append]; omega
  have hHeader := drop_unary_header_machine_computes G.n (natWord G.f ++ (natWord G.m ++ body))
  have hInput := graph_word_fields G rest
  change graphWord G ++ rest = shoreSelectorIndex G.n ++ (natWord G.f ++ (natWord G.m ++ body)) at hInput
  rw [← hInput] at hHeader
  exact compose_poly_machines_computes _ _ _ _ _ hHeader (paid_count_entries_machine_computes G.f G.m body hm)

private noncomputable def slackInputAfterGuideMachine : PolyMachine :=
  let prepare := pairOutputMachine graphSuffixMachine graphPaidEntriesMachine
  composePolyMachines prepare (wordFoldMachine (recordDropStepMachine dropRationalMachine))

private theorem slack_input_after_guide_machine_computes (G : Instance) (x : Point G) (rest : Word) :
    slackInputAfterGuideMachine.computes (graphWord G ++ (pointWord x ++ rest)) rest := by
  let tail := pointWord x ++ rest
  have hGraph := graph_suffix_machine_computes G tail
  have hEntries := graph_paid_entries_machine_computes G tail
  have hTrace := record_skip_trace dropRationalMachine ratWord drop_rational_machine_computes (List.ofFn x) rest G.m
    (by rw [List.length_ofFn])
  rw [List.drop_eq_nil_of_le (by rw [List.length_ofFn])] at hTrace
  have hSkip := word_fold_machine_computes_nonincreasing _ _ _ _ hTrace
  simp only [List.flatMap_nil, List.nil_append] at hSkip
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hGraph hEntries) hSkip

private noncomputable def slackInputGuideMachine : PolyMachine :=
  composePolyMachines (pairOutputMachine slackInputAfterGuideMachine graphSuffixMachine) trimSuffixMachine

private theorem slack_input_guide_machine_computes (G : Instance) (x : Point G) (rest : Word) :
    slackInputGuideMachine.computes (graphWord G ++ (pointWord x ++ rest)) (pointWord x) :=
  compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (slack_input_after_guide_machine_computes G x rest)
      (graph_suffix_machine_computes G (pointWord x ++ rest)))
    (trim_suffix_machine_computes rest (pointWord x) rest rfl)

private noncomputable def slackInputGraphMachine : PolyMachine :=
  composePolyMachines (composePolyMachines (framePolyMachine graphSuffixMachine false) swapFrameMachine) trimSuffixMachine

private theorem slack_input_graph_machine_computes (G : Instance) (rest : Word) :
    slackInputGraphMachine.computes (graphWord G ++ rest) (graphWord G) :=
  compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _
      (frame_machine_retains_input graphSuffixMachine (graphWord G ++ rest) rest (graph_suffix_machine_computes G rest))
      (swap_frame_machine_computes (graphWord G ++ rest) rest))
    (trim_suffix_machine_computes rest (graphWord G) rest rfl)

private noncomputable def splitSlackRecoveryInputMachine : PolyMachine :=
  let graphAndShore := pairOutputMachine slackInputGraphMachine slackInputAfterGuideMachine
  let guide := composePolyMachines keepFrameContextMachine slackInputGuideMachine
  let inputs := composePolyMachines keepFrameContextMachine graphAndShore
  let table := pairOutputMachine guide takeFramePayloadMachine
  pairOutputMachine inputs table

/-- Separate the graph and target shore from the guide and LP assignment.
The machine preserves the serialized assignment exactly. -/
private theorem split_slack_recovery_input_machine_computes (G : Instance) (x : Point G) (Z : Shore G) (body : Word) :
    splitSlackRecoveryInputMachine.computes (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) body)
      (slackContextWord (slackContextWord (graphWord G) (shoreWord Z))
        (slackContextWord (pointWord x) body)) := by
  let guideInput := graphWord G ++ (pointWord x ++ shoreWord Z)
  have hContext := keep_frame_context_machine_computes guideInput body
  have hPayload := take_frame_payload_computes guideInput body
  have hGraph := slack_input_graph_machine_computes G (pointWord x ++ shoreWord Z)
  have hShore := slack_input_after_guide_machine_computes G x (shoreWord Z)
  have hGuide := slack_input_guide_machine_computes G x (shoreWord Z)
  rw [List.append_assoc]
  exact pair_output_machine_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hContext (pair_output_machine_computes _ _ _ _ _ hGraph hShore))
    (pair_output_machine_computes _ _ _ _ _ (compose_poly_machines_computes _ _ _ _ _ hContext hGuide) hPayload)

private noncomputable def takeEncodedNatMachine : PolyMachine :=
  composePolyMachines keepFrameContextMachine batchEntryMachine

private theorem take_encoded_nat_machine_computes (n : ℕ) (tail : Word) :
    takeEncodedNatMachine.computes (natWord n ++ tail) (natWord n) := by
  rw [nat_word_append_context]
  have h := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (Computability.encodeNat n) tail)
    (batch_entry_machine_computes (Computability.encodeNat n))
  have hOut : batchEntryWord (Computability.encodeNat n) = natWord n := by
    simp only [batchEntryWord, natWord, List.append_assoc, List.singleton_append]
  rw [hOut] at h
  exact h

private noncomputable def graphDimensionsMachine : PolyMachine :=
  let counts := pairOutputMachine takeEncodedNatMachine (composePolyMachines takeFramePayloadMachine takeEncodedNatMachine)
  pairOutputMachine unaryLookupEntriesMachine (composePolyMachines dropUnaryHeaderMachine counts)

private theorem graph_dimensions_machine_computes (G : Instance) (rest : Word) :
    graphDimensionsMachine.computes (graphWord G ++ rest)
      (slackContextWord (List.replicate G.n false) (slackContextWord (natWord G.f) (natWord G.m))) := by
  let tail := (graphEdgeEndpoints G).flatMap encodeEdgeWord ++ rest
  let inner := natWord G.m ++ tail
  let fields := natWord G.f ++ inner
  have hInput : graphWord G ++ rest = shoreSelectorIndex G.n ++ fields := graph_word_fields G rest
  rw [hInput]
  have hFree := take_encoded_nat_machine_computes G.f inner
  have hPaid := take_encoded_nat_machine_computes G.m tail
  have hFirst := take_frame_payload_computes (Computability.encodeNat G.f) inner
  rw [← nat_word_append_context] at hFirst
  exact pair_output_machine_computes _ _ _ _ _ (unary_lookup_entries_machine_computes G.n fields)
    (compose_poly_machines_computes _ _ _ _ _ (drop_unary_header_machine_computes G.n fields)
      (pair_output_machine_computes _ _ _ _ _ hFree (compose_poly_machines_computes _ _ _ _ _ hFirst hPaid)))

private noncomputable def takeEncodedEdgeMachine : PolyMachine :=
  composePolyMachines (pairOutputMachine takeEncodedNatMachine (composePolyMachines takeFramePayloadMachine takeEncodedNatMachine))
    stripPrefixMachine

private theorem take_encoded_edge_machine_computes (edge : ℕ × ℕ) (rest : Word) :
    takeEncodedEdgeMachine.computes (encodeEdgeWord edge ++ rest) (encodeEdgeWord edge) := by
  simp only [encodeEdgeWord, List.append_assoc]
  have hDrop := take_frame_payload_computes (Computability.encodeNat edge.1) (natWord edge.2 ++ rest)
  rw [← nat_word_append_context] at hDrop
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (take_encoded_nat_machine_computes edge.1 (natWord edge.2 ++ rest))
      (compose_poly_machines_computes _ _ _ _ _ hDrop (take_encoded_nat_machine_computes edge.2 rest)))
    (strip_prefix_machine_computes (natWord edge.1) (natWord edge.2))

private noncomputable def encodedEdgeLookupMachine : PolyMachine :=
  composePolyMachines (composePolyMachines prepareIndexedLookupMachine
    (wordFoldMachine (recordDropStepMachine dropEncodedEdgeMachine))) takeEncodedEdgeMachine

private theorem encoded_edge_lookup_machine_computes (edges : List (ℕ × ℕ)) (i : ℕ) (hi : i < edges.length) :
    encodedEdgeLookupMachine.computes (natWord i ++ edges.flatMap encodeEdgeWord) (encodeEdgeWord edges[i]) := by
  have hPrep := prepare_indexed_lookup_machine_computes i (edges.flatMap encodeEdgeWord) (hi.le.trans (encoded_edges_length edges))
  have hTrace := record_skip_trace dropEncodedEdgeMachine encodeEdgeWord drop_encoded_edge_machine_computes edges [] i hi.le
  simp only [List.append_nil, List.drop_eq_getElem_cons hi, List.flatMap_cons] at hTrace
  have hDrop := word_fold_machine_computes_nonincreasing _ _ _ _ hTrace
  exact compose_poly_machines_computes _ _ _ _ _ (compose_poly_machines_computes _ _ _ _ _ hPrep hDrop)
    (take_encoded_edge_machine_computes edges[i] ((edges.drop (i + 1)).flatMap encodeEdgeWord))

private noncomputable def graphEdgeTableMachine : PolyMachine :=
  composePolyMachines dropUnaryHeaderMachine dropEncodedEdgeMachine

private theorem graph_edge_table_machine_computes (G : Instance) :
    graphEdgeTableMachine.computes (graphWord G) ((graphEdgeEndpoints G).flatMap encodeEdgeWord) := by
  let table := (graphEdgeEndpoints G).flatMap encodeEdgeWord
  let fields := natWord G.f ++ (natWord G.m ++ table)
  have hInput : graphWord G = shoreSelectorIndex G.n ++ fields := by
    simpa only [List.append_nil] using graph_word_fields G []
  have hDrop := drop_encoded_edge_machine_computes (G.f, G.m) table
  simp only [encodeEdgeWord, List.append_assoc] at hDrop
  rw [hInput]
  exact compose_poly_machines_computes _ _ _ _ _ (drop_unary_header_machine_computes G.n fields) hDrop

private theorem graph_edge_endpoint_get_some (G : Instance) (edge : Edge G) :
    (graphEdgeEndpoints G)[slackPhysicalEdgeOffset edge]? = some ((G.ends edge).1.val, (G.ends edge).2.val) := by
  cases edge with
  | inl e =>
    have h : e.val < (slackGraphData G).freeEdges.length := by
      simpa only [slackGraphData, List.length_ofFn] using e.isLt
    rw [graphEdgeEndpoints, slackPhysicalEdgeOffset, List.getElem?_append_left h, List.getElem?_eq_getElem h]
    simp only [slackGraphData, List.getElem_ofFn, Fin.eta]
    rfl
  | inr e =>
    have hLeft : (slackGraphData G).freeEdges.length = G.f := List.length_ofFn
    have hRight : e.val < (slackGraphData G).candidateEdges.length := by
      simpa only [slackGraphData, List.length_ofFn] using e.isLt
    rw [graphEdgeEndpoints, slackPhysicalEdgeOffset, List.getElem?_append_right (by rw [hLeft]; omega), hLeft,
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem hRight]
    simp only [slackGraphData, List.getElem_ofFn, Fin.eta]
    rfl

private noncomputable def graphEdgeLookupMachine : PolyMachine :=
  let table := composePolyMachines takeFramePayloadMachine graphEdgeTableMachine
  let query := composePolyMachines (pairOutputMachine takeEncodedNatMachine table) stripPrefixMachine
  composePolyMachines query encodedEdgeLookupMachine

/-- Recover both endpoints of the given physical edge label from the
encoded graph. Free and purchasable labels occupy consecutive ranges. -/
private theorem graph_edge_lookup_machine_computes (G : Instance) (edge : Edge G) :
    graphEdgeLookupMachine.computes (natWord (slackPhysicalEdgeOffset edge) ++ graphWord G)
      (encodeEdgeWord ((G.ends edge).1.val, (G.ends edge).2.val)) := by
  let i := slackPhysicalEdgeOffset edge
  have hInput := take_frame_payload_computes (Computability.encodeNat i) (graphWord G)
  rw [← nat_word_append_context] at hInput
  have hTable := compose_poly_machines_computes _ _ _ _ _ hInput (graph_edge_table_machine_computes G)
  have hQuery := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (take_encoded_nat_machine_computes i (graphWord G)) hTable)
    (strip_prefix_machine_computes (natWord i) ((graphEdgeEndpoints G).flatMap encodeEdgeWord))
  obtain ⟨hIndex, hValue⟩ := List.getElem?_eq_some_iff.mp (graph_edge_endpoint_get_some G edge)
  have hRead := encoded_edge_lookup_machine_computes (graphEdgeEndpoints G) i hIndex
  rw [hValue] at hRead
  exact compose_poly_machines_computes _ _ _ _ _ hQuery hRead

private noncomputable def shoreInsideVertexWordsMachine : PolyMachine :=
  composePolyMachines insideIndexMachine encodeBinaryRanksMachine

private theorem shore_inside_vertex_words_machine_computes {n : ℕ} (Z : Finset (Fin n)) :
    shoreInsideVertexWordsMachine.computes (vertexMask Z)
      (wordBatch ((shoreInsidePositions Z).map fun z => natWord z.val)) := by
  have hInside := inside_index_machine_computes (vertexMask Z)
  rw [inside_index_words_vertex_mask] at hInside
  have hBinary := encode_binary_ranks_machine_computes ((shoreInsidePositions Z).map fun z => z.val)
  simp only [List.map_map, Function.comp_def] at hBinary
  exact compose_poly_machines_computes _ _ _ _ _ hInside hBinary

private noncomputable def shoreOutsideVertexWordsMachine : PolyMachine :=
  composePolyMachines (composePolyMachines batchEntryMachine overlapComplementMachine) shoreInsideVertexWordsMachine

private theorem shore_outside_vertex_words_machine_computes {n : ℕ} (Z : Finset (Fin n)) :
    shoreOutsideVertexWordsMachine.computes (vertexMask Z)
      (wordBatch ((shoreOutsidePositions Z).map fun s => natWord s.val)) := by
  have hEntry := batch_entry_machine_computes (vertexMask Z)
  have hFrame : batchEntryWord (vertexMask Z) = slackContextWord (vertexMask Z) [] := by
    simp only [batchEntryWord, slackContextWord, List.append_nil]
  rw [hFrame] at hEntry
  have hOutside := shore_inside_vertex_words_machine_computes Zᶜ
  have hPositions : shoreInsidePositions Zᶜ = shoreOutsidePositions Z := by
    simp only [shoreInsidePositions, shoreOutsidePositions, Finset.mem_compl]
  rw [hPositions] at hOutside
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hEntry (overlap_complement_machine_computes Z []))
    hOutside

private noncomputable def shoreInsidePairPrefixesMachine : PolyMachine :=
  composePolyMachines shoreInsideVertexWordsMachine (batchMachine framedBatchEntryMachine)

private theorem shore_inside_pair_prefixes_machine_computes {n : ℕ} (Z : Finset (Fin n)) :
    shoreInsidePairPrefixesMachine.computes (vertexMask Z)
      (wordBatch ((shoreInsidePositions Z).map fun z => batchEntryWord (natWord z.val))) := by
  let input (z : Fin n) := natWord z.val
  let output (z : Fin n) := batchEntryWord (batchEntryWord (natWord z.val))
  have hBatch := batch_machine_on_entries framedBatchEntryMachine (shoreInsidePositions Z) input output (fun z _ =>
    compose_poly_machines_computes _ _ _ _ _ (batch_entry_machine_computes (natWord z.val))
      (batch_entry_machine_computes (batchEntryWord (natWord z.val))))
  have hOut : (shoreInsidePositions Z).flatMap output =
      wordBatch ((shoreInsidePositions Z).map fun z => batchEntryWord (natWord z.val)) := by
    simp only [wordBatch, List.flatMap_map, output]
  rw [hOut] at hBatch
  exact compose_poly_machines_computes _ _ _ _ _ (shore_inside_vertex_words_machine_computes Z) hBatch

private def shorePairIndicesWord {n : ℕ} (Z : Finset (Fin n)) : Word :=
  wordBatch ((slackFlowShorePairs Z).map fun p => natWord p.1.val ++ natWord p.2.val)

private noncomputable def shorePairIndicesMachine : PolyMachine :=
  let query := pairOutputMachine shoreOutsideVertexWordsMachine shoreInsidePairPrefixesMachine
  composePolyMachines (composePolyMachines query sharedBatchMachine) (batchMachine prefixBatchMachine)

/-- Enumerate the ordered inside/outside vertex pairs in the same order
as the least-slack certificate decoder. -/
private theorem shore_pair_indices_machine_computes {n : ℕ} (Z : Finset (Fin n)) :
    shorePairIndicesMachine.computes (vertexMask Z) (shorePairIndicesWord Z) := by
  let inside := shoreInsidePositions Z
  let outside := (shoreOutsidePositions Z).map fun s => natWord s.val
  let queries := inside.map fun z => batchEntryWord (natWord z.val)
  let input (z : Fin n) := slackContextWord (natWord z.val) (wordBatch outside)
  let output (z : Fin n) := wordBatch (outside.map fun w => natWord z.val ++ w)
  have hShare : sharedBatchMachine.computes (slackContextWord (wordBatch outside) (wordBatch queries))
      (wordBatch (inside.map input)) := by
    simpa only [sharedBatchWord, queries, input, List.map_map, Function.comp_def, batchEntryWord, slackContextWord,
      List.append_assoc, List.cons_append] using shared_batch_machine_computes (wordBatch outside) queries
  have hPairs := batch_machine_on_entries prefixBatchMachine inside input output (fun z _ =>
    prefix_batch_machine_computes (natWord z.val) outside)
  have hOut : inside.flatMap output = shorePairIndicesWord Z := by
    simp only [inside, outside, output, shorePairIndicesWord, slackFlowShorePairs, listCartesian,
      shoreInsidePositions, shoreOutsidePositions, wordBatch, List.map_flatMap, List.flatMap_assoc, List.map_map,
      List.flatMap_map, Function.comp_def]
  rw [hOut] at hPairs
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _
      (shore_outside_vertex_words_machine_computes Z) (shore_inside_pair_prefixes_machine_computes Z)) hShare)
    hPairs

private noncomputable def graphEdgeOrdinalsMachine : PolyMachine :=
  let fields := composePolyMachines prepareGraphEdgeSkipMachine takeFramePayloadMachine
  let ticks := mapWordMachine (fun _ => [true]) []
  let ranks := composePolyMachines (composePolyMachines ticks insideIndexMachine) encodeBinaryRanksMachine
  composePolyMachines fields ranks

private theorem graph_edge_ordinals_machine_computes (G : Instance) :
    graphEdgeOrdinalsMachine.computes (graphWord G)
      (wordBatch ((List.range (graphEdgeEndpoints G).length).map natWord)) := by
  let n := (graphEdgeEndpoints G).length
  have hCount : G.f + G.m = n := (graph_edge_endpoints_length G).symm
  have hPrepare := prepare_graph_edge_skip_machine_computes G []
  simp only [List.append_nil, hCount] at hPrepare
  have hTake := take_frame_payload_computes ((graphEdgeEndpoints G).flatMap encodeEdgeWord)
    (wordBatch (List.replicate n ([] : Word)))
  have hFields := compose_poly_machines_computes _ _ _ _ _ hPrepare hTake
  rw [word_batch_empty_entries] at hFields
  have hTicks := map_word_machine_computes (fun _ => [true]) [] (List.replicate n false)
  have he : (List.replicate n false).flatMap (fun _ => [true]) = List.replicate n true := by
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, List.flatMap_cons, List.singleton_append, ih]
  rw [List.append_nil, he] at hTicks
  have hRanks := inside_index_machine_computes (List.replicate n true)
  rw [inside_index_words_true_ticks, ← List.range_eq_range'] at hRanks
  exact compose_poly_machines_computes _ _ _ _ _ hFields
    (compose_poly_machines_computes _ _ _ _ _ (compose_poly_machines_computes _ _ _ _ _ hTicks hRanks)
      (encode_binary_ranks_machine_computes (List.range n)))

private noncomputable def graphEdgeBatchMachine : PolyMachine :=
  let jobs := composePolyMachines (pairOutputMachine graphEdgeTableMachine graphEdgeOrdinalsMachine) sharedBatchMachine
  composePolyMachines jobs (batchMachine (composePolyMachines encodedEdgeLookupMachine batchEntryMachine))

/-- Put each physical edge into its own batch entry, preserving free and
purchasable edge order, including labels with identical endpoints. -/
private theorem graph_edge_batch_machine_computes (G : Instance) :
    graphEdgeBatchMachine.computes (graphWord G)
      (wordBatch ((graphEdgeEndpoints G).map encodeEdgeWord)) := by
  let edges := graphEdgeEndpoints G
  let table := edges.flatMap encodeEdgeWord
  let ranks := List.range edges.length
  let input (i : ℕ) := natWord i ++ table
  let out (i : ℕ) := batchEntryWord (encodeEdgeWord (edges[i]?.getD (0, 0)))
  let m := composePolyMachines encodedEdgeLookupMachine batchEntryMachine
  have hShare : sharedBatchMachine.computes (slackContextWord table (wordBatch (ranks.map natWord)))
      (wordBatch (ranks.map input)) := by
    simpa only [sharedBatchWord, input, List.map_map, Function.comp_def] using
      shared_batch_machine_computes table (ranks.map natWord)
  have hEntry (i : ℕ) (hi : i ∈ ranks) : m.computes (input i) (out i) := by
    have hi' : i < edges.length := List.mem_range.mp hi
    have h := compose_poly_machines_computes _ _ _ _ _ (encoded_edge_lookup_machine_computes edges i hi')
      (batch_entry_machine_computes (encodeEdgeWord edges[i]))
    simpa only [m, input, table, out, List.getElem?_eq_getElem hi', Option.getD_some] using h
  have hBatch := batch_machine_on_entries m ranks input out hEntry
  have hOrder : ranks.map (fun i => encodeEdgeWord (edges[i]?.getD (0, 0))) = edges.map encodeEdgeWord := by
    apply List.ext_getElem
    · simp only [ranks, List.length_map, List.length_range]
    · intro i hl hr
      have hi : i < edges.length := by simpa only [List.length_map] using hr
      simp only [List.getElem_map, ranks, List.getElem_range, List.getElem?_eq_getElem hi, Option.getD_some]
  have hOut : ranks.flatMap out = wordBatch (edges.map encodeEdgeWord) := by
    rw [← hOrder]
    simp only [wordBatch, out, List.flatMap_map]
  rw [hOut] at hBatch
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _
      (graph_edge_table_machine_computes G) (graph_edge_ordinals_machine_computes G)) hShare)
    hBatch

private def slackGraphMetadataWord (G : Instance) : Word :=
  slackContextWord (slackContextWord (List.replicate G.n false) (slackContextWord (natWord G.f) (natWord G.m)))
    (wordBatch ((graphEdgeEndpoints G).map encodeEdgeWord))

private noncomputable def slackGraphMetadataMachine : PolyMachine :=
  pairOutputMachine graphDimensionsMachine graphEdgeBatchMachine

private theorem slack_graph_metadata_machine_computes (G : Instance) :
    slackGraphMetadataMachine.computes (graphWord G) (slackGraphMetadataWord G) := by
  have hDimensions := graph_dimensions_machine_computes G []
  rw [List.append_nil] at hDimensions
  exact pair_output_machine_computes _ _ _ _ _ hDimensions (graph_edge_batch_machine_computes G)

private noncomputable def slackGraphAndTargetMetadataMachine : PolyMachine :=
  let graph := composePolyMachines keepFrameContextMachine slackGraphMetadataMachine
  let target := composePolyMachines takeFramePayloadMachine (framePolyMachine shorePairIndicesMachine false)
  pairOutputMachine graph target

private theorem slack_graph_and_target_metadata_machine_computes (G : Instance) (Z : Shore G) :
    slackGraphAndTargetMetadataMachine.computes (slackContextWord (graphWord G) (shoreWord Z))
      (slackContextWord (slackGraphMetadataWord G) (slackContextWord (shoreWord Z) (shorePairIndicesWord Z))) := by
  have hGraph := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (graphWord G) (shoreWord Z)) (slack_graph_metadata_machine_computes G)
  have hTarget := compose_poly_machines_computes _ _ _ _ _
    (take_frame_payload_computes (graphWord G) (shoreWord Z))
    (frame_machine_retains_input shorePairIndicesMachine (shoreWord Z) (shorePairIndicesWord Z)
      (shore_pair_indices_machine_computes Z))
  exact pair_output_machine_computes _ _ _ _ _ hGraph hTarget

private noncomputable def prepareSlackRecoveryMetadataMachine : PolyMachine :=
  composePolyMachines splitSlackRecoveryInputMachine (mapFrameContextMachine slackGraphAndTargetMetadataMachine)

/-- Prepare the graph dimensions, edge records and target pair indices
from the recovery input, retaining the original guide and LP words. -/
private theorem prepare_slack_recovery_metadata_machine_computes (G : Instance) (x : Point G) (Z : Shore G)
    (body : Word) :
    prepareSlackRecoveryMetadataMachine.computes (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) body)
      (slackContextWord
        (slackContextWord (slackGraphMetadataWord G) (slackContextWord (shoreWord Z) (shorePairIndicesWord Z)))
        (slackContextWord (pointWord x) body)) :=
  compose_poly_machines_computes _ _ _ _ _ (split_slack_recovery_input_machine_computes G x Z body)
    (map_frame_context_computes slackGraphAndTargetMetadataMachine _ (slackContextWord (pointWord x) body) _
      (slack_graph_and_target_metadata_machine_computes G Z))

end BoundedWeights.ExactLP
