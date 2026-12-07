module

public import Solution.Optimization.ExactLP.Slack.OverlapReport
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Slack.OverlapReport

/-! # Binary endpoint masks and residual incidence queries -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset
open Function Turing

private def unaryEndpointQueryWord (active : Bool) (index : ℕ) : Word :=
  active :: shoreSelectorIndex index

private inductive EndpointStack
  | wire | offset | out
  deriving DecidableEq

private instance : Fintype EndpointStack where
  elems := {.wire, .offset, .out}
  complete k := by cases k <;> simp

private inductive EndpointPhase
  | flag | index | skip | tail | print
  deriving DecidableEq

private instance : Fintype EndpointPhase where
  elems := {.flag, .index, .skip, .tail, .print}
  complete p := by cases p <;> simp

private abbrev EndpointState := Option Bool × Bool
private abbrev EndpointStmt := TM2.Stmt (fun _ : EndpointStack => Bool) EndpointPhase EndpointState
private abbrev EndpointCfg := TM2.Cfg (fun _ : EndpointStack => Bool) EndpointPhase EndpointState

private def epGoto (p : EndpointPhase) : EndpointStmt := .goto fun _ => p
private def epPop (k : EndpointStack) (q : EndpointStmt) : EndpointStmt :=
  .pop k (fun st b => (b, st.2)) q
private def epPresent (st : EndpointState) : Bool := st.1.isSome
private def epBit (st : EndpointState) : Bool := st.1.getD false

private def endpointMaskProgram : EndpointPhase → EndpointStmt
  | .flag => .pop .wire (fun _ b => (b, b.getD false)) (.branch epPresent (epGoto .index) .halt)
  | .index => epPop .wire (.branch epPresent
      (.branch epBit (.push .offset (fun _ => true) (epGoto .index)) (epGoto .skip)) .halt)
  | .skip => epPop .offset (.branch epPresent
      (epPop .wire (.branch epPresent (.push .out (fun _ => false) (epGoto .skip)) .halt))
      (epPop .wire (.branch epPresent (.push .out Prod.snd (epGoto .tail)) .halt)))
  | .tail => epPop .wire (.branch epPresent (.push .out (fun _ => false) (epGoto .tail)) (epGoto .print))
  | .print => epPop .out (.branch epPresent (.push .wire epBit (epGoto .print)) (.load (fun _ => (none, false)) .halt))

private abbrev endpointMaskTM : FinTM2 where
  K := EndpointStack
  k₀ := .wire
  k₁ := .wire
  Γ := fun _ => Bool
  Λ := EndpointPhase
  main := .flag
  σ := EndpointState
  initialState := (none, false)
  m := endpointMaskProgram

private def epStacks (wire offset out : Word) : EndpointStack → Word
  | .wire => wire
  | .offset => offset
  | .out => out

private theorem ep_set_wire (w i o v : Word) :
    update (epStacks w i o) .wire v = epStacks v i o := by funext k; cases k <;> rfl
private theorem ep_set_offset (w i o v : Word) :
    update (epStacks w i o) .offset v = epStacks w v o := by funext k; cases k <;> rfl
private theorem ep_set_out (w i o v : Word) :
    update (epStacks w i o) .out v = epStacks w i v := by funext k; cases k <;> rfl

private abbrev epAt (phase : EndpointPhase) (cache : Option Bool) (active : Bool) (w i o : Word) : EndpointCfg :=
  ⟨some phase, (cache, active), epStacks w i o⟩

private abbrev epRun : Option EndpointCfg → Option EndpointCfg :=
  fun cfg => cfg.bind endpointMaskTM.step

private theorem ep_run_after {a b c : EndpointCfg} {n : ℕ}
    (hab : endpointMaskTM.step a = some b) (hbc : epRun^[n] (some b) = some c) :
    epRun^[n + 1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change epRun^[n] (endpointMaskTM.step a) = some c
  rwa [hab]

private theorem ep_flag_step (w : Word) (active : Bool) :
    endpointMaskTM.step (epAt .flag none false (active :: w) [] []) =
      some (epAt .index (some active) active w [] []) := by
  change some (TM2.stepAux (endpointMaskProgram .flag) _ _) = _
  simp [endpointMaskProgram, TM2.stepAux, epPresent, epGoto, epStacks, ep_set_wire]

private theorem ep_index_runs (count : ℕ) (w i : Word) (active : Bool) (cache : Option Bool) :
    epRun^[count + 1] (some (epAt .index cache active (List.replicate count true ++ false :: w) i [])) =
      some (epAt .skip (some false) active w (List.replicate count true ++ i) []) := by
  induction count generalizing i cache with
  | zero =>
    change some (TM2.stepAux (endpointMaskProgram .index) _ _) = _
    simp [endpointMaskProgram, epPop, epPresent, epBit, epGoto, TM2.stepAux, epStacks, ep_set_wire]
  | succ count ih =>
    let tail := List.replicate count true ++ false :: w
    have hStep : endpointMaskTM.step (epAt .index cache active (true :: tail) i []) =
        some (epAt .index (some true) active tail (true :: i) []) := by
      change some (TM2.stepAux (endpointMaskProgram .index) _ _) = _
      simp [endpointMaskProgram, epPop, epPresent, epBit, epGoto, TM2.stepAux, epStacks, ep_set_wire, ep_set_offset]
    change epRun^[count + 1 + 1] (some (epAt .index cache active (true :: tail) i [])) = _
    apply ep_run_after hStep
    simpa only [tail, List.replicate_succ', List.append_assoc, List.singleton_append] using ih (true :: i) (some true)

private theorem ep_mark_runs (before after out : Word) (chosen active : Bool) (cache : Option Bool) :
    epRun^[before.length + 1]
      (some (epAt .skip cache active (before ++ chosen :: after) (List.replicate before.length true) out)) =
      some (epAt .tail (some chosen) active after [] (active :: (List.replicate before.length false ++ out))) := by
  induction before generalizing out cache with
  | nil =>
    change some (TM2.stepAux (endpointMaskProgram .skip) _ _) = _
    simp [endpointMaskProgram, epPop, epPresent, epGoto, TM2.stepAux, epStacks, ep_set_wire, ep_set_offset, ep_set_out]
  | cons bit before ih =>
    let tail := before ++ chosen :: after
    have hStep : endpointMaskTM.step
        (epAt .skip cache active (bit :: tail) (true :: List.replicate before.length true) out) =
        some (epAt .skip (some bit) active tail (List.replicate before.length true) (false :: out)) := by
      change some (TM2.stepAux (endpointMaskProgram .skip) _ _) = _
      simp [endpointMaskProgram, epPop, epPresent, epGoto, TM2.stepAux, epStacks, ep_set_wire, ep_set_offset, ep_set_out]
    change epRun^[before.length + 1 + 1]
      (some (epAt .skip cache active (bit :: tail) (List.replicate (before.length + 1) true) out)) = _
    rw [List.replicate_succ]
    apply ep_run_after hStep
    simpa only [tail, List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append] using
      ih (false :: out) (some bit)

private theorem ep_tail_runs (w out : Word) (active : Bool) (cache : Option Bool) :
    epRun^[w.length + 1] (some (epAt .tail cache active w [] out)) =
      some (epAt .print none active [] [] (List.replicate w.length false ++ out)) := by
  induction w generalizing out cache with
  | nil =>
    change some (TM2.stepAux (endpointMaskProgram .tail) _ _) = _
    simp [endpointMaskProgram, epPop, epPresent, epGoto, TM2.stepAux, epStacks, ep_set_wire]
  | cons bit w ih =>
    have hStep : endpointMaskTM.step (epAt .tail cache active (bit :: w) [] out) =
        some (epAt .tail (some bit) active w [] (false :: out)) := by
      change some (TM2.stepAux (endpointMaskProgram .tail) _ _) = _
      simp [endpointMaskProgram, epPop, epPresent, epGoto, TM2.stepAux, epStacks, ep_set_wire, ep_set_out]
    apply ep_run_after hStep
    simpa only [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append] using
      ih (false :: out) (some bit)

private theorem ep_print_runs (w out : Word) (active : Bool) (cache : Option Bool) :
    epRun^[out.length + 1] (some (epAt .print cache active w [] out)) =
      some (haltList endpointMaskTM (out.reverse ++ w)) := by
  induction out generalizing w cache with
  | nil =>
    change some (TM2.stepAux (endpointMaskProgram .print) _ _) = _
    simp only [endpointMaskProgram, epPop, epPresent, TM2.stepAux, epStacks, List.head?_nil, List.tail_nil,
      Option.isSome_none, Bool.cond_false, ep_set_out, List.reverse_nil, List.nil_append]
    have hs : (haltList endpointMaskTM w).stk = epStacks w [] [] := by funext k; cases k <;> rfl
    exact congrArg (fun S => some (⟨none, (none, false), S⟩ : EndpointCfg)) hs.symm
  | cons bit out ih =>
    have hStep : endpointMaskTM.step (epAt .print cache active w [] (bit :: out)) =
        some (epAt .print (some bit) active (bit :: w) [] out) := by
      change some (TM2.stepAux (endpointMaskProgram .print) _ _) = _
      simp [endpointMaskProgram, epPop, epPresent, epBit, epGoto, TM2.stepAux, epStacks, ep_set_wire, ep_set_out]
    apply ep_run_after hStep
    exact (ih (bit :: w) (some bit)).trans (by rw [List.reverse_cons, List.append_assoc, List.singleton_append]; rfl)

private noncomputable def endpointMaskMachine : PolyMachine where
  tm := endpointMaskTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  timeBound := Polynomial.C 2 * Polynomial.X + Polynomial.C 1

private theorem endpoint_mask_machine_computes_split (active chosen : Bool) (before after : Word) :
    endpointMaskMachine.computes (unaryEndpointQueryWord active before.length ++ (before ++ chosen :: after))
      (List.replicate before.length false ++ active :: List.replicate after.length false) := by
  let sizing := before ++ chosen :: after
  let header := List.replicate before.length true ++ false :: sizing
  let input := active :: header
  let out := List.replicate before.length false ++ active :: List.replicate after.length false
  have hInput : unaryEndpointQueryWord active before.length ++ sizing = input := by
    simp only [unaryEndpointQueryWord, shoreSelectorIndex, input, header, List.cons_append, List.append_assoc, List.nil_append]
  rw [hInput]
  let steps := out.length + 1 + (after.length + 1) + (before.length + 1) + (before.length + 1) + 1
  refine ⟨⟨⟨steps, ?_⟩, ?_⟩⟩
  · have hi : initList endpointMaskTM input = epAt .flag none false input [] [] := by
      have hs : (initList endpointMaskTM input).stk = epStacks input [] [] := by funext k; cases k <;> rfl
      exact congrArg (fun S => (⟨some .flag, (none, false), S⟩ : EndpointCfg)) hs
    have h₁ := ep_flag_step header active
    have h₂ := ep_index_runs before.length sizing [] active (some active)
    have h₃ := ep_mark_runs before after [] chosen active (some false)
    have h₄ := ep_tail_runs after (active :: List.replicate before.length false) active (some chosen)
    have h₅ := ep_print_runs [] out.reverse active none
    have hReverse : out.reverse = List.replicate after.length false ++ active :: List.replicate before.length false := by
      simp only [out, List.reverse_append, List.reverse_replicate, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [List.append_nil] at h₂ h₃
    rw [← hReverse] at h₄
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h₅
    change epRun^[steps] (some (initList endpointMaskTM (input.map (Equiv.refl Bool).symm))) =
      some (haltList endpointMaskTM (out.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, hi, steps]
    rw [Function.iterate_add_apply, Function.iterate_one]
    change epRun^[_] (endpointMaskTM.step (epAt .flag none false (active :: header) [] [])) = _
    rw [h₁, Function.iterate_add_apply, h₂, Function.iterate_add_apply, h₃, Function.iterate_add_apply, h₄]
    exact h₅
  · have hIn : input.length = 2 * before.length + after.length + 3 := by
      simp only [input, header, sizing, List.length_cons, List.length_append, List.length_replicate]
      omega
    have hOut : out.length = before.length + after.length + 1 := by
      simp only [out, List.length_cons, List.length_append, List.length_replicate]
      omega
    simp only [endpointMaskMachine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change steps ≤ 2 * input.length + 1
    dsimp only [steps]
    omega

private def endpointShore {n : ℕ} (active : Bool) (v : Fin n) : Finset (Fin n) :=
  if active then {v} else ∅

private theorem vertex_mask_endpoint_shape {n : ℕ} (v : Fin n) (active : Bool) :
    vertexMask (endpointShore active v) =
      List.replicate v.val false ++ active :: List.replicate (n - v.val - 1) false := by
  apply List.ext_getElem
  · simp only [vertexMask, List.length_ofFn, List.length_append, List.length_replicate, List.length_cons]
    have hv := v.isLt
    omega
  · intro i hi ho
    simp only [vertexMask, List.getElem_ofFn]
    rw [List.getElem_append]
    simp only [List.length_replicate]
    split
    · rename_i hl
      rw [List.getElem_replicate]
      have hne : (⟨i, by simpa only [vertexMask, List.length_ofFn] using hi⟩ : Fin n) ≠ v :=
        fun h => (Nat.ne_of_lt hl) (congrArg Fin.val h)
      cases active <;> simp [endpointShore, hne]
    · rename_i hl
      by_cases he : i = v.val
      · have hz : i - v.val = 0 := by omega
        simp only [hz, List.getElem_cons_zero]
        have hv : (⟨i, by simpa only [vertexMask, List.length_ofFn] using hi⟩ : Fin n) = v := Fin.ext he
        cases active <;> simp [endpointShore, hv]
      · have hTail (k : ℕ) (hk : k < (active :: List.replicate (n - v.val - 1) false).length)
            (hPos : k ≠ 0) : (active :: List.replicate (n - v.val - 1) false)[k] = false := by
          cases k with
          | zero => exact (hPos rfl).elim
          | succ k => simp only [List.getElem_cons_succ, List.getElem_replicate]
        rw [hTail _ _ (by omega)]
        have hv : (⟨i, by simpa only [vertexMask, List.length_ofFn] using hi⟩ : Fin n) ≠ v :=
          fun h => he (congrArg Fin.val h)
        cases active <;> simp [endpointShore, hv]

private theorem endpoint_mask_machine_computes {n : ℕ} (sizing : Word) (hs : sizing.length = n)
    (active : Bool) (v : Fin n) :
    endpointMaskMachine.computes (unaryEndpointQueryWord active v.val ++ sizing) (vertexMask (endpointShore active v)) := by
  let before := sizing.take v.val
  let after := sizing.drop (v.val + 1)
  have hi : v.val < sizing.length := hs.symm ▸ v.isLt
  have hb : before.length = v.val := List.length_take_of_le hi.le
  have ha : after.length = n - v.val - 1 := by
    simp only [after, List.length_drop, hs]
    omega
  have hw := List.take_append_drop v.val sizing
  rw [List.drop_eq_getElem_cons hi] at hw
  change before ++ sizing[v.val] :: after = sizing at hw
  have h := endpoint_mask_machine_computes_split active sizing[v.val] before after
  rw [hb, ha, hw, ← vertex_mask_endpoint_shape] at h
  exact h

private def binaryEndpointQueryWord (active : Bool) (index : ℕ) : Word :=
  batchEntryWord [active] ++ natWord index

private noncomputable def binaryEndpointMaskMachine : PolyMachine :=
  composePolyMachines (composePolyMachines (framePolyMachine boundedBinaryIndexMachine true) stripPrefixMachine)
    endpointMaskMachine

private theorem binary_endpoint_mask_machine_computes {n : ℕ} (sizing : Word) (hs : sizing.length = n)
    (active : Bool) (v : Fin n) :
    binaryEndpointMaskMachine.computes (binaryEndpointQueryWord active v.val ++ sizing)
      (vertexMask (endpointShore active v)) := by
  have hv : v.val ≤ sizing.length := hs.symm ▸ v.isLt.le
  have hIndex := bounded_binary_index_machine_computes v.val sizing hv
  have hFrame := frame_machine_maps_payload _ [active] _ _ hIndex
  have hJoin := strip_prefix_machine_computes [active] (shoreSelectorIndex v.val ++ sizing)
  have hInput : binaryEndpointQueryWord active v.val ++ sizing = slackContextWord [active] (natWord v.val ++ sizing) := by
    simp only [binaryEndpointQueryWord, batchEntryWord, slackContextWord, List.append_assoc, List.cons_append]
  have hMask := endpoint_mask_machine_computes sizing hs active v
  have hRaw : unaryEndpointQueryWord active v.val ++ sizing = [active] ++ (shoreSelectorIndex v.val ++ sizing) := by
    simp only [unaryEndpointQueryWord, List.cons_append, List.nil_append]
  rw [hInput]
  rw [hRaw] at hMask
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hFrame hJoin) hMask

private abbrev EndpointQuery (n : ℕ) := Bool × Fin n

private def endpointQueriesWord {n : ℕ} (queries : List (EndpointQuery n)) : Word :=
  wordBatch (queries.map fun q => binaryEndpointQueryWord q.1 q.2.val)

private def endpointQueryShores {n : ℕ} (queries : List (EndpointQuery n)) : List (Finset (Fin n)) :=
  queries.map fun q => endpointShore q.1 q.2

private noncomputable def endpointIncidenceMachine : PolyMachine :=
  composePolyMachines sharedBatchMachine (batchMachine (composePolyMachines binaryEndpointMaskMachine tagMaskMachine))

private theorem endpoint_incidence_machine_computes {n : ℕ} (sizing : Word) (hs : sizing.length = n)
    (queries : List (EndpointQuery n)) :
    endpointIncidenceMachine.computes (slackContextWord sizing (endpointQueriesWord queries))
      (maskMatrixWord ((endpointQueryShores queries).map vertexMask)) := by
  let m := composePolyMachines binaryEndpointMaskMachine tagMaskMachine
  let input (q : EndpointQuery n) := binaryEndpointQueryWord q.1 q.2.val ++ sizing
  let output (q : EndpointQuery n) := maskRowWord (vertexMask (endpointShore q.1 q.2))
  have hShare : sharedBatchMachine.computes (slackContextWord sizing (endpointQueriesWord queries))
      (wordBatch (queries.map input)) := by
    simpa only [sharedBatchWord, endpointQueriesWord, List.map_map, Function.comp_def, input] using
      shared_batch_machine_computes sizing (queries.map fun q => binaryEndpointQueryWord q.1 q.2.val)
  have hCompute := batch_machine_on_entries m queries input output (fun q _ =>
    compose_poly_machines_computes _ _ _ _ _ (binary_endpoint_mask_machine_computes sizing hs q.1 q.2)
      (tag_mask_machine_computes (vertexMask (endpointShore q.1 q.2))))
  have hOut : queries.flatMap output = maskMatrixWord ((endpointQueryShores queries).map vertexMask) := by
    simp only [maskMatrixWord, endpointQueryShores, List.flatMap_map, List.map_map, Function.comp_def, output]
  rw [hOut] at hCompute
  exact compose_poly_machines_computes _ _ _ _ _ hShare hCompute

private def identityEndpointQueries (n : ℕ) : List (EndpointQuery n) :=
  (List.finRange n).map fun v => (true, v)

private noncomputable def identityEndpointQueriesMachine : PolyMachine :=
  let ranks := composePolyMachines (mapWordMachine (fun _ => [true]) []) insideIndexMachine
  let encoded := composePolyMachines ranks encodeBinaryRanksMachine
  let framed := composePolyMachines encoded (addWordPrefixMachine (batchEntryWord (batchEntryWord [true])))
  composePolyMachines framed prefixBatchMachine

private theorem identity_endpoint_queries_machine_computes (sizing : Word) :
    identityEndpointQueriesMachine.computes sizing (endpointQueriesWord (identityEndpointQueries sizing.length)) := by
  have hTicks := map_word_machine_computes (fun _ => [true]) [] sizing
  have hReplicate (bits : Word) : bits.flatMap (fun _ => [true]) = List.replicate bits.length true := by
    induction bits with
    | nil => rfl
    | cons bit bits ih => simp only [List.flatMap_cons, List.singleton_append, ih, List.length_cons, List.replicate_succ]
  rw [List.append_nil, hReplicate] at hTicks
  have hIndex := inside_index_machine_computes (List.replicate sizing.length true)
  rw [inside_index_words_true_ticks, ← List.range_eq_range'] at hIndex
  have hCode := encode_binary_ranks_machine_computes (List.range sizing.length)
  let ranks := (List.range sizing.length).map natWord
  let marker := batchEntryWord [true]
  have hPrefix := add_word_prefix_machine_computes (batchEntryWord marker) (wordBatch ranks)
  have hFramed : batchEntryWord marker ++ wordBatch ranks = slackContextWord marker (wordBatch ranks) := by
    simp only [batchEntryWord, slackContextWord, List.append_assoc, List.cons_append]
  rw [hFramed] at hPrefix
  have hShare := prefix_batch_machine_computes marker ranks
  have hIndices : (List.finRange sizing.length).map Fin.val = List.range sizing.length := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_finRange, List.length_range]
    · intro i hi ho
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
      rfl
  have hOut : wordBatch (ranks.map (marker ++ ·)) = endpointQueriesWord (identityEndpointQueries sizing.length) := by
    simp only [ranks, endpointQueriesWord, identityEndpointQueries, List.map_map, Function.comp_def, binaryEndpointQueryWord, marker]
    rw [← hIndices, List.map_map, Function.comp_def]
  rw [hOut] at hShare
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _
      (compose_poly_machines_computes _ _ _ _ _
        (compose_poly_machines_computes _ _ _ _ _ hTicks hIndex) hCode) hPrefix) hShare

private noncomputable def identityIncidenceMachine : PolyMachine :=
  composePolyMachines (framePolyMachine identityEndpointQueriesMachine false) endpointIncidenceMachine

private theorem identity_incidence_machine_computes {n : ℕ} (sizing : Word) (hs : sizing.length = n) :
    identityIncidenceMachine.computes sizing (maskMatrixWord ((endpointQueryShores (identityEndpointQueries n)).map vertexMask)) := by
  have hQuery := identity_endpoint_queries_machine_computes sizing
  rw [hs] at hQuery
  exact compose_poly_machines_computes _ _ _ _ _
    (frame_machine_retains_input _ sizing _ hQuery) (endpoint_incidence_machine_computes sizing hs (identityEndpointQueries n))

private def augmentedEndpointShores {n : ℕ} (queries : List (EndpointQuery n)) : List (Finset (Fin n)) :=
  endpointQueryShores (identityEndpointQueries n) ++ endpointQueryShores queries

private noncomputable def endpointColumnsMachine : PolyMachine :=
  let identity := composePolyMachines keepFrameContextMachine identityIncidenceMachine
  let append := composePolyMachines (pairOutputMachine identity endpointIncidenceMachine) stripPrefixMachine
  composePolyMachines (pairOutputMachine keepFrameContextMachine append) transposeTaggedRowsMachine

private theorem endpoint_columns_machine_computes {n : ℕ} (sizing : Word) (hs : sizing.length = n)
    (queries : List (EndpointQuery n)) :
    endpointColumnsMachine.computes (slackContextWord sizing (endpointQueriesWord queries))
      (maskMatrixWord (List.ofFn (overlapPieceColumn (augmentedEndpointShores queries)))) := by
  let prefixRows := endpointQueryShores (identityEndpointQueries n)
  let suffixRows := endpointQueryShores queries
  let left := maskMatrixWord (prefixRows.map vertexMask)
  let right := maskMatrixWord (suffixRows.map vertexMask)
  have hLeft := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes sizing (endpointQueriesWord queries)) (identity_incidence_machine_computes sizing hs)
  have hRight := endpoint_incidence_machine_computes sizing hs queries
  have hPair := pair_output_machine_computes _ _ _ _ _ hLeft hRight
  have hAppend := compose_poly_machines_computes _ _ _ _ _ hPair (strip_prefix_machine_computes left right)
  have hEncoding : left ++ right = maskMatrixWord ((augmentedEndpointShores queries).map vertexMask) := by
    simp only [left, right, prefixRows, suffixRows, augmentedEndpointShores, maskMatrixWord, List.map_append, List.flatMap_append]
  rw [hEncoding] at hAppend
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (keep_frame_context_machine_computes sizing (endpointQueriesWord queries)) hAppend)
    (transpose_shore_rows_machine_computes sizing hs (augmentedEndpointShores queries))

private def residualTailQueries {n : ℕ} {E : Type*} (arcs : List (E × Bool)) (tail head : E → Fin n)
    (c f : E → ℚ) : List (EndpointQuery n) :=
  arcs.map fun a => (residualPositive c f a, residualTail tail head a)

private def residualHeadQueries {n : ℕ} {E : Type*} (arcs : List (E × Bool)) (tail head : E → Fin n) :
    List (EndpointQuery n) :=
  arcs.map fun a => (true, residualHead tail head a)

private theorem mask_product_map_entries {α : Type*} (xs : List α) (p q : α → Bool) :
    maskProduct (xs.map p) (xs.map q) = xs.any (fun e => p e && q e) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [maskProduct, List.map_cons, List.zipWith_cons_cons, List.any_cons, id_eq] at ih ⊢
    rw [ih]

private theorem mask_product_append {α : Type*} (xs : List α) (p q : α → Bool) (left right : Word) :
    maskProduct ((xs.map p) ++ left) ((xs.map q) ++ right) =
      ((xs.any fun e => p e && q e) || maskProduct left right) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [maskProduct, List.map_cons, List.cons_append, List.zipWith_cons_cons, List.any_cons, id_eq] at ih ⊢
    rw [ih, Bool.or_assoc]

private theorem residual_incidence_mask_product {n : ℕ} {E : Type*} (arcs : List (E × Bool))
    (tail head : E → Fin n) (c f : E → ℚ) (v w : Fin n) :
    maskProduct (overlapPieceColumn (augmentedEndpointShores (residualHeadQueries arcs tail head)) w)
      (overlapPieceColumn (augmentedEndpointShores (residualTailQueries arcs tail head c f)) v) =
        residualAdjacent tail head c f arcs v w := by
  have hEndpoint (active : Bool) (u t : Fin n) :
      decide (u ∈ endpointShore active t) = (decide (t = u) && active) := by
    cases active <;> simp [endpointShore, eq_comm]
  have hIdentity : (((List.finRange n).map fun t => decide (t = w) && decide (t = v)).any id) = decide (v = w) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_map, Function.comp_def, id_eq, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨t, rfl, h⟩
      exact h.symm
    · rintro rfl
      exact ⟨v, rfl, rfl⟩
  simp only [augmentedEndpointShores, overlapPieceColumn, endpointQueryShores, identityEndpointQueries,
    residualTailQueries, residualHeadQueries, List.map_append, List.map_map, Function.comp_def, hEndpoint, Bool.and_true]
  rw [mask_product_append, mask_product_map_entries]
  have hi : ((List.finRange n).any fun t => decide (t = w) && decide (t = v)) = decide (v = w) := by
    simpa only [List.any_map, Function.comp_def, id_eq] using hIdentity
  rw [hi]
  simp only [residualAdjacent, Bool.and_assoc, Bool.and_left_comm]

private noncomputable def incidenceProductMachine : PolyMachine :=
  composePolyMachines (composePolyMachines (framePolyMachine (compareJobMachine none) true) sharedBatchMachine)
    (batchMachine overlapAdjacencyRowMachine)

private theorem incidence_product_machine_computes (incoming outgoing : List Word) (width : ℕ)
    (hi : ∀ row ∈ incoming, row.length = width) (ho : ∀ row ∈ outgoing, row.length = width) :
    incidenceProductMachine.computes (slackContextWord (maskMatrixWord incoming) (maskMatrixWord outgoing))
      (maskMatrixWord (outgoing.map (maskStep incoming))) := by
  let matrix := maskMatrixWord incoming
  let entries := outgoing.map maskRowWord
  let input (row : Word) := maskRowWord row ++ matrix
  let output (row : Word) := maskRowWord (maskStep incoming row)
  have hSplit := compare_job_machine_computes none outgoing
  rw [comparison_job_words_unmarked] at hSplit
  have hFrame := frame_machine_maps_payload _ matrix (maskMatrixWord outgoing) (wordBatch entries) hSplit
  have hShare : sharedBatchMachine.computes (slackContextWord matrix (wordBatch entries))
      (wordBatch (outgoing.map input)) := by
    simpa only [sharedBatchWord, entries, input, List.map_map, Function.comp_def] using
      shared_batch_machine_computes matrix entries
  have hResult := batch_machine_on_entries overlapAdjacencyRowMachine outgoing input output (fun row hr =>
    overlap_adjacency_row_machine_computes incoming row (fun entry he => (hi entry he).trans (ho row hr).symm))
  have hOut : outgoing.flatMap output = maskMatrixWord (outgoing.map (maskStep incoming)) := by
    simp only [maskMatrixWord, List.flatMap_map, output]
  rw [hOut] at hResult
  exact compose_poly_machines_computes _ _ _ _ _ (compose_poly_machines_computes _ _ _ _ _ hFrame hShare) hResult

private noncomputable def endpointColumnFieldMachine (incoming : Bool) : PolyMachine :=
  let select := if incoming then takeFramePayloadMachine else keepFrameContextMachine
  let queries := composePolyMachines takeFramePayloadMachine select
  composePolyMachines (pairOutputMachine keepFrameContextMachine queries) endpointColumnsMachine

private theorem endpoint_column_field_machine_computes {n : ℕ} (sizing : Word) (hs : sizing.length = n)
    (tails heads : List (EndpointQuery n)) (incoming : Bool) :
    (endpointColumnFieldMachine incoming).computes (slackContextWord sizing
      (slackContextWord (endpointQueriesWord tails) (endpointQueriesWord heads)))
      (maskMatrixWord (List.ofFn (overlapPieceColumn (augmentedEndpointShores (if incoming then heads else tails))))) := by
  let frame := slackContextWord (endpointQueriesWord tails) (endpointQueriesWord heads)
  have hSize := keep_frame_context_machine_computes sizing frame
  have hPayload := take_frame_payload_computes sizing frame
  cases incoming
  · exact compose_poly_machines_computes _ _ _ _ _
      (pair_output_machine_computes _ _ _ _ _ hSize (compose_poly_machines_computes _ _ _ _ _ hPayload
        (keep_frame_context_machine_computes (endpointQueriesWord tails) (endpointQueriesWord heads))))
      (endpoint_columns_machine_computes sizing hs tails)
  · exact compose_poly_machines_computes _ _ _ _ _
      (pair_output_machine_computes _ _ _ _ _ hSize (compose_poly_machines_computes _ _ _ _ _ hPayload
        (take_frame_payload_computes (endpointQueriesWord tails) (endpointQueriesWord heads))))
      (endpoint_columns_machine_computes sizing hs heads)

private def residualIndexPacket {n : ℕ} {E : Type*} (arcs : List (E × Bool)) (tail head : E → Fin n)
    (c f : E → ℚ) (sizing : Word) : Word :=
  slackContextWord sizing (slackContextWord (endpointQueriesWord (residualTailQueries arcs tail head c f))
    (endpointQueriesWord (residualHeadQueries arcs tail head)))

private noncomputable def residualIndexAdjacencyMachine : PolyMachine :=
  composePolyMachines (pairOutputMachine (endpointColumnFieldMachine true) (endpointColumnFieldMachine false))
    incidenceProductMachine

/-- Build a residual adjacency matrix from the enabled tail indices and
head indices. Incidence columns include one identity entry per vertex. -/
private theorem residual_index_adjacency_machine_computes {n : ℕ} {E : Type*} (arcs : List (E × Bool))
    (tail head : E → Fin n) (c f : E → ℚ) (sizing : Word) (hs : sizing.length = n) :
    residualIndexAdjacencyMachine.computes (residualIndexPacket arcs tail head c f sizing)
      (maskMatrixWord (adjacencyRows (residualAdjacent tail head c f arcs))) := by
  let tails := residualTailQueries arcs tail head c f
  let heads := residualHeadQueries arcs tail head
  let outgoing := List.ofFn (overlapPieceColumn (augmentedEndpointShores tails))
  let incoming := List.ofFn (overlapPieceColumn (augmentedEndpointShores heads))
  have hTail := endpoint_column_field_machine_computes sizing hs tails heads false
  have hHead := endpoint_column_field_machine_computes sizing hs tails heads true
  simp only [ite_true, Bool.false_eq_true, ite_false] at hTail hHead
  have hTailWidth (row : Word) (hr : row ∈ outgoing) : row.length = n + arcs.length := by
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
    simp only [overlapPieceColumn, List.length_map, augmentedEndpointShores, List.length_append, endpointQueryShores,
      identityEndpointQueries, List.length_finRange, tails, residualTailQueries]
  have hHeadWidth (row : Word) (hr : row ∈ incoming) : row.length = n + arcs.length := by
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
    simp only [overlapPieceColumn, List.length_map, augmentedEndpointShores, List.length_append, endpointQueryShores,
      identityEndpointQueries, List.length_finRange, heads, residualHeadQueries]
  have hAdj := incidence_product_machine_computes incoming outgoing (n + arcs.length) hHeadWidth hTailWidth
  have hOut : outgoing.map (maskStep incoming) = adjacencyRows (residualAdjacent tail head c f arcs) := by
    simp only [incoming, outgoing, maskStep, adjacencyRows, List.map_ofFn, Function.comp_def,
      heads, tails, residual_incidence_mask_product]
  rw [hOut] at hAdj
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hHead hTail) hAdj

private noncomputable def residualIndexReachabilityJobMachine : PolyMachine :=
  let seed := composePolyMachines keepFrameContextMachine tagMaskMachine
  let head := composePolyMachines (pairOutputMachine overlapRoundsMachine seed) stripPrefixMachine
  composePolyMachines (pairOutputMachine head residualIndexAdjacencyMachine) stripPrefixMachine

private theorem residual_index_reachability_job_machine_computes {n : ℕ} {E : Type*} (arcs : List (E × Bool))
    (tail head : E → Fin n) (c f : E → ℚ) (sink : Fin n) :
    residualIndexReachabilityJobMachine.computes
      (residualIndexPacket arcs tail head c f (vertexMask {sink}))
      (residualReachabilityWord tail head c f arcs sink) := by
  let sizing := vertexMask {sink}
  let fields := slackContextWord (endpointQueriesWord (residualTailQueries arcs tail head c f))
    (endpointQueriesWord (residualHeadQueries arcs tail head))
  let header := shoreSelectorIndex n ++ maskRowWord sizing
  let matrix := maskMatrixWord (adjacencyRows (residualAdjacent tail head c f arcs))
  have hWidth : sizing.length = n := List.length_ofFn
  have hRounds := overlap_rounds_machine_computes sizing fields
  rw [hWidth] at hRounds
  have hSeed := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes sizing fields) (tag_mask_machine_computes sizing)
  have hHeader := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hRounds hSeed)
    (strip_prefix_machine_computes (shoreSelectorIndex n) (maskRowWord sizing))
  have hAdjacency := residual_index_adjacency_machine_computes arcs tail head c f sizing hWidth
  have hOutput : header ++ matrix = residualReachabilityWord tail head c f arcs sink := by
    simp only [header, matrix, sizing, shoreSelectorIndex, residualReachabilityWord, reachabilityWord,
      List.append_assoc, List.cons_append, List.nil_append]
  rw [← hOutput]
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hHeader hAdjacency) (strip_prefix_machine_computes header matrix)

private def slackLPFlowIndexPacket (G : Instance) (x : Point G) (X : SlackFlowColumn G → ℚ) (z s : Fin G.n) : Word :=
  residualIndexPacket (slackResidualArcOrder G) (slackNetworkTail G s) (slackNetworkHead G z)
    (splitSlackNetworkCapacity G x (fun v => X (.inl (v, false))) (fun v => X (.inl (v, true))) s)
    (fun a => X (.inr ((z, s), a))) (vertexMask {z})

private def slackFlowIndexBatchWord (G : Instance) (x : Point G) (Z : Shore G) (X : SlackFlowColumn G → ℚ) : Word :=
  wordBatch ((slackFlowShorePairs Z).map (fun p => slackLPFlowIndexPacket G x X p.1 p.2))

private noncomputable def residualReachabilityBatchBuilder : PolyMachine :=
  batchMachine (composePolyMachines residualIndexReachabilityJobMachine batchEntryMachine)

private theorem residual_reachability_batch_builder_computes (G : Instance) (x : Point G)
    (Z : Shore G) (X : SlackFlowColumn G → ℚ) :
    residualReachabilityBatchBuilder.computes (slackFlowIndexBatchWord G x Z X) (slackFlowShoreBatchWord G x Z X) := by
  let m := composePolyMachines residualIndexReachabilityJobMachine batchEntryMachine
  let input (p : Fin G.n × Fin G.n) := slackLPFlowIndexPacket G x X p.1 p.2
  let output (p : Fin G.n × Fin G.n) := batchEntryWord (slackLPFlowShoreWord G x X p.1 p.2)
  have hCompute := batch_machine_on_entries m (slackFlowShorePairs Z) input output (fun p _ =>
    compose_poly_machines_computes _ _ _ _ _
      (residual_index_reachability_job_machine_computes (slackResidualArcOrder G)
        (slackNetworkTail G p.2) (slackNetworkHead G p.1) _ _ p.1)
      (batch_entry_machine_computes (slackLPFlowShoreWord G x X p.1 p.2)))
  simpa only [residualReachabilityBatchBuilder, slackFlowIndexBatchWord, slackFlowShoreBatchWord,
    input, output, wordBatch, List.flatMap_map, Function.comp_def] using hCompute

/-- The report decoder only needs queries giving each residual arc's
enabled flag, tail and head. The rest of the graph packing is verified. -/
private theorem slack_certificate_from_residual_index_preparer (prepare : PolyMachine)
    (hPrepare : ∀ (G : Instance) (x : Point G) (Z : Shore G) (body : Word) (X : SlackFlowColumn G → ℚ),
      readSlackLPAssignment G body = some (X, []) →
      prepare.computes (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) body)
        (slackContextWord (slackFlowReportContext G Z (slackPotentialFromAssignment G X))
          (slackFlowIndexBatchWord G x Z X))) :
    ∃ finish : PolyMachine, ∀ (G : Instance) (x : Point G) (Z : Shore G) (body report : Word),
      slackCertificateFromLPWord G x Z body = some report →
      finish.computes (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) body) report := by
  let pack := composePolyMachines prepare (framePolyMachine residualReachabilityBatchBuilder true)
  apply slack_certificate_from_verified_report pack
  intro G x Z body X hRead
  let context := slackFlowReportContext G Z (slackPotentialFromAssignment G X)
  exact compose_poly_machines_computes _ _ _ _ _ (hPrepare G x Z body X hRead)
    (frame_machine_maps_payload residualReachabilityBatchBuilder context _ _
      (residual_reachability_batch_builder_computes G x Z X))

end BoundedWeights.ExactLP
