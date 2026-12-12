module

public import Model
public import Solution.Machines.Batch
public import Solution.Machines.Framing
import all Solution.Machines.Batch
import all Solution.Machines.Composition
import all Solution.Machines.Framing

/-! Thread a fixed-width memory word through a length-prefixed list.

Adapted from forest-augmentation, revision ff10561.
-/

public section
set_option autoImplicit false

namespace BoundedWeights

open Finset Function Turing

/-- Read the initial state, then feed the current state and the next entry
to the inner machine. Its output replaces the state. -/
private def wordFoldProgram (m : Machine) : FrameLabel m → FrameStmt m
  | .inr .duplicate =>
    framePop .wire (.branch (fun v => v.2.isSome)
      (.branch frameCache (.push (.inr .counter) (fun _ => true) (frameGoto .duplicate))
        (frameGoto .readPayload)) .halt)
  | .inr .readPayload =>
    framePop .counter (.branch (fun v => v.2.isSome)
      (frameMove .wire .context .readPayload .halt) (frameGoto .readLength))
  | .inr .feed =>
    framePop .scratch (.branch (fun v => v.2.isSome)
      (.push (.inl m.tm.k₀) (fun v => m.inputAlphabet.symm (frameCache v)) (frameGoto .feed))
      (frameGoto .writePayload))
  | .inr .writePayload =>
    framePop .context (.branch (fun v => v.2.isSome)
      (.push (.inl m.tm.k₀) (fun v => m.inputAlphabet.symm (frameCache v))
        (.push (.inr .counter) (fun _ => true) (frameGoto .writePayload)))
      (.push (.inl m.tm.k₀) (fun _ => m.inputAlphabet.symm false) (frameGoto .writeLength)))
  | .inr .writeLength =>
    framePop .counter (.branch (fun v => v.2.isSome)
      (.push (.inl m.tm.k₀) (fun _ => m.inputAlphabet.symm true) (frameGoto .writeLength))
      (.goto fun _ => .inl m.tm.main))
  | l => batchProgram m l

private abbrev wordFoldTM (m : Machine) : FinTM2 :=
  { batchTM m with main := .inr .duplicate, m := wordFoldProgram m }

private abbrev wordFoldRun (m : Machine) : Option (FrameCfg m) → Option (FrameCfg m) :=
  fun c => c.bind (wordFoldTM m).step

private theorem word_fold_run_after {m : Machine} {a b c : FrameCfg m} {n : ℕ}
    (hab : (wordFoldTM m).step a = some b) (hbc : (wordFoldRun m)^[n] (some b) = some c) :
    (wordFoldRun m)^[n + 1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change (wordFoldRun m)^[n] ((wordFoldTM m).step a) = some c
  rwa [hab]

private theorem word_fold_inner_step (m : Machine) (outer : FrameRegister → Word)
    (c c' : m.tm.Cfg) (h : m.tm.step c = some c') :
    (wordFoldTM m).step (frameInnerCfg m outer c) = some (frameInnerCfg m outer c') := by
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => simp [FinTM2.step] at h
  | some l =>
    have he : TM2.stepAux (m.tm.m l) v S = c' := Option.some.inj h
    subst c'
    exact congrArg some (frame_inner_stmt_runs m outer _ _ _)

private theorem word_fold_initial_count (m : Machine) (w k : Word) (cache : Option Bool) :
    (wordFoldTM m).step (frameAt m .duplicate cache (true :: w) [] k []) =
      some (frameAt m .duplicate (some true) w [] (true :: k) []) := by
  change some (TM2.stepAux (wordFoldProgram m (.inr .duplicate)) _ _) = _
  simp only [wordFoldProgram, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto,
    frame_stacks_update_outer, frame_registers_write_wire, frame_registers_write_counter]

private theorem word_fold_initial_delimiter (m : Machine) (w k : Word) (cache : Option Bool) :
    (wordFoldTM m).step (frameAt m .duplicate cache (false :: w) [] k []) =
      some (frameAt m .readPayload (some false) w [] k []) := by
  change some (TM2.stepAux (wordFoldProgram m (.inr .duplicate)) _ _) = _
  simp only [wordFoldProgram, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, Bool.cond_false, frameCache, Option.getD_some,
    frameGoto, frame_stacks_update_outer, frame_registers_write_wire]

private theorem word_fold_initial_count_runs (m : Machine) (n : ℕ) (w k : Word) (cache : Option Bool) :
    (wordFoldRun m)^[n + 1]
      (some (frameAt m .duplicate cache (List.replicate n true ++ false :: w) [] k [])) =
      some (frameAt m .readPayload (some false) w [] (List.replicate n true ++ k) []) := by
  induction n generalizing k cache with
  | zero => exact word_fold_initial_delimiter m w k cache
  | succ n ih =>
    apply word_fold_run_after (word_fold_initial_count m _ k cache)
    simpa only [List.replicate_succ', List.append_eq_has_append, List.append_assoc, List.singleton_append] using
      ih (true :: k) (some true)

private theorem word_fold_initial_bit (m : Machine) (b : Bool) (w c k : Word) (cache : Option Bool) :
    (wordFoldTM m).step (frameAt m .readPayload cache (b :: w) c (true :: k) []) =
      some (frameAt m .readPayload (some b) w (b :: c) k []) := by
  change some (TM2.stepAux (wordFoldProgram m (.inr .readPayload)) _ _) = _
  simp only [wordFoldProgram, frameMove, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto,
    frame_stacks_update_outer, frame_registers_write_wire, frame_registers_write_counter,
    frame_registers_write_context]

private theorem word_fold_initial_done (m : Machine) (w c : Word) (cache : Option Bool) :
    (wordFoldTM m).step (frameAt m .readPayload cache w c [] []) =
      some (frameAt m .readLength none w c [] []) := by
  change some (TM2.stepAux (wordFoldProgram m (.inr .readPayload)) _ _) = _
  simp only [wordFoldProgram, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, frameGoto, frame_stacks_update_outer,
    frame_registers_write_counter]

private theorem word_fold_initial_bits_runs (m : Machine) (state w c : Word) (cache : Option Bool) :
    (wordFoldRun m)^[state.length + 1]
      (some (frameAt m .readPayload cache (state ++ w) c (List.replicate state.length true) [])) =
      some (frameAt m .readLength none w (state.reverse ++ c) [] []) := by
  induction state generalizing c cache with
  | nil => exact word_fold_initial_done m w c cache
  | cons b state ih =>
    apply word_fold_run_after (word_fold_initial_bit m b _ c _ cache)
    simpa only [List.reverse_cons, List.length_cons, List.append_eq_has_append, List.append_assoc,
      List.singleton_append] using ih (b :: c) (some b)

private theorem word_fold_initialize (m : Machine) (state tail : Word) :
    (wordFoldRun m)^[state.length + 1 + (state.length + 1)]
      (some (initList (wordFoldTM m) (frameWord state tail))) =
      some (frameAt m .readLength none tail state.reverse [] []) := by
  let w := frameWord state tail
  have hi : initList (wordFoldTM m) w = frameAt m .duplicate none w [] [] [] := by
    have hs : (initList (wordFoldTM m) w).stk = frameStacks m (fun _ => []) (frameRegisters w [] [] []) := by
      funext k
      rcases k with k | k
      · rfl
      · cases k <;> rfl
    exact congrArg (fun S => (⟨some (.inr .duplicate), (m.tm.initialState, none), S⟩ : FrameCfg m)) hs
  have h₁ := word_fold_initial_count_runs m state.length (state ++ tail) [] none
  have h₂ := word_fold_initial_bits_runs m state tail [] (some false)
  rw [List.append_nil] at h₁ h₂
  rw [hi, Function.iterate_add_apply]
  change (wordFoldRun m)^[state.length + 1]
    ((wordFoldRun m)^[state.length + 1] (some (frameAt m .duplicate none
      (List.replicate state.length true ++ false :: (state ++ tail)) [] [] []))) = _
  rw [h₁]
  exact h₂

private theorem word_fold_length_runs (m : Machine) (n : ℕ) (w c k : Word) (cache : Option Bool) :
    (wordFoldRun m)^[n + 1]
      (some (frameAt m .readLength cache (List.replicate n true ++ false :: w) c k [])) =
      some (frameAt m .readContext (some false) w c (List.replicate n true ++ k) []) := by
  induction n generalizing k cache with
  | zero => exact batch_length_delimiter m w c k cache
  | succ n ih =>
    have h : (wordFoldTM m).step (frameAt m .readLength cache (true :: (List.replicate n true ++ false :: w)) c k []) =
        some (frameAt m .readLength (some true) (List.replicate n true ++ false :: w) c (true :: k) []) :=
      batch_length_more m _ c k cache
    apply word_fold_run_after h
    simpa only [List.replicate_succ', List.append_assoc, List.singleton_append] using ih (true :: k) (some true)

private theorem word_fold_take_runs (m : Machine) (body w c s : Word) (cache : Option Bool) :
    (wordFoldRun m)^[body.length + 1]
      (some (frameAt m .readContext cache (body ++ w) c (List.replicate body.length true) s)) =
      some (frameAt m .feed none w c [] (body.reverse ++ s)) := by
  induction body generalizing s cache with
  | nil => exact batch_take_done m w c s cache
  | cons b body ih =>
    have h : (wordFoldTM m).step (frameAt m .readContext cache (b :: (body ++ w)) c
        (true :: List.replicate body.length true) s) =
        some (frameAt m .readContext (some b) (body ++ w) c (List.replicate body.length true) (b :: s)) :=
      batch_take_bit m b _ c _ s cache
    apply word_fold_run_after h
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append] using ih (b :: s) (some b)

private theorem word_fold_feed_done (m : Machine) (w c : Word)
    (a : List (m.tm.Γ m.tm.k₀)) (cache : Option Bool) :
    (wordFoldTM m).step (frameAt m .feed cache w c [] [] (serialOneStack m.tm m.tm.k₀ a)) =
      some (frameAt m .writePayload none w c [] [] (serialOneStack m.tm m.tm.k₀ a)) := by
  change some (TM2.stepAux (wordFoldProgram m (.inr .feed)) _ _) = _
  simp only [wordFoldProgram, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, frameGoto, frame_stacks_update_outer,
    frame_registers_write_scratch]

private theorem word_fold_feed_runs (m : Machine) (w c s : Word)
    (a : List (m.tm.Γ m.tm.k₀)) (cache : Option Bool) :
    (wordFoldRun m)^[s.length + 1]
      (some (frameAt m .feed cache w c [] s (serialOneStack m.tm m.tm.k₀ a))) =
      some (frameAt m .writePayload none w c [] []
        (serialOneStack m.tm m.tm.k₀ (s.reverse.map m.inputAlphabet.symm ++ a))) := by
  induction s generalizing a cache with
  | nil => exact word_fold_feed_done m w c a cache
  | cons b s ih =>
    have h : (wordFoldTM m).step (frameAt m .feed cache w c [] (b :: s) (serialOneStack m.tm m.tm.k₀ a)) =
        some (frameAt m .feed (some b) w c [] s (serialOneStack m.tm m.tm.k₀ (m.inputAlphabet.symm b :: a))) :=
      batch_feed_bit m b w c s a cache
    apply word_fold_run_after h
    simpa only [List.reverse_cons, List.length_cons, List.map_append, List.map_singleton,
      List.append_assoc, List.singleton_append] using ih (m.inputAlphabet.symm b :: a) (some b)

private theorem word_fold_state_bit (m : Machine) (b : Bool) (w c k : Word)
    (a : List (m.tm.Γ m.tm.k₀)) (cache : Option Bool) :
    (wordFoldTM m).step (frameAt m .writePayload cache w (b :: c) k [] (serialOneStack m.tm m.tm.k₀ a)) =
      some (frameAt m .writePayload (some b) w c (true :: k) []
        (serialOneStack m.tm m.tm.k₀ (m.inputAlphabet.symm b :: a))) := by
  change some (TM2.stepAux (wordFoldProgram m (.inr .writePayload)) _ _) = _
  simp only [wordFoldProgram, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto,
    frame_stacks_update_outer, frame_registers_write_context, frame_registers_write_counter, frame_stacks_update_inner,
    serial_one_stack_at, frame_one_stack_update]

private theorem word_fold_state_done (m : Machine) (w k : Word) (a : List (m.tm.Γ m.tm.k₀))
    (cache : Option Bool) :
    (wordFoldTM m).step (frameAt m .writePayload cache w [] k [] (serialOneStack m.tm m.tm.k₀ a)) =
      some (frameAt m .writeLength none w [] k [] (serialOneStack m.tm m.tm.k₀ (m.inputAlphabet.symm false :: a))) := by
  change some (TM2.stepAux (wordFoldProgram m (.inr .writePayload)) _ _) = _
  simp only [wordFoldProgram, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, frameGoto, frame_stacks_update_outer,
    frame_registers_write_context, frame_stacks_update_inner, serial_one_stack_at, frame_one_stack_update]

private theorem word_fold_state_runs (m : Machine) (w c k : Word) (a : List (m.tm.Γ m.tm.k₀))
    (cache : Option Bool) :
    (wordFoldRun m)^[c.length + 1]
      (some (frameAt m .writePayload cache w c k [] (serialOneStack m.tm m.tm.k₀ a))) =
      some (frameAt m .writeLength none w [] (List.replicate c.length true ++ k) []
        (serialOneStack m.tm m.tm.k₀ (m.inputAlphabet.symm false :: (c.reverse.map m.inputAlphabet.symm ++ a)))) := by
  induction c generalizing a k cache with
  | nil => exact word_fold_state_done m w k a cache
  | cons b c ih =>
    apply word_fold_run_after (word_fold_state_bit m b w c k a cache)
    simpa only [List.reverse_cons, List.length_cons, List.replicate_succ', List.map_append, List.map_singleton,
      List.append_assoc, List.singleton_append] using ih (true :: k) (m.inputAlphabet.symm b :: a) (some b)

private theorem word_fold_prefix_bit (m : Machine) (w k : Word) (a : List (m.tm.Γ m.tm.k₀))
    (cache : Option Bool) :
    (wordFoldTM m).step (frameAt m .writeLength cache w [] (true :: k) [] (serialOneStack m.tm m.tm.k₀ a)) =
      some (frameAt m .writeLength (some true) w [] k [] (serialOneStack m.tm m.tm.k₀ (m.inputAlphabet.symm true :: a))) := by
  change some (TM2.stepAux (wordFoldProgram m (.inr .writeLength)) _ _) = _
  simp only [wordFoldProgram, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameGoto, frame_stacks_update_outer,
    frame_registers_write_counter, frame_stacks_update_inner, serial_one_stack_at, frame_one_stack_update]

private theorem word_fold_prefix_done (m : Machine) (w : Word) (a : List (m.tm.Γ m.tm.k₀))
    (cache : Option Bool) :
    (wordFoldTM m).step (frameAt m .writeLength cache w [] [] [] (serialOneStack m.tm m.tm.k₀ a)) =
      some (frameInnerCfg m (frameRegisters w [] [] []) (initList m.tm a)) := by
  change some (TM2.stepAux (wordFoldProgram m (.inr .writeLength)) _ _) = _
  simp only [wordFoldProgram, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, frame_stacks_update_outer, frame_registers_write_counter]
  unfold frameInnerCfg
  rw [serial_init_stack]
  rfl

private theorem word_fold_prefix_runs (m : Machine) (n : ℕ) (w : Word)
    (a : List (m.tm.Γ m.tm.k₀)) (cache : Option Bool) :
    (wordFoldRun m)^[n + 1] (some (frameAt m .writeLength cache w [] (List.replicate n true) []
      (serialOneStack m.tm m.tm.k₀ a))) =
      some (frameInnerCfg m (frameRegisters w [] [] [])
        (initList m.tm (List.replicate n (m.inputAlphabet.symm true) ++ a))) := by
  induction n generalizing a cache with
  | zero => exact word_fold_prefix_done m w a cache
  | succ n ih =>
    apply word_fold_run_after (word_fold_prefix_bit m w _ a cache)
    simpa only [List.replicate_succ', List.append_assoc, List.singleton_append] using
      ih (m.inputAlphabet.symm true :: a) (some true)

private theorem word_fold_prepare_entry (m : Machine) (state entry tail : Word) :
    (wordFoldRun m)^[state.length + 1 + (state.length + 1) + (entry.length + 1) +
      (entry.length + 1) + (entry.length + 1)]
      (some (frameAt m .readLength none (batchEntryWord entry ++ tail) state.reverse [] [])) =
      some (frameInnerCfg m (frameRegisters tail [] [] [])
        (initList m.tm ((frameWord state entry).map m.inputAlphabet.symm))) := by
  have h₁ := word_fold_length_runs m entry.length (entry ++ tail) state.reverse [] none
  have h₂ := word_fold_take_runs m entry tail state.reverse [] (some false)
  have h₃ := word_fold_feed_runs m tail state.reverse entry.reverse [] none
  have h₄ := word_fold_state_runs m tail state.reverse []
    (entry.map m.inputAlphabet.symm) none
  have h₅ := word_fold_prefix_runs m state.length tail
    (m.inputAlphabet.symm false :: (state.map m.inputAlphabet.symm ++ entry.map m.inputAlphabet.symm)) none
  rw [List.append_nil] at h₁ h₂
  rw [List.length_reverse, List.reverse_reverse, List.append_nil, serial_one_stack_empty] at h₃
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at h₄
  rw [Function.iterate_add_apply]
  simp only [batchEntryWord, List.append_assoc, List.cons_append]
  rw [h₁, Function.iterate_add_apply, h₂, Function.iterate_add_apply, h₃, Function.iterate_add_apply, h₄]
  simpa only [frameWord, List.map_append, List.map_replicate, List.map_cons] using h₅

private theorem word_fold_unload_runs (m : Machine) (w acc body : Word) (cache : Option Bool) :
    (wordFoldRun m)^[body.length + 1]
      (some (frameAt m .unload cache w acc [] [] (serialOneStack m.tm m.tm.k₁ (body.map m.outputAlphabet.symm)))) =
      some (frameAt m .readLength none w (body.reverse ++ acc) [] []) := by
  induction body generalizing acc cache with
  | nil => exact batch_unload_done m w acc cache
  | cons b body ih =>
    have h : (wordFoldTM m).step (frameAt m .unload cache w acc [] []
        (serialOneStack m.tm m.tm.k₁ ((b :: body).map m.outputAlphabet.symm))) =
        some (frameAt m .unload (some b) w (b :: acc) [] []
          (serialOneStack m.tm m.tm.k₁ (body.map m.outputAlphabet.symm))) :=
      batch_unload_bit m b w acc body cache
    apply word_fold_run_after h
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append] using
      ih (b :: acc) (some b)

private theorem word_fold_execution (m : Machine) (state entry next tail : Word)
    (he : m.runs (frameWord state entry) next) (hw : next.length ≤ state.length + entry.length) :
    ∃ k, k ≤ m.bound.eval (frameWord state entry).length + 4 * (state.length + entry.length) + 6 ∧
      (wordFoldRun m)^[k] (some (frameAt m .readLength none (batchEntryWord entry ++ tail) state.reverse [] [])) =
        some (frameAt m .readLength none tail next.reverse [] []) := by
  obtain ⟨run⟩ := he
  change StateTransition.EvalsToInTime m.tm.step (initList m.tm ((frameWord state entry).map m.inputAlphabet.symm))
    (some (haltList m.tm (next.map m.outputAlphabet.symm))) (m.bound.eval (frameWord state entry).length) at run
  let prep := state.length + 1 + (state.length + 1) + (entry.length + 1) + (entry.length + 1) + (entry.length + 1)
  have hPrep := word_fold_prepare_entry m state entry tail
  have hInner : (wordFoldRun m)^[run.steps]
      (some (frameInnerCfg m (frameRegisters tail [] [] [])
        (initList m.tm ((frameWord state entry).map m.inputAlphabet.symm)))) =
      some (frameInnerCfg m (frameRegisters tail [] [] []) (haltList m.tm (next.map m.outputAlphabet.symm))) :=
    lift_successful_iteration m.tm.step (wordFoldTM m).step (frameInnerCfg m (frameRegisters tail [] [] []))
      (word_fold_inner_step m _) run.steps _ _ run.evals_in_steps
  have hExit := word_fold_unload_runs m tail [] next none
  rw [List.append_nil] at hExit
  refine ⟨next.length + 1 + run.steps + prep, ?_, ?_⟩
  · have hb := run.steps_le_m
    dsimp only [prep]
    omega
  · dsimp only [prep]
    rw [Function.iterate_add_apply, hPrep, Function.iterate_add_apply, hInner, batch_halt_entry]
    exact hExit

private theorem word_fold_output_runs (m : Machine) (w acc : Word) (cache : Option Bool) :
    (wordFoldRun m)^[acc.length + 1] (some (frameAt m .writeContext cache w acc [] [])) =
      some (haltList (wordFoldTM m) (acc.reverse ++ w)) := by
  induction acc generalizing w cache with
  | nil => exact batch_output_done m w cache
  | cons b acc ih =>
    have h : (wordFoldTM m).step (frameAt m .writeContext cache w (b :: acc) [] []) =
        some (frameAt m .writeContext (some b) (b :: w) acc [] []) :=
      batch_output_bit m b w acc cache
    apply word_fold_run_after h
    exact (ih (b :: w) (some b)).trans (by
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      rfl)

private theorem word_fold_finish (m : Machine) (w : Word) :
    (wordFoldRun m)^[w.length + 1 + 1] (some (frameAt m .readLength none [] w.reverse [] [])) =
      some (haltList (wordFoldTM m) w) := by
  have h : (wordFoldTM m).step (frameAt m .readLength none [] w.reverse [] []) =
      some (frameAt m .writeContext none [] w.reverse [] []) := batch_begin_output m w.reverse
  apply word_fold_run_after h
  have h' := word_fold_output_runs m [] w.reverse none
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at h'
  exact h'

/-- An execution trace records the machine result and the relation between
the lengths of successive states. -/
inductive WordFoldTrace (m : Machine) (width : ℕ → ℕ → ℕ → Prop) : Word → List Word → Word → Prop
  | nil (state : Word) : WordFoldTrace m width state [] state
  | cons {state next final entry : Word} {entries : List Word}
      (h : m.runs (frameWord state entry) next)
      (hw : width state.length entry.length next.length) (later : WordFoldTrace m width next entries final) :
      WordFoldTrace m width state (entry :: entries) final

abbrev WidthPreservingWordFold (m : Machine) := WordFoldTrace m (fun before _ after => before = after)

abbrev NonincreasingWordFold (m : Machine) := WordFoldTrace m (fun before _ after => after ≤ before)

abbrev InputBoundedWordFold (m : Machine) := WordFoldTrace m (fun before entry after => after ≤ before + entry)

private theorem input_bounded_word_fold_length (m : Machine) {state final : Word} {entries : List Word}
    (h : InputBoundedWordFold m state entries final) :
    2*final.length ≤ 2*state.length + (wordBatch entries).length := by
  induction h with
  | nil => simp [wordBatch]
  | @cons state next final entry entries _ hw _ ih =>
    simp only [wordBatch,List.flatMap_cons,batch_entry_word_length,List.length_append] at ih ⊢
    change next.length ≤ state.length + entry.length at hw
    omega

private theorem word_fold_evaluate (m : Machine) (L : ℕ) {state final : Word} {entries : List Word}
    (h : InputBoundedWordFold m state entries final)
    (hLength : (frameWord state (wordBatch entries)).length ≤ L) :
    ∃ steps, steps ≤ entries.length * (m.bound.eval L + 4 * L + 6) ∧
      (wordFoldRun m)^[steps] (some (frameAt m .readLength none (wordBatch entries) state.reverse [] [])) =
        some (frameAt m .readLength none [] final.reverse [] []) := by
  induction h with
  | nil => exact ⟨0, Nat.zero_le _, rfl⟩
  | @cons state next final entry entries hStep hw hrest ih =>
    change next.length ≤ state.length + entry.length at hw
    rw [frameWord_length, show wordBatch (entry :: entries) = batchEntryWord entry ++ wordBatch entries from rfl,
      List.length_append, batch_entry_word_length] at hLength
    have hSize : (frameWord state entry).length ≤ L := by rw [frameWord_length]; omega
    have hSum : state.length + entry.length ≤ L := by omega
    have ht : m.bound.eval (frameWord state entry).length ≤ m.bound.eval L :=
      serial_polynomial_mono m.bound hSize
    have hTail : (frameWord next (wordBatch entries)).length ≤ L := by
      rw [frameWord_length]
      omega
    obtain ⟨p, hp, hpass⟩ := word_fold_execution m state entry next (wordBatch entries) hStep hw
    obtain ⟨q, hq, hend⟩ := ih hTail
    refine ⟨q + p, ?_, ?_⟩
    · rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · rw [Function.iterate_add_apply]
      change (wordFoldRun m)^[q]
        ((wordFoldRun m)^[p] (some (frameAt m .readLength none (batchEntryWord entry ++ wordBatch entries)
          state.reverse [] []))) = _
      rw [hpass, hend]

noncomputable def Machine.foldWords (m : Machine) : Machine where
  tm := wordFoldTM m
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun k => (frameMachine m true).finiteAlphabet k
  bound := Polynomial.X * (m.bound + Polynomial.C 4 * Polynomial.X + Polynomial.C 6) +
    Polynomial.C 3 * Polynomial.X + Polynomial.C 4

/-- Each entry can contribute up to its own length to the retained state. -/
theorem Machine.runs_foldWords_inputBounded (m : Machine) (state : Word) (entries : List Word) (final : Word)
    (h : InputBoundedWordFold m state entries final) :
    (Machine.foldWords m).runs (frameWord state (wordBatch entries)) final := by
  let w := frameWord state (wordBatch entries)
  let L := w.length
  obtain ⟨k, hk, hRun⟩ := word_fold_evaluate m L h le_rfl
  have hp := word_fold_initialize m state (wordBatch entries)
  have hf := word_fold_finish m final
  let steps := final.length + 1 + 1 + k + (state.length + 1 + (state.length + 1))
  refine ⟨⟨⟨steps, ?_⟩, ?_⟩⟩
  · change (wordFoldRun m)^[steps]
      (some (initList (wordFoldTM m) (w.map (Equiv.refl Bool).symm))) =
      some (haltList (wordFoldTM m) (final.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, steps]
    rw [Function.iterate_add_apply, hp, Function.iterate_add_apply, hRun]
    exact hf
  · have hSize : L = 2 * state.length + 1 + (wordBatch entries).length := frameWord_length _ _
    have hFinal := input_bounded_word_fold_length m h
    have hCount : entries.length ≤ L := (word_batch_nonshort entries).trans (by omega)
    have hk' := hk.trans (Nat.mul_le_mul_right _ hCount)
    simp only [Machine.foldWords, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    change steps ≤ L * (m.bound.eval L + 4 * L + 6) + 3 * L + 4
    dsimp only [steps]
    omega

/-- Thread a state whose length never increases through a list of entries. -/
theorem Machine.runs_foldWords_nonincreasing (m : Machine) (state : Word) (entries : List Word) (final : Word)
    (h : NonincreasingWordFold m state entries final) :
    (Machine.foldWords m).runs (frameWord state (wordBatch entries)) final := by
  apply Machine.runs_foldWords_inputBounded
  induction h with
  | nil => exact .nil _
  | cons hStep hWidth _ ih => exact .cons hStep (hWidth.trans (Nat.le_add_right _ _)) ih

theorem Machine.runs_foldWords (m : Machine) (state : Word) (entries : List Word) (final : Word)
    (h : WidthPreservingWordFold m state entries final) :
    (Machine.foldWords m).runs (frameWord state (wordBatch entries)) final := by
  apply Machine.runs_foldWords_nonincreasing
  induction h with
  | nil => exact .nil _
  | cons hStep hWidth _ ih => exact .cons hStep hWidth.ge ih

end BoundedWeights
