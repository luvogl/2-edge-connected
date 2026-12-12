module

public import Solution.Optimization.ExactLP.Machines.WordOperations
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Machines.WordOperations

/-! # Batch evaluation and bounded word folds -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset
open Function Turing

/-- Run the same machine on every length-prefixed word. The outer stacks
retain the unread input and the reverse of the concatenated outputs. -/
private def batchProgram (m : PolyMachine) : FrameLabel m → FrameStmt m
  | .inl l => frameInnerStmt m (m.tm.m l)
  | .inr .readLength =>
    framePop .wire (.branch (fun v => v.2.isSome)
      (.branch frameCache (.push (.inr .counter) (fun _ => true) (frameGoto .readLength))
        (frameGoto .readContext))
      (frameGoto .writeContext))
  | .inr .readContext =>
    framePop .counter (.branch (fun v => v.2.isSome)
      (frameMove .wire .scratch .readContext .halt) (frameGoto .feed))
  | .inr .feed => frameOuterStmt m .feed
  | .inr .unload =>
    .pop (.inl m.tm.k₁) (fun v a => (v.1, a.map m.outputAlphabet))
      (.branch (fun v => v.2.isSome)
        (.push (.inr .context) frameCache (frameGoto .unload)) (frameGoto .readLength))
  | .inr .writeContext => frameMove .context .wire .writeContext .halt
  | .inr _ => .halt

private abbrev batchTM (m : PolyMachine) : FinTM2 :=
  { frameTM m true with m := batchProgram m }

private abbrev batchRun (m : PolyMachine) : Option (FrameCfg m) → Option (FrameCfg m) :=
  fun s => s.bind (batchTM m).step

private theorem batch_run_after {m : PolyMachine} {a b c : FrameCfg m} {n : ℕ}
    (hab : (batchTM m).step a = some b) (hbc : (batchRun m)^[n] (some b) = some c) :
    (batchRun m)^[n + 1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change (batchRun m)^[n] ((batchTM m).step a) = some c
  rwa [hab]

private theorem batch_inner_step (m : PolyMachine) (outer : FrameRegister → Word)
    (c c' : m.tm.Cfg) (h : m.tm.step c = some c') :
    (batchTM m).step (frameInnerCfg m outer c) = some (frameInnerCfg m outer c') := by
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => simp [FinTM2.step] at h
  | some l =>
    have he : TM2.stepAux (m.tm.m l) v S = c' := Option.some.inj h
    subst c'
    exact congrArg some (frame_inner_stmt_runs m outer _ _ _)

private theorem batch_length_more (m : PolyMachine) (w c n : Word) (cache : Option Bool) :
    (batchTM m).step (frameAt m .readLength cache (true :: w) c n []) =
      some (frameAt m .readLength (some true) w c (true :: n) []) := by
  change some (TM2.stepAux (batchProgram m (.inr .readLength)) _ _) = _
  simp only [batchProgram, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto,
    frame_stacks_update_outer, frame_registers_write_wire, frame_registers_write_counter]

private theorem batch_length_delimiter (m : PolyMachine) (w c n : Word) (cache : Option Bool) :
    (batchTM m).step (frameAt m .readLength cache (false :: w) c n []) =
      some (frameAt m .readContext (some false) w c n []) := by
  change some (TM2.stepAux (batchProgram m (.inr .readLength)) _ _) = _
  simp only [batchProgram, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, Bool.cond_false, frameCache, Option.getD_some,
    frameGoto, frame_stacks_update_outer, frame_registers_write_wire]

private theorem batch_length_runs (m : PolyMachine) (k : ℕ) (w c n : Word) (cache : Option Bool) :
    (batchRun m)^[k + 1]
      (some (frameAt m .readLength cache (List.replicate k true ++ false :: w) c n [])) =
      some (frameAt m .readContext (some false) w c (List.replicate k true ++ n) []) := by
  induction k generalizing n cache with
  | zero => exact batch_length_delimiter m w c n cache
  | succ k ih =>
    apply batch_run_after (batch_length_more m _ c n cache)
    simpa only [List.replicate_succ', List.append_eq_has_append, List.append_assoc, List.singleton_append] using
      ih (true :: n) (some true)

private theorem batch_take_bit (m : PolyMachine) (b : Bool) (w c n s : Word) (cache : Option Bool) :
    (batchTM m).step (frameAt m .readContext cache (b :: w) c (true :: n) s) =
      some (frameAt m .readContext (some b) w c n (b :: s)) := by
  change some (TM2.stepAux (batchProgram m (.inr .readContext)) _ _) = _
  simp only [batchProgram, frameMove, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto,
    frame_stacks_update_outer, frame_registers_write_counter, frame_registers_write_wire,
    frame_registers_write_scratch]

private theorem batch_take_done (m : PolyMachine) (w c s : Word) (cache : Option Bool) :
    (batchTM m).step (frameAt m .readContext cache w c [] s) =
      some (frameAt m .feed none w c [] s) := by
  change some (TM2.stepAux (batchProgram m (.inr .readContext)) _ _) = _
  simp only [batchProgram, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, frameGoto, frame_stacks_update_outer,
    frame_registers_write_counter]

private theorem batch_take_runs (m : PolyMachine) (body w c s : Word) (cache : Option Bool) :
    (batchRun m)^[body.length + 1]
      (some (frameAt m .readContext cache (body ++ w) c (List.replicate body.length true) s)) =
      some (frameAt m .feed none w c [] (body.reverse ++ s)) := by
  induction body generalizing s cache with
  | nil => exact batch_take_done m w c s cache
  | cons b body ih =>
    apply batch_run_after (batch_take_bit m b _ c _ s cache)
    simpa only [List.reverse_cons, List.length_cons, List.append_eq_has_append, List.append_assoc,
      List.singleton_append] using ih (b :: s) (some b)

private theorem batch_feed_bit (m : PolyMachine) (b : Bool) (w c s : Word)
    (a : List (m.tm.Γ m.tm.k₀)) (cache : Option Bool) :
    (batchTM m).step (frameAt m .feed cache w c [] (b :: s) (serialOneStack m.tm m.tm.k₀ a)) =
      some (frameAt m .feed (some b) w c [] s
        (serialOneStack m.tm m.tm.k₀ (m.inputAlphabet.symm b :: a))) := by
  change some (TM2.stepAux (frameOuterStmt m .feed) _ _) = _
  simp only [frameOuterStmt, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto,
    frame_stacks_update_outer, frame_registers_write_scratch, frame_stacks_update_inner,
    serial_one_stack_at, frame_one_stack_update]

private theorem batch_feed_done (m : PolyMachine) (w c : Word) (a : List (m.tm.Γ m.tm.k₀))
    (cache : Option Bool) :
    (batchTM m).step (frameAt m .feed cache w c [] [] (serialOneStack m.tm m.tm.k₀ a)) =
      some (frameInnerCfg m (frameRegisters w c [] []) (initList m.tm a)) := by
  change some (TM2.stepAux (frameOuterStmt m .feed) _ _) = _
  simp only [frameOuterStmt, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, frame_stacks_update_outer, frame_registers_write_scratch]
  unfold frameInnerCfg
  rw [serial_init_stack]
  rfl

private theorem batch_feed_runs (m : PolyMachine) (w c s : Word) (a : List (m.tm.Γ m.tm.k₀))
    (cache : Option Bool) :
    (batchRun m)^[s.length + 1]
      (some (frameAt m .feed cache w c [] s (serialOneStack m.tm m.tm.k₀ a))) =
      some (frameInnerCfg m (frameRegisters w c [] [])
        (initList m.tm (s.reverse.map m.inputAlphabet.symm ++ a))) := by
  induction s generalizing a cache with
  | nil => exact batch_feed_done m w c a cache
  | cons b s ih =>
    apply batch_run_after (batch_feed_bit m b w c s a cache)
    simpa only [List.reverse_cons, List.length_cons, List.map_append, List.map_singleton,
      List.append_assoc, List.singleton_append] using ih (m.inputAlphabet.symm b :: a) (some b)

private theorem batch_prepare_entry (m : PolyMachine) (body tail out : Word) :
    (batchRun m)^[body.length + 1 + (body.length + 1) + (body.length + 1)]
      (some (frameAt m .readLength none (batchEntryWord body ++ tail) out [] [])) =
      some (frameInnerCfg m (frameRegisters tail out [] [])
        (initList m.tm (body.map m.inputAlphabet.symm))) := by
  have h₁ := batch_length_runs m body.length (body ++ tail) out [] none
  rw [List.append_nil] at h₁
  have h₂ := batch_take_runs m body tail out [] (some false)
  rw [List.append_nil] at h₂
  have h₃ := batch_feed_runs m tail out body.reverse [] none
  rw [List.length_reverse, List.reverse_reverse, List.append_nil, serial_one_stack_empty] at h₃
  rw [Function.iterate_add_apply]
  simp only [batchEntryWord, List.append_assoc, List.cons_append]
  change (batchRun m)^[body.length + 1 + (body.length + 1)]
    ((batchRun m)^[body.length + 1]
      (some (frameAt m .readLength none (List.replicate body.length true ++ false :: (body ++ tail)) out [] []))) = _
  rw [h₁, Function.iterate_add_apply, h₂]
  exact h₃

private theorem batch_unload_bit (m : PolyMachine) (b : Bool) (w out body : Word) (cache : Option Bool) :
    (batchTM m).step (frameAt m .unload cache w out [] []
      (serialOneStack m.tm m.tm.k₁ ((b :: body).map m.outputAlphabet.symm))) =
      some (frameAt m .unload (some b) w (b :: out) [] []
        (serialOneStack m.tm m.tm.k₁ (body.map m.outputAlphabet.symm))) := by
  change some (TM2.stepAux (batchProgram m (.inr .unload)) _ _) = _
  simp only [batchProgram, TM2.stepAux, frameStacks, List.map_cons, serial_one_stack_at, List.head?_cons,
    Option.map_some, Equiv.apply_symm_apply, List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache,
    Option.getD_some, frameGoto, frame_stacks_update_inner, frame_one_stack_update,
    frame_stacks_update_outer, frameRegisters, frame_registers_write_context]

private theorem batch_unload_done (m : PolyMachine) (w out : Word) (cache : Option Bool) :
    (batchTM m).step (frameAt m .unload cache w out [] [] (serialOneStack m.tm m.tm.k₁ [])) =
      some (frameAt m .readLength none w out [] []) := by
  change some (TM2.stepAux (batchProgram m (.inr .unload)) _ _) = _
  simp only [batchProgram, TM2.stepAux, frameStacks, List.head?_nil, Option.map_none, List.tail_nil,
    Option.isSome_none, Bool.cond_false, frameGoto, frame_stacks_update_inner, serial_one_stack_empty]
  have h := serial_one_stack_empty m.tm m.tm.k₁
  change update (fun _ => []) m.tm.k₁ [] = (fun _ => []) at h
  rw [h]

private theorem batch_unload_runs (m : PolyMachine) (w out body : Word) (cache : Option Bool) :
    (batchRun m)^[body.length + 1]
      (some (frameAt m .unload cache w out [] [] (serialOneStack m.tm m.tm.k₁ (body.map m.outputAlphabet.symm)))) =
      some (frameAt m .readLength none w (body.reverse ++ out) [] []) := by
  induction body generalizing out cache with
  | nil => exact batch_unload_done m w out cache
  | cons b body ih =>
    apply batch_run_after (batch_unload_bit m b w out body cache)
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append] using
      ih (b :: out) (some b)

private theorem batch_halt_entry (m : PolyMachine) (w out body : Word) :
    frameInnerCfg m (frameRegisters w out [] []) (haltList m.tm (body.map m.outputAlphabet.symm)) =
      frameAt m .unload none w out [] [] (serialOneStack m.tm m.tm.k₁ (body.map m.outputAlphabet.symm)) := by
  unfold frameInnerCfg
  rw [serial_halt_stack]
  rfl

private theorem batch_entry_runs (m : PolyMachine) (body output tail acc : Word)
    (hm : m.computes body output) :
    ∃ n, n ≤ 3 * body.length + m.timeBound.eval body.length + output.length + 4 ∧
      (batchRun m)^[n] (some (frameAt m .readLength none (batchEntryWord body ++ tail) acc [] [])) =
        some (frameAt m .readLength none tail (output.reverse ++ acc) [] []) := by
  obtain ⟨h⟩ := hm
  change StateTransition.EvalsToInTime m.tm.step (initList m.tm (body.map m.inputAlphabet.symm))
    (some (haltList m.tm (output.map m.outputAlphabet.symm))) (m.timeBound.eval body.length) at h
  have h₁ := batch_prepare_entry m body tail acc
  have h₂ : (batchRun m)^[h.steps]
      (some (frameInnerCfg m (frameRegisters tail acc [] []) (initList m.tm (body.map m.inputAlphabet.symm)))) =
      some (frameInnerCfg m (frameRegisters tail acc [] []) (haltList m.tm (output.map m.outputAlphabet.symm))) :=
    lift_successful_iteration m.tm.step (batchTM m).step (frameInnerCfg m (frameRegisters tail acc [] []))
      (batch_inner_step m _) h.steps _ _ h.evals_in_steps
  have h₃ := batch_unload_runs m tail acc output none
  let n := output.length + 1 + h.steps + (body.length + 1 + (body.length + 1) + (body.length + 1))
  refine ⟨n, ?_, ?_⟩
  · have ht := h.steps_le_m
    dsimp only [n]
    omega
  · dsimp only [n]
    rw [Function.iterate_add_apply, h₁, Function.iterate_add_apply, h₂, batch_halt_entry]
    exact h₃

private theorem batch_evaluate (m : PolyMachine) (L : ℕ) (inputs outputs : List Word)
    (h : List.Forall₂ m.computes inputs outputs) (hLength : (wordBatch inputs).length ≤ L) (acc : Word) :
    let push := (polyMachineOutputBound m).eval L
    let time := m.timeBound.eval L
    ∃ n, n ≤ 2 * (wordBatch inputs).length + inputs.length * (time + push + 2) ∧
      (batchRun m)^[n] (some (frameAt m .readLength none (wordBatch inputs) acc [] [])) =
        some (frameAt m .readLength none [] (outputs.flatten.reverse ++ acc) [] []) ∧
      outputs.flatten.length ≤ inputs.length * push := by
  induction h generalizing acc with
  | nil => exact ⟨0, Nat.zero_le _, rfl, Nat.zero_le _⟩
  | @cons body output bodies remaining hEntry hRest ih =>
    intro push time
    have hWire : (wordBatch (body :: bodies)).length = 2 * body.length + 1 + (wordBatch bodies).length := by
      change (batchEntryWord body ++ wordBatch bodies).length = _
      rw [List.length_append, batch_entry_word_length]
    have hBody : body.length ≤ L := by rw [hWire] at hLength; omega
    have hTail : (wordBatch bodies).length ≤ L := by rw [hWire] at hLength; omega
    have hOutput : output.length ≤ push :=
      (poly_machine_output_length m body output hEntry).trans
        (serial_polynomial_mono (polyMachineOutputBound m) hBody)
    have hTime : m.timeBound.eval body.length ≤ time := serial_polynomial_mono m.timeBound hBody
    obtain ⟨n, hn, hs⟩ := batch_entry_runs m body output (wordBatch bodies) acc hEntry
    obtain ⟨r, hr, hfinish, hfinishSize⟩ := ih hTail (output.reverse ++ acc)
    refine ⟨r + n, ?_, ?_, ?_⟩
    · rw [hWire, List.length_cons, Nat.add_mul, Nat.one_mul]
      change r ≤ 2 * (wordBatch bodies).length + bodies.length * (time + push + 2) at hr
      omega
    · rw [Function.iterate_add_apply]
      change (batchRun m)^[r]
        ((batchRun m)^[n] (some (frameAt m .readLength none
          (batchEntryWord body ++ wordBatch bodies) acc [] []))) = _
      rw [hs, hfinish]
      simp only [List.flatten_cons, List.reverse_append, List.append_assoc]
    · rw [List.flatten_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      exact (Nat.add_le_add hOutput hfinishSize).trans_eq (Nat.add_comm _ _)

private theorem batch_begin_output (m : PolyMachine) (acc : Word) :
    (batchTM m).step (frameAt m .readLength none [] acc [] []) =
      some (frameAt m .writeContext none [] acc [] []) := by
  change some (TM2.stepAux (batchProgram m (.inr .readLength)) _ _) = _
  simp only [batchProgram, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, frameGoto, frame_stacks_update_outer,
    frame_registers_write_wire]

private theorem batch_output_bit (m : PolyMachine) (b : Bool) (w acc : Word) (cache : Option Bool) :
    (batchTM m).step (frameAt m .writeContext cache w (b :: acc) [] []) =
      some (frameAt m .writeContext (some b) (b :: w) acc [] []) := by
  change some (TM2.stepAux (batchProgram m (.inr .writeContext)) _ _) = _
  simp only [batchProgram, frameMove, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto,
    frame_stacks_update_outer, frame_registers_write_wire, frame_registers_write_context]

private theorem batch_output_done (m : PolyMachine) (w : Word) (cache : Option Bool) :
    (batchTM m).step (frameAt m .writeContext cache w [] [] []) = some (haltList (batchTM m) w) := by
  change some (TM2.stepAux (batchProgram m (.inr .writeContext)) _ _) = _
  simp only [batchProgram, frameMove, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, frame_stacks_update_outer, frame_registers_write_context]
  have hs : (haltList (batchTM m) w).stk = frameStacks m (fun _ => []) (frameRegisters w [] [] []) := by
    funext k
    rcases k with k | k
    · rfl
    · cases k <;> rfl
  exact congrArg (fun S => some (⟨none, (m.tm.initialState, none), S⟩ : FrameCfg m)) hs.symm

private theorem batch_output_runs (m : PolyMachine) (w acc : Word) (cache : Option Bool) :
    (batchRun m)^[acc.length + 1] (some (frameAt m .writeContext cache w acc [] [])) =
      some (haltList (batchTM m) (acc.reverse ++ w)) := by
  induction acc generalizing w cache with
  | nil => exact batch_output_done m w cache
  | cons b acc ih =>
    apply batch_run_after (batch_output_bit m b w acc cache)
    exact (ih (b :: w) (some b)).trans (by
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      rfl)

private theorem batch_finish (m : PolyMachine) (w : Word) :
    (batchRun m)^[w.length + 1 + 1] (some (frameAt m .readLength none [] w.reverse [] [])) =
      some (haltList (batchTM m) w) := by
  apply batch_run_after (batch_begin_output m w.reverse)
  have h := batch_output_runs m [] w.reverse none
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at h
  exact h

private noncomputable def batchMachine (m : PolyMachine) : PolyMachine where
  tm := batchTM m
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun k => (framePolyMachine m true).finiteAlphabet k
  timeBound := Polynomial.X * (m.timeBound + Polynomial.C 2 * polyMachineOutputBound m + Polynomial.C 4) +
    Polynomial.C 2

/-- Execute the same clocked machine on every word in a length-prefixed list.
Its output is the concatenation of the outputs in input order. -/
private theorem batch_machine_computes (m : PolyMachine) (inputs outputs : List Word)
    (h : List.Forall₂ m.computes inputs outputs) :
    (batchMachine m).computes (wordBatch inputs) outputs.flatten := by
  let w := wordBatch inputs
  let L := w.length
  let out := outputs.flatten
  obtain ⟨steps, ht, he, hlen⟩ := batch_evaluate m L inputs outputs h le_rfl []
  rw [List.append_nil] at he
  have h₀ : initList (batchTM m) w = frameAt m .readLength none w [] [] [] :=
    frame_initial m true w
  have h₁ := batch_finish m out
  refine ⟨⟨⟨out.length + 1 + 1 + steps, ?_⟩, ?_⟩⟩
  · change (batchRun m)^[out.length + 1 + 1 + steps]
      (some (initList (batchTM m) (w.map (Equiv.refl Bool).symm))) =
      some (haltList (batchTM m) (out.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id]
    rw [h₀, Function.iterate_add_apply, he]
    exact h₁
  · let p := m.timeBound.eval L
    let q := (polyMachineOutputBound m).eval L
    have hcount : inputs.length ≤ L := word_batch_nonshort inputs
    have ht' : steps ≤ 2 * L + L * (p + q + 2) :=
      ht.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcount) _)
    have hlen' : out.length ≤ L * q := hlen.trans (Nat.mul_le_mul_right _ hcount)
    simp only [batchMachine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    change out.length + 1 + 1 + steps ≤ L * (p + 2 * q + 4) + 2
    calc
      _ ≤ L * q + 2 + (2 * L + L * (p + q + 2)) := by omega
      _ = _ := by ring

/-- Read the initial state, then feed the current state and the next entry
to the inner machine. Its output replaces the state. -/
private def wordFoldProgram (m : PolyMachine) : FrameLabel m → FrameStmt m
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

private abbrev wordFoldTM (m : PolyMachine) : FinTM2 :=
  { batchTM m with main := .inr .duplicate, m := wordFoldProgram m }

private abbrev wordFoldRun (m : PolyMachine) : Option (FrameCfg m) → Option (FrameCfg m) :=
  fun c => c.bind (wordFoldTM m).step

private theorem word_fold_run_after {m : PolyMachine} {a b c : FrameCfg m} {n : ℕ}
    (hab : (wordFoldTM m).step a = some b) (hbc : (wordFoldRun m)^[n] (some b) = some c) :
    (wordFoldRun m)^[n + 1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change (wordFoldRun m)^[n] ((wordFoldTM m).step a) = some c
  rwa [hab]

private theorem word_fold_inner_step (m : PolyMachine) (outer : FrameRegister → Word)
    (c c' : m.tm.Cfg) (h : m.tm.step c = some c') :
    (wordFoldTM m).step (frameInnerCfg m outer c) = some (frameInnerCfg m outer c') := by
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => simp [FinTM2.step] at h
  | some l =>
    have he : TM2.stepAux (m.tm.m l) v S = c' := Option.some.inj h
    subst c'
    exact congrArg some (frame_inner_stmt_runs m outer _ _ _)

private theorem word_fold_initial_count (m : PolyMachine) (w k : Word) (cache : Option Bool) :
    (wordFoldTM m).step (frameAt m .duplicate cache (true :: w) [] k []) =
      some (frameAt m .duplicate (some true) w [] (true :: k) []) := by
  change some (TM2.stepAux (wordFoldProgram m (.inr .duplicate)) _ _) = _
  simp only [wordFoldProgram, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto,
    frame_stacks_update_outer, frame_registers_write_wire, frame_registers_write_counter]

private theorem word_fold_initial_delimiter (m : PolyMachine) (w k : Word) (cache : Option Bool) :
    (wordFoldTM m).step (frameAt m .duplicate cache (false :: w) [] k []) =
      some (frameAt m .readPayload (some false) w [] k []) := by
  change some (TM2.stepAux (wordFoldProgram m (.inr .duplicate)) _ _) = _
  simp only [wordFoldProgram, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, Bool.cond_false, frameCache, Option.getD_some,
    frameGoto, frame_stacks_update_outer, frame_registers_write_wire]

private theorem word_fold_initial_count_runs (m : PolyMachine) (n : ℕ) (w k : Word) (cache : Option Bool) :
    (wordFoldRun m)^[n + 1]
      (some (frameAt m .duplicate cache (List.replicate n true ++ false :: w) [] k [])) =
      some (frameAt m .readPayload (some false) w [] (List.replicate n true ++ k) []) := by
  induction n generalizing k cache with
  | zero => exact word_fold_initial_delimiter m w k cache
  | succ n ih =>
    apply word_fold_run_after (word_fold_initial_count m _ k cache)
    simpa only [List.replicate_succ', List.append_eq_has_append, List.append_assoc, List.singleton_append] using
      ih (true :: k) (some true)

private theorem word_fold_initial_bit (m : PolyMachine) (b : Bool) (w c k : Word) (cache : Option Bool) :
    (wordFoldTM m).step (frameAt m .readPayload cache (b :: w) c (true :: k) []) =
      some (frameAt m .readPayload (some b) w (b :: c) k []) := by
  change some (TM2.stepAux (wordFoldProgram m (.inr .readPayload)) _ _) = _
  simp only [wordFoldProgram, frameMove, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto,
    frame_stacks_update_outer, frame_registers_write_wire, frame_registers_write_counter,
    frame_registers_write_context]

private theorem word_fold_initial_done (m : PolyMachine) (w c : Word) (cache : Option Bool) :
    (wordFoldTM m).step (frameAt m .readPayload cache w c [] []) =
      some (frameAt m .readLength none w c [] []) := by
  change some (TM2.stepAux (wordFoldProgram m (.inr .readPayload)) _ _) = _
  simp only [wordFoldProgram, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, frameGoto, frame_stacks_update_outer,
    frame_registers_write_counter]

private theorem word_fold_initial_bits_runs (m : PolyMachine) (state w c : Word) (cache : Option Bool) :
    (wordFoldRun m)^[state.length + 1]
      (some (frameAt m .readPayload cache (state ++ w) c (List.replicate state.length true) [])) =
      some (frameAt m .readLength none w (state.reverse ++ c) [] []) := by
  induction state generalizing c cache with
  | nil => exact word_fold_initial_done m w c cache
  | cons b state ih =>
    apply word_fold_run_after (word_fold_initial_bit m b _ c _ cache)
    simpa only [List.reverse_cons, List.length_cons, List.append_eq_has_append, List.append_assoc,
      List.singleton_append] using ih (b :: c) (some b)

private theorem word_fold_initialize (m : PolyMachine) (state tail : Word) :
    (wordFoldRun m)^[state.length + 1 + (state.length + 1)]
      (some (initList (wordFoldTM m) (slackContextWord state tail))) =
      some (frameAt m .readLength none tail state.reverse [] []) := by
  let w := slackContextWord state tail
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

private theorem word_fold_length_runs (m : PolyMachine) (n : ℕ) (w c k : Word) (cache : Option Bool) :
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

private theorem word_fold_take_runs (m : PolyMachine) (body w c s : Word) (cache : Option Bool) :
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

private theorem word_fold_feed_done (m : PolyMachine) (w c : Word)
    (a : List (m.tm.Γ m.tm.k₀)) (cache : Option Bool) :
    (wordFoldTM m).step (frameAt m .feed cache w c [] [] (serialOneStack m.tm m.tm.k₀ a)) =
      some (frameAt m .writePayload none w c [] [] (serialOneStack m.tm m.tm.k₀ a)) := by
  change some (TM2.stepAux (wordFoldProgram m (.inr .feed)) _ _) = _
  simp only [wordFoldProgram, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, frameGoto, frame_stacks_update_outer,
    frame_registers_write_scratch]

private theorem word_fold_feed_runs (m : PolyMachine) (w c s : Word)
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

private theorem word_fold_state_bit (m : PolyMachine) (b : Bool) (w c k : Word)
    (a : List (m.tm.Γ m.tm.k₀)) (cache : Option Bool) :
    (wordFoldTM m).step (frameAt m .writePayload cache w (b :: c) k [] (serialOneStack m.tm m.tm.k₀ a)) =
      some (frameAt m .writePayload (some b) w c (true :: k) []
        (serialOneStack m.tm m.tm.k₀ (m.inputAlphabet.symm b :: a))) := by
  change some (TM2.stepAux (wordFoldProgram m (.inr .writePayload)) _ _) = _
  simp only [wordFoldProgram, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto,
    frame_stacks_update_outer, frame_registers_write_context, frame_registers_write_counter, frame_stacks_update_inner,
    serial_one_stack_at, frame_one_stack_update]

private theorem word_fold_state_done (m : PolyMachine) (w k : Word) (a : List (m.tm.Γ m.tm.k₀))
    (cache : Option Bool) :
    (wordFoldTM m).step (frameAt m .writePayload cache w [] k [] (serialOneStack m.tm m.tm.k₀ a)) =
      some (frameAt m .writeLength none w [] k [] (serialOneStack m.tm m.tm.k₀ (m.inputAlphabet.symm false :: a))) := by
  change some (TM2.stepAux (wordFoldProgram m (.inr .writePayload)) _ _) = _
  simp only [wordFoldProgram, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, frameGoto, frame_stacks_update_outer,
    frame_registers_write_context, frame_stacks_update_inner, serial_one_stack_at, frame_one_stack_update]

private theorem word_fold_state_runs (m : PolyMachine) (w c k : Word) (a : List (m.tm.Γ m.tm.k₀))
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

private theorem word_fold_prefix_bit (m : PolyMachine) (w k : Word) (a : List (m.tm.Γ m.tm.k₀))
    (cache : Option Bool) :
    (wordFoldTM m).step (frameAt m .writeLength cache w [] (true :: k) [] (serialOneStack m.tm m.tm.k₀ a)) =
      some (frameAt m .writeLength (some true) w [] k [] (serialOneStack m.tm m.tm.k₀ (m.inputAlphabet.symm true :: a))) := by
  change some (TM2.stepAux (wordFoldProgram m (.inr .writeLength)) _ _) = _
  simp only [wordFoldProgram, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameGoto, frame_stacks_update_outer,
    frame_registers_write_counter, frame_stacks_update_inner, serial_one_stack_at, frame_one_stack_update]

private theorem word_fold_prefix_done (m : PolyMachine) (w : Word) (a : List (m.tm.Γ m.tm.k₀))
    (cache : Option Bool) :
    (wordFoldTM m).step (frameAt m .writeLength cache w [] [] [] (serialOneStack m.tm m.tm.k₀ a)) =
      some (frameInnerCfg m (frameRegisters w [] [] []) (initList m.tm a)) := by
  change some (TM2.stepAux (wordFoldProgram m (.inr .writeLength)) _ _) = _
  simp only [wordFoldProgram, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, frame_stacks_update_outer, frame_registers_write_counter]
  unfold frameInnerCfg
  rw [serial_init_stack]
  rfl

private theorem word_fold_prefix_runs (m : PolyMachine) (n : ℕ) (w : Word)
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

private theorem word_fold_prepare_entry (m : PolyMachine) (state entry tail : Word) :
    (wordFoldRun m)^[state.length + 1 + (state.length + 1) + (entry.length + 1) +
      (entry.length + 1) + (entry.length + 1)]
      (some (frameAt m .readLength none (batchEntryWord entry ++ tail) state.reverse [] [])) =
      some (frameInnerCfg m (frameRegisters tail [] [] [])
        (initList m.tm ((slackContextWord state entry).map m.inputAlphabet.symm))) := by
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
  simpa only [slackContextWord, List.map_append, List.map_replicate, List.map_cons] using h₅

private theorem word_fold_unload_runs (m : PolyMachine) (w acc body : Word) (cache : Option Bool) :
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

private theorem word_fold_execution (m : PolyMachine) (state entry next tail : Word)
    (he : m.computes (slackContextWord state entry) next) (hw : next.length ≤ state.length) :
    ∃ k, k ≤ m.timeBound.eval (slackContextWord state entry).length + 3 * (state.length + entry.length) + 6 ∧
      (wordFoldRun m)^[k] (some (frameAt m .readLength none (batchEntryWord entry ++ tail) state.reverse [] [])) =
        some (frameAt m .readLength none tail next.reverse [] []) := by
  obtain ⟨run⟩ := he
  change StateTransition.EvalsToInTime m.tm.step (initList m.tm ((slackContextWord state entry).map m.inputAlphabet.symm))
    (some (haltList m.tm (next.map m.outputAlphabet.symm))) (m.timeBound.eval (slackContextWord state entry).length) at run
  let prep := state.length + 1 + (state.length + 1) + (entry.length + 1) + (entry.length + 1) + (entry.length + 1)
  have hPrep := word_fold_prepare_entry m state entry tail
  have hInner : (wordFoldRun m)^[run.steps]
      (some (frameInnerCfg m (frameRegisters tail [] [] [])
        (initList m.tm ((slackContextWord state entry).map m.inputAlphabet.symm)))) =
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

private theorem word_fold_output_runs (m : PolyMachine) (w acc : Word) (cache : Option Bool) :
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

private theorem word_fold_finish (m : PolyMachine) (w : Word) :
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
private inductive WordFoldTrace (m : PolyMachine) (width : ℕ → ℕ → Prop) : Word → List Word → Word → Prop
  | nil (state : Word) : WordFoldTrace m width state [] state
  | cons {state next final entry : Word} {entries : List Word}
      (h : m.computes (slackContextWord state entry) next)
      (hw : width state.length next.length) (later : WordFoldTrace m width next entries final) :
      WordFoldTrace m width state (entry :: entries) final

private abbrev WidthPreservingWordFold (m : PolyMachine) := WordFoldTrace m Eq

private abbrev NonincreasingWordFold (m : PolyMachine) := WordFoldTrace m (fun before after => after ≤ before)

private theorem width_preserving_word_fold_length (m : PolyMachine) {state final : Word} {entries : List Word}
    (h : WidthPreservingWordFold m state entries final) : final.length = state.length := by
  induction h with
  | nil => rfl
  | cons _ hWidth _ ih => exact ih.trans hWidth.symm

private theorem nonincreasing_word_fold_length (m : PolyMachine) {state final : Word} {entries : List Word}
    (h : NonincreasingWordFold m state entries final) : final.length ≤ state.length := by
  induction h with
  | nil => exact le_rfl
  | cons _ hWidth _ ih => exact ih.trans hWidth

private theorem word_fold_evaluate (m : PolyMachine) (L : ℕ) {state final : Word} {entries : List Word}
    (h : NonincreasingWordFold m state entries final)
    (hLength : (slackContextWord state (wordBatch entries)).length ≤ L) :
    ∃ steps, steps ≤ entries.length * (m.timeBound.eval L + 3 * L + 6) ∧
      (wordFoldRun m)^[steps] (some (frameAt m .readLength none (wordBatch entries) state.reverse [] [])) =
        some (frameAt m .readLength none [] final.reverse [] []) := by
  induction h with
  | nil => exact ⟨0, Nat.zero_le _, rfl⟩
  | @cons state next final entry entries hStep hw hrest ih =>
    rw [slack_context_word_length, show wordBatch (entry :: entries) = batchEntryWord entry ++ wordBatch entries from rfl,
      List.length_append, batch_entry_word_length] at hLength
    have hSize : (slackContextWord state entry).length ≤ L := by rw [slack_context_word_length]; omega
    have hSum : state.length + entry.length ≤ L := by omega
    have ht : m.timeBound.eval (slackContextWord state entry).length ≤ m.timeBound.eval L :=
      serial_polynomial_mono m.timeBound hSize
    have hTail : (slackContextWord next (wordBatch entries)).length ≤ L := by
      rw [slack_context_word_length]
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

private noncomputable def wordFoldMachine (m : PolyMachine) : PolyMachine where
  tm := wordFoldTM m
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun k => (framePolyMachine m true).finiteAlphabet k
  timeBound := Polynomial.X * (m.timeBound + Polynomial.C 3 * Polynomial.X + Polynomial.C 6) +
    Polynomial.C 3 * Polynomial.X + Polynomial.C 4

/-- Thread a state whose length never increases through a list of entries. -/
private theorem word_fold_machine_computes_nonincreasing (m : PolyMachine) (state : Word) (entries : List Word) (final : Word)
    (h : NonincreasingWordFold m state entries final) :
    (wordFoldMachine m).computes (slackContextWord state (wordBatch entries)) final := by
  let w := slackContextWord state (wordBatch entries)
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
  · have hSize : L = 2 * state.length + 1 + (wordBatch entries).length := slack_context_word_length _ _
    have hFinal := nonincreasing_word_fold_length m h
    have hCount : entries.length ≤ L := (word_batch_nonshort entries).trans (by omega)
    have hk' := hk.trans (Nat.mul_le_mul_right _ hCount)
    simp only [wordFoldMachine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    change steps ≤ L * (m.timeBound.eval L + 3 * L + 6) + 3 * L + 4
    dsimp only [steps]
    omega

private theorem word_fold_machine_computes (m : PolyMachine) (state : Word) (entries : List Word) (final : Word)
    (h : WidthPreservingWordFold m state entries final) :
    (wordFoldMachine m).computes (slackContextWord state (wordBatch entries)) final := by
  apply word_fold_machine_computes_nonincreasing
  induction h with
  | nil => exact .nil _
  | cons hStep hWidth _ ih => exact .cons hStep hWidth.ge ih

private def sharedBatchWord (shared : Word) (prefixes : List Word) : Word :=
  wordBatch (prefixes.map (fun entry => entry ++ shared))

private theorem shared_batch_word_length (shared : Word) (prefixes : List Word) :
    (sharedBatchWord shared prefixes).length = (wordBatch prefixes).length + 2 * shared.length * prefixes.length := by
  induction prefixes with
  | nil => simp [sharedBatchWord, wordBatch]
  | cons head tail ih =>
    change (batchEntryWord (head ++ shared) ++ sharedBatchWord shared tail).length =
      (batchEntryWord head ++ wordBatch tail).length + 2 * shared.length * (head :: tail).length
    simp only [List.length_append, batch_entry_word_length, ih, List.length_cons]
    ring

private inductive SharedBatchRegister
  | wire | shared | savedShared | sharedTicks | savedTicks | remaining | output
  deriving DecidableEq

private instance : Fintype SharedBatchRegister where
  elems := {.wire, .shared, .savedShared, .sharedTicks, .savedTicks, .remaining, .output}
  complete k := by cases k <;> simp

private inductive SharedBatchPhase
  | readSharedLength | readShared | restoreShared | readEntryLength | writeSharedLength | restoreSharedLength
  | writeEntry | writeShared | clearSharedLength | clearShared | print
  deriving DecidableEq

private instance : Fintype SharedBatchPhase where
  elems := {.readSharedLength, .readShared, .restoreShared, .readEntryLength, .writeSharedLength,
    .restoreSharedLength, .writeEntry, .writeShared, .clearSharedLength, .clearShared, .print}
  complete p := by cases p <;> simp

private abbrev SharedBatchStmt :=
  TM2.Stmt (fun _ : SharedBatchRegister => Bool) SharedBatchPhase (Option Bool)

private abbrev SharedBatchCfg :=
  TM2.Cfg (fun _ : SharedBatchRegister => Bool) SharedBatchPhase (Option Bool)

private def shareGoto (phase : SharedBatchPhase) : SharedBatchStmt := .goto fun _ => phase

private def sharePop (k : SharedBatchRegister) (next : SharedBatchStmt) : SharedBatchStmt :=
  .pop k (fun _ b => b) next

private def shareBit (v : Option Bool) : Bool := v.getD false

private def sharePushTick (k : SharedBatchRegister) (next : SharedBatchStmt) : SharedBatchStmt :=
  .push k (fun _ => true) next

private def shareTransfer (src dst : SharedBatchRegister) (again : SharedBatchPhase) (done : SharedBatchStmt) :
    SharedBatchStmt :=
  sharePop src (.branch Option.isSome (.push dst shareBit (shareGoto again)) done)

private def shareClear (src : SharedBatchRegister) (again next : SharedBatchPhase) : SharedBatchStmt :=
  sharePop src (.branch Option.isSome (shareGoto again) (shareGoto next))

private def sharedBatchProgram : SharedBatchPhase → SharedBatchStmt
  | .readSharedLength =>
    sharePop .wire (.branch Option.isSome
      (.branch shareBit (sharePushTick .remaining (shareGoto .readSharedLength)) (shareGoto .readShared)) .halt)
  | .readShared =>
    sharePop .remaining (.branch Option.isSome
      (sharePop .wire (.branch Option.isSome
        (.push .savedShared shareBit (sharePushTick .sharedTicks (shareGoto .readShared))) .halt))
      (shareGoto .restoreShared))
  | .restoreShared => shareTransfer .savedShared .shared .restoreShared (shareGoto .readEntryLength)
  | .readEntryLength =>
    sharePop .wire (.branch Option.isSome
      (.branch shareBit (sharePushTick .remaining (sharePushTick .output (shareGoto .readEntryLength)))
        (shareGoto .writeSharedLength))
      (shareGoto .clearSharedLength))
  | .writeSharedLength =>
    sharePop .sharedTicks (.branch Option.isSome
      (.push .savedTicks shareBit (.push .output shareBit (shareGoto .writeSharedLength)))
      (.push .output (fun _ => false) (shareGoto .restoreSharedLength)))
  | .restoreSharedLength => shareTransfer .savedTicks .sharedTicks .restoreSharedLength (shareGoto .writeEntry)
  | .writeEntry =>
    sharePop .remaining (.branch Option.isSome
      (sharePop .wire (.branch Option.isSome (.push .output shareBit (shareGoto .writeEntry)) .halt))
      (shareGoto .writeShared))
  | .writeShared =>
    sharePop .shared (.branch Option.isSome
      (.push .savedShared shareBit (.push .output shareBit (shareGoto .writeShared)))
      (shareGoto .restoreShared))
  | .clearSharedLength => shareClear .sharedTicks .clearSharedLength .clearShared
  | .clearShared => shareClear .shared .clearShared .print
  | .print => shareTransfer .output .wire .print .halt

private abbrev sharedBatchTM : FinTM2 where
  K := SharedBatchRegister
  k₀ := .wire
  k₁ := .wire
  Γ := fun _ => Bool
  Λ := SharedBatchPhase
  main := .readSharedLength
  σ := Option Bool
  initialState := none
  m := sharedBatchProgram

private def shareRegisters (wire shared savedShared sharedTicks savedTicks remaining output : Word) :
    SharedBatchRegister → Word
  | .wire => wire
  | .shared => shared
  | .savedShared => savedShared
  | .sharedTicks => sharedTicks
  | .savedTicks => savedTicks
  | .remaining => remaining
  | .output => output

private theorem share_set_wire (w h s t u k o v : Word) :
    update (shareRegisters w h s t u k o) .wire v = shareRegisters v h s t u k o := by funext j; cases j <;> rfl
private theorem share_set_shared (w h s t u k o v : Word) :
    update (shareRegisters w h s t u k o) .shared v = shareRegisters w v s t u k o := by funext j; cases j <;> rfl
private theorem share_set_saved_shared (w h s t u k o v : Word) :
    update (shareRegisters w h s t u k o) .savedShared v = shareRegisters w h v t u k o := by funext j; cases j <;> rfl
private theorem share_set_shared_ticks (w h s t u k o v : Word) :
    update (shareRegisters w h s t u k o) .sharedTicks v = shareRegisters w h s v u k o := by funext j; cases j <;> rfl
private theorem share_set_saved_ticks (w h s t u k o v : Word) :
    update (shareRegisters w h s t u k o) .savedTicks v = shareRegisters w h s t v k o := by funext j; cases j <;> rfl
private theorem share_set_remaining (w h s t u k o v : Word) :
    update (shareRegisters w h s t u k o) .remaining v = shareRegisters w h s t u v o := by funext j; cases j <;> rfl
private theorem share_set_output (w h s t u k o v : Word) :
    update (shareRegisters w h s t u k o) .output v = shareRegisters w h s t u k v := by funext j; cases j <;> rfl

private abbrev shareAt (phase : SharedBatchPhase) (cache : Option Bool) (w h s t u k o : Word) : SharedBatchCfg :=
  ⟨some phase, cache, shareRegisters w h s t u k o⟩

private abbrev shareRun : Option SharedBatchCfg → Option SharedBatchCfg :=
  fun c => c.bind sharedBatchTM.step

private theorem share_run_after {a b c : SharedBatchCfg} {n : ℕ}
    (hab : sharedBatchTM.step a = some b) (hbc : shareRun^[n] (some b) = some c) :
    shareRun^[n + 1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change shareRun^[n] (sharedBatchTM.step a) = some c
  rwa [hab]

private theorem share_header_bit (bit : Bool) (w k : Word) (cache : Option Bool) :
    sharedBatchTM.step (shareAt .readSharedLength cache (bit :: w) [] [] [] [] k []) =
      some (if bit then shareAt .readSharedLength (some true) w [] [] [] [] (true :: k) []
        else shareAt .readShared (some false) w [] [] [] [] k []) := by
  cases bit <;> change some (TM2.stepAux (sharedBatchProgram .readSharedLength) _ _) = _
  all_goals simp only [sharedBatchProgram, sharePop, TM2.stepAux, shareRegisters, List.head?_cons, List.tail_cons,
    Option.isSome_some, Bool.cond_true, Bool.cond_false, shareBit, Option.getD_some, sharePushTick, shareGoto,
    share_set_wire, share_set_remaining, Bool.false_eq_true, ite_true, ite_false]

private theorem share_header_runs (width : ℕ) (w k : Word) (cache : Option Bool) :
    shareRun^[width + 1] (some (shareAt .readSharedLength cache
      (List.replicate width true ++ false :: w) [] [] [] [] k [])) =
      some (shareAt .readShared (some false) w [] [] [] [] (List.replicate width true ++ k) []) := by
  induction width generalizing k cache with
  | zero => exact share_header_bit false w k cache
  | succ n ih =>
    apply share_run_after (share_header_bit true (List.replicate n true ++ false :: w) k cache)
    simpa only [ite_true, List.replicate_succ', List.append_assoc, List.singleton_append]
      using ih (true :: k) (some true)

private theorem share_read_shared_bit (bit : Bool) (w s t k : Word) (cache : Option Bool) :
    sharedBatchTM.step (shareAt .readShared cache (bit :: w) [] s t [] (true :: k) []) =
      some (shareAt .readShared (some bit) w [] (bit :: s) (true :: t) [] k []) := by
  change some (TM2.stepAux (sharedBatchProgram .readShared) _ _) = _
  simp only [sharedBatchProgram, sharePop, TM2.stepAux, shareRegisters, List.head?_cons, List.tail_cons,
    Option.isSome_some, Bool.cond_true, shareBit, Option.getD_some, sharePushTick, shareGoto,
    share_set_remaining, share_set_wire, share_set_saved_shared, share_set_shared_ticks]

private theorem share_read_shared_end (w s t : Word) (cache : Option Bool) :
    sharedBatchTM.step (shareAt .readShared cache w [] s t [] [] []) =
      some (shareAt .restoreShared none w [] s t [] [] []) := by
  change some (TM2.stepAux (sharedBatchProgram .readShared) _ _) = _
  simp only [sharedBatchProgram, sharePop, TM2.stepAux, shareRegisters, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false, shareGoto, share_set_remaining]

private theorem share_read_shared_runs (shared w s t : Word) (cache : Option Bool) :
    shareRun^[shared.length + 1]
      (some (shareAt .readShared cache (shared ++ w) [] s t [] (List.replicate shared.length true) [])) =
      some (shareAt .restoreShared none w [] (shared.reverse ++ s) (List.replicate shared.length true ++ t) [] [] []) := by
  induction shared generalizing s t cache with
  | nil => exact share_read_shared_end w s t cache
  | cons bit shared ih =>
    apply share_run_after (share_read_shared_bit bit (shared ++ w) s t (List.replicate shared.length true) cache)
    rw [List.reverse_cons, List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append,
      List.append_assoc, List.singleton_append]
    exact ih (bit :: s) (true :: t) (some bit)

private theorem share_restore_shared_bit (bit : Bool) (w h s t o : Word) (cache : Option Bool) :
    sharedBatchTM.step (shareAt .restoreShared cache w h (bit :: s) t [] [] o) =
      some (shareAt .restoreShared (some bit) w (bit :: h) s t [] [] o) := by
  change some (TM2.stepAux (sharedBatchProgram .restoreShared) _ _) = _
  simp only [sharedBatchProgram, shareTransfer, sharePop, TM2.stepAux, shareRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, shareBit, Option.getD_some, shareGoto,
    share_set_saved_shared, share_set_shared]

private theorem share_restore_shared_end (w h t o : Word) (cache : Option Bool) :
    sharedBatchTM.step (shareAt .restoreShared cache w h [] t [] [] o) =
      some (shareAt .readEntryLength none w h [] t [] [] o) := by
  change some (TM2.stepAux (sharedBatchProgram .restoreShared) _ _) = _
  simp only [sharedBatchProgram, shareTransfer, sharePop, TM2.stepAux, shareRegisters, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, shareGoto, share_set_saved_shared]

private theorem share_restore_shared_runs (w h s t o : Word) (cache : Option Bool) :
    shareRun^[s.length + 1] (some (shareAt .restoreShared cache w h s t [] [] o)) =
      some (shareAt .readEntryLength none w (s.reverse ++ h) [] t [] [] o) := by
  induction s generalizing h cache with
  | nil => exact share_restore_shared_end w h t o cache
  | cons bit s ih =>
    change shareRun^[s.length + 1 + 1] (some (shareAt .restoreShared cache w h (bit :: s) t [] [] o)) = _
    apply share_run_after (share_restore_shared_bit bit w h s t o cache)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (bit :: h) (some bit)

private theorem share_prepare (shared tail : Word) :
    shareRun^[shared.length + 1 + (shared.length + 1) + (shared.length + 1)]
      (some (initList sharedBatchTM (slackContextWord shared tail))) =
      some (shareAt .readEntryLength none tail shared [] (List.replicate shared.length true) [] [] []) := by
  let w := slackContextWord shared tail
  have hi : initList sharedBatchTM w = shareAt .readSharedLength none w [] [] [] [] [] [] := by
    have hs : (initList sharedBatchTM w).stk = shareRegisters w [] [] [] [] [] [] := by funext k; cases k <;> rfl
    exact congrArg (fun S => (⟨some .readSharedLength, none, S⟩ : SharedBatchCfg)) hs
  have h₁ := share_header_runs shared.length (shared ++ tail) [] none
  have h₂ := share_read_shared_runs shared tail [] [] (some false)
  have h₃ := share_restore_shared_runs tail [] shared.reverse (List.replicate shared.length true) [] none
  rw [List.append_nil] at h₁
  simp only [List.append_nil] at h₂
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h₃
  rw [hi, Function.iterate_add_apply, Function.iterate_add_apply]
  dsimp only [w, slackContextWord]
  rw [h₁, h₂]
  exact h₃

private theorem share_entry_length_bit (bit : Bool) (w h t k o : Word) (cache : Option Bool) :
    sharedBatchTM.step (shareAt .readEntryLength cache (bit :: w) h [] t [] k o) =
      some (if bit then shareAt .readEntryLength (some true) w h [] t [] (true :: k) (true :: o)
        else shareAt .writeSharedLength (some false) w h [] t [] k o) := by
  cases bit <;> change some (TM2.stepAux (sharedBatchProgram .readEntryLength) _ _) = _
  all_goals simp only [sharedBatchProgram, sharePop, TM2.stepAux, shareRegisters, List.head?_cons, List.tail_cons,
    Option.isSome_some, Bool.cond_true, Bool.cond_false, shareBit, Option.getD_some, sharePushTick, shareGoto,
    share_set_wire, share_set_remaining, share_set_output, Bool.false_eq_true, ite_true, ite_false]

private theorem share_entry_length_runs (size : ℕ) (w h t k o : Word) (cache : Option Bool) :
    shareRun^[size + 1] (some (shareAt .readEntryLength cache (List.replicate size true ++ false :: w) h [] t [] k o)) =
      some (shareAt .writeSharedLength (some false) w h [] t []
        (List.replicate size true ++ k) (List.replicate size true ++ o)) := by
  induction size generalizing k o cache with
  | zero => exact share_entry_length_bit false w h t k o cache
  | succ n ih =>
    apply share_run_after (share_entry_length_bit true (List.replicate n true ++ false :: w) h t k o cache)
    simpa only [ite_true, List.replicate_succ', List.append_assoc, List.singleton_append]
      using ih (true :: k) (true :: o) (some true)

private theorem share_length_write_bit (w h t u k o : Word) (cache : Option Bool) :
    sharedBatchTM.step (shareAt .writeSharedLength cache w h [] (true :: t) u k o) =
      some (shareAt .writeSharedLength (some true) w h [] t (true :: u) k (true :: o)) := by
  change some (TM2.stepAux (sharedBatchProgram .writeSharedLength) _ _) = _
  simp only [sharedBatchProgram, sharePop, TM2.stepAux, shareRegisters, List.head?_cons, List.tail_cons,
    Option.isSome_some, Bool.cond_true, shareBit, Option.getD_some, shareGoto, share_set_shared_ticks,
    share_set_saved_ticks, share_set_output]

private theorem share_length_write_end (w h u k o : Word) (cache : Option Bool) :
    sharedBatchTM.step (shareAt .writeSharedLength cache w h [] [] u k o) =
      some (shareAt .restoreSharedLength none w h [] [] u k (false :: o)) := by
  change some (TM2.stepAux (sharedBatchProgram .writeSharedLength) _ _) = _
  simp only [sharedBatchProgram, sharePop, TM2.stepAux, shareRegisters, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false, shareGoto, share_set_shared_ticks, share_set_output]

private theorem share_length_write_runs (width : ℕ) (w h u k o : Word) (cache : Option Bool) :
    shareRun^[width + 1] (some (shareAt .writeSharedLength cache w h [] (List.replicate width true) u k o)) =
      some (shareAt .restoreSharedLength none w h [] [] (List.replicate width true ++ u) k
        (false :: (List.replicate width true ++ o))) := by
  induction width generalizing u o cache with
  | zero => exact share_length_write_end w h u k o cache
  | succ n ih =>
    apply share_run_after (share_length_write_bit w h (List.replicate n true) u k o cache)
    simpa only [List.replicate_succ', List.append_assoc, List.singleton_append] using
      ih (true :: u) (true :: o) (some true)

private theorem share_length_restore_bit (bit : Bool) (w h t u k o : Word) (cache : Option Bool) :
    sharedBatchTM.step (shareAt .restoreSharedLength cache w h [] t (bit :: u) k o) =
      some (shareAt .restoreSharedLength (some bit) w h [] (bit :: t) u k o) := by
  change some (TM2.stepAux (sharedBatchProgram .restoreSharedLength) _ _) = _
  simp only [sharedBatchProgram, shareTransfer, sharePop, TM2.stepAux, shareRegisters, List.head?_cons, List.tail_cons,
    Option.isSome_some, Bool.cond_true, shareBit, Option.getD_some, shareGoto,
    share_set_saved_ticks, share_set_shared_ticks]

private theorem share_length_restore_end (w h t k o : Word) (cache : Option Bool) :
    sharedBatchTM.step (shareAt .restoreSharedLength cache w h [] t [] k o) =
      some (shareAt .writeEntry none w h [] t [] k o) := by
  change some (TM2.stepAux (sharedBatchProgram .restoreSharedLength) _ _) = _
  simp only [sharedBatchProgram, shareTransfer, sharePop, TM2.stepAux, shareRegisters, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false, shareGoto, share_set_saved_ticks]

private theorem share_length_restore_runs (w h t u k o : Word) (cache : Option Bool) :
    shareRun^[u.length + 1] (some (shareAt .restoreSharedLength cache w h [] t u k o)) =
      some (shareAt .writeEntry none w h [] (u.reverse ++ t) [] k o) := by
  induction u generalizing t cache with
  | nil => exact share_length_restore_end w h t k o cache
  | cons bit u ih =>
    change shareRun^[u.length + 1 + 1] (some (shareAt .restoreSharedLength cache w h [] t (bit :: u) k o)) = _
    apply share_run_after (share_length_restore_bit bit w h t u k o cache)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (bit :: t) (some bit)

private theorem share_write_entry_bit (bit : Bool) (w h t k o : Word) (cache : Option Bool) :
    sharedBatchTM.step (shareAt .writeEntry cache (bit :: w) h [] t [] (true :: k) o) =
      some (shareAt .writeEntry (some bit) w h [] t [] k (bit :: o)) := by
  change some (TM2.stepAux (sharedBatchProgram .writeEntry) _ _) = _
  simp only [sharedBatchProgram, sharePop, TM2.stepAux, shareRegisters, List.head?_cons, List.tail_cons,
    Option.isSome_some, Bool.cond_true, shareBit, Option.getD_some, shareGoto,
    share_set_remaining, share_set_wire, share_set_output]

private theorem share_write_entry_end (w h t o : Word) (cache : Option Bool) :
    sharedBatchTM.step (shareAt .writeEntry cache w h [] t [] [] o) =
      some (shareAt .writeShared none w h [] t [] [] o) := by
  change some (TM2.stepAux (sharedBatchProgram .writeEntry) _ _) = _
  simp only [sharedBatchProgram, sharePop, TM2.stepAux, shareRegisters, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false, shareGoto, share_set_remaining]

private theorem share_write_entry_runs (entry w h t o : Word) (cache : Option Bool) :
    shareRun^[entry.length + 1] (some (shareAt .writeEntry cache (entry ++ w) h [] t []
      (List.replicate entry.length true) o)) =
      some (shareAt .writeShared none w h [] t [] [] (entry.reverse ++ o)) := by
  induction entry generalizing o cache with
  | nil => exact share_write_entry_end w h t o cache
  | cons bit entry ih =>
    apply share_run_after (share_write_entry_bit bit (entry ++ w) h t (List.replicate entry.length true) o cache)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (bit :: o) (some bit)

private theorem share_write_shared_bit (bit : Bool) (w h s t o : Word) (cache : Option Bool) :
    sharedBatchTM.step (shareAt .writeShared cache w (bit :: h) s t [] [] o) =
      some (shareAt .writeShared (some bit) w h (bit :: s) t [] [] (bit :: o)) := by
  change some (TM2.stepAux (sharedBatchProgram .writeShared) _ _) = _
  simp only [sharedBatchProgram, sharePop, TM2.stepAux, shareRegisters, List.head?_cons, List.tail_cons,
    Option.isSome_some, Bool.cond_true, shareBit, Option.getD_some, shareGoto,
    share_set_shared, share_set_saved_shared, share_set_output]

private theorem share_write_shared_end (w s t o : Word) (cache : Option Bool) :
    sharedBatchTM.step (shareAt .writeShared cache w [] s t [] [] o) =
      some (shareAt .restoreShared none w [] s t [] [] o) := by
  change some (TM2.stepAux (sharedBatchProgram .writeShared) _ _) = _
  simp only [sharedBatchProgram, sharePop, TM2.stepAux, shareRegisters, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false, shareGoto, share_set_shared]

private theorem share_write_shared_runs (w h s t o : Word) (cache : Option Bool) :
    shareRun^[h.length + 1] (some (shareAt .writeShared cache w h s t [] [] o)) =
      some (shareAt .restoreShared none w [] (h.reverse ++ s) t [] [] (h.reverse ++ o)) := by
  induction h generalizing s o cache with
  | nil => exact share_write_shared_end w s t o cache
  | cons bit h ih =>
    change shareRun^[h.length + 1 + 1] (some (shareAt .writeShared cache w (bit :: h) s t [] [] o)) = _
    apply share_run_after (share_write_shared_bit bit w h s t o cache)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.append_assoc, List.singleton_append]
    exact ih (bit :: s) (bit :: o) (some bit)

private def shareEntryCost (shared entry : Word) : ℕ :=
  2 * entry.length + 4 * shared.length + 6

private theorem share_entry_runs (shared entry tail o : Word) :
    shareRun^[shareEntryCost shared entry] (some (shareAt .readEntryLength none (batchEntryWord entry ++ tail)
      shared [] (List.replicate shared.length true) [] [] o)) =
      some (shareAt .readEntryLength none tail shared [] (List.replicate shared.length true)
        [] [] ((batchEntryWord (entry ++ shared)).reverse ++ o)) := by
  let t := List.replicate shared.length true
  let k := List.replicate entry.length true
  let header := false :: (t ++ (k ++ o))
  have h₁ := share_entry_length_runs entry.length (entry ++ tail) shared t [] o none
  have h₂ := share_length_write_runs shared.length (entry ++ tail) shared [] k (k ++ o) (some false)
  have h₃ := share_length_restore_runs (entry ++ tail) shared [] t k header none
  have h₄ := share_write_entry_runs entry tail shared t header none
  have h₅ := share_write_shared_runs tail shared [] t (entry.reverse ++ header) none
  have h₆ := share_restore_shared_runs tail [] shared.reverse t (shared.reverse ++ (entry.reverse ++ header)) none
  simp only [List.append_nil] at h₁ h₂ h₅ h₆
  simp only [t, List.length_replicate, List.reverse_replicate, List.append_nil] at h₃
  simp only [List.length_reverse, List.reverse_reverse] at h₆
  have hout : (batchEntryWord (entry ++ shared)).reverse ++ o =
      shared.reverse ++ (entry.reverse ++ header) := by
    simp only [batchEntryWord, List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.length_append, List.append_assoc, List.cons_append, List.nil_append, header, t, k]
    rw [Nat.add_comm entry.length shared.length, List.replicate_add, List.append_assoc]
  have htime : shareEntryCost shared entry =
      shared.length + 1 + (shared.length + 1) + (entry.length + 1) + (shared.length + 1) +
      (shared.length + 1) + (entry.length + 1) := by unfold shareEntryCost; omega
  rw [htime]
  simp only [batchEntryWord, List.append_assoc, List.cons_append]
  rw [Function.iterate_add_apply, h₁, Function.iterate_add_apply, h₂, Function.iterate_add_apply,
    h₃, Function.iterate_add_apply, h₄, Function.iterate_add_apply, h₅]
  change _ = some (shareAt .readEntryLength none tail shared [] t [] []
    ((batchEntryWord (entry ++ shared)).reverse ++ o))
  rw [hout]
  exact h₆

private def shareEntriesCost (shared : Word) (entries : List Word) : ℕ :=
  (entries.map (shareEntryCost shared)).sum

private theorem share_entries_runs (shared : Word) (entries : List Word) (o : Word) :
    shareRun^[shareEntriesCost shared entries + 1]
      (some (shareAt .readEntryLength none (wordBatch entries) shared [] (List.replicate shared.length true) [] [] o)) =
      some (shareAt .clearSharedLength none [] shared [] (List.replicate shared.length true) [] []
        ((sharedBatchWord shared entries).reverse ++ o)) := by
  induction entries generalizing o with
  | nil =>
    change some (TM2.stepAux (sharedBatchProgram .readEntryLength) _ _) = _
    simp only [sharedBatchProgram, sharePop, TM2.stepAux, shareRegisters, List.head?_nil, List.tail_nil,
      Option.isSome_none, Bool.cond_false, shareGoto, share_set_wire, sharedBatchWord, List.map_nil, wordBatch,
      List.flatMap_nil, List.reverse_nil, List.nil_append]
  | cons entry entries ih =>
    have ht : shareEntriesCost shared (entry :: entries) + 1 =
        shareEntriesCost shared entries + 1 + shareEntryCost shared entry := by
      simp only [shareEntriesCost, List.map_cons, List.sum_cons]
      omega
    change shareRun^[shareEntriesCost shared (entry :: entries) + 1]
      (some (shareAt .readEntryLength none (batchEntryWord entry ++ wordBatch entries) shared []
        (List.replicate shared.length true) [] [] o)) = _
    rw [ht, Function.iterate_add_apply, share_entry_runs]
    change _ = some (shareAt .clearSharedLength none [] shared [] (List.replicate shared.length true) [] []
      ((batchEntryWord (entry ++ shared) ++ sharedBatchWord shared entries).reverse ++ o))
    rw [List.reverse_append, List.append_assoc]
    exact ih _

private theorem share_clear_length_runs (w h t o : Word) (cache : Option Bool) :
    shareRun^[t.length + 1] (some (shareAt .clearSharedLength cache w h [] t [] [] o)) =
      some (shareAt .clearShared none w h [] [] [] [] o) := by
  induction t generalizing cache with
  | nil =>
    change some (TM2.stepAux (sharedBatchProgram .clearSharedLength) _ _) = _
    simp only [sharedBatchProgram, shareClear, sharePop, TM2.stepAux, shareRegisters, List.head?_nil,
      List.tail_nil, Option.isSome_none, Bool.cond_false, shareGoto, share_set_shared_ticks]
  | cons bit t ih =>
    have hStep : sharedBatchTM.step (shareAt .clearSharedLength cache w h [] (bit :: t) [] [] o) =
        some (shareAt .clearSharedLength (some bit) w h [] t [] [] o) := by
      change some (TM2.stepAux (sharedBatchProgram .clearSharedLength) _ _) = _
      simp only [sharedBatchProgram, shareClear, sharePop, TM2.stepAux, shareRegisters, List.head?_cons,
        List.tail_cons, Option.isSome_some, Bool.cond_true, shareGoto, share_set_shared_ticks]
    exact share_run_after hStep (ih (some bit))

private theorem share_clear_shared_runs (w h o : Word) (cache : Option Bool) :
    shareRun^[h.length + 1] (some (shareAt .clearShared cache w h [] [] [] [] o)) =
      some (shareAt .print none w [] [] [] [] [] o) := by
  induction h generalizing cache with
  | nil =>
    change some (TM2.stepAux (sharedBatchProgram .clearShared) _ _) = _
    simp only [sharedBatchProgram, shareClear, sharePop, TM2.stepAux, shareRegisters, List.head?_nil,
      List.tail_nil, Option.isSome_none, Bool.cond_false, shareGoto, share_set_shared]
  | cons bit h ih =>
    have hStep : sharedBatchTM.step (shareAt .clearShared cache w (bit :: h) [] [] [] [] o) =
        some (shareAt .clearShared (some bit) w h [] [] [] [] o) := by
      change some (TM2.stepAux (sharedBatchProgram .clearShared) _ _) = _
      simp only [sharedBatchProgram, shareClear, sharePop, TM2.stepAux, shareRegisters, List.head?_cons,
        List.tail_cons, Option.isSome_some, Bool.cond_true, shareGoto, share_set_shared]
    exact share_run_after hStep (ih (some bit))

private theorem share_print_runs (w o : Word) (cache : Option Bool) :
    shareRun^[o.length + 1] (some (shareAt .print cache w [] [] [] [] [] o)) =
      some (haltList sharedBatchTM (o.reverse ++ w)) := by
  induction o generalizing w cache with
  | nil =>
    change some (TM2.stepAux (sharedBatchProgram .print) _ _) = _
    simp only [sharedBatchProgram, shareTransfer, sharePop, TM2.stepAux, shareRegisters, List.head?_nil,
      List.tail_nil, Option.isSome_none, Bool.cond_false, share_set_output, List.reverse_nil, List.nil_append]
    have hs : (haltList sharedBatchTM w).stk = shareRegisters w [] [] [] [] [] [] := by
      funext k
      cases k <;> rfl
    exact congrArg (fun S => some (⟨none, none, S⟩ : SharedBatchCfg)) hs.symm
  | cons bit o ih =>
    have hStep : sharedBatchTM.step (shareAt .print cache w [] [] [] [] [] (bit :: o)) =
        some (shareAt .print (some bit) (bit :: w) [] [] [] [] [] o) := by
      change some (TM2.stepAux (sharedBatchProgram .print) _ _) = _
      simp only [sharedBatchProgram, shareTransfer, sharePop, TM2.stepAux, shareRegisters, List.head?_cons,
        List.tail_cons, Option.isSome_some, Bool.cond_true, shareBit, Option.getD_some,
        shareGoto, share_set_wire, share_set_output]
    apply share_run_after hStep
    exact (ih (bit :: w) (some bit)).trans (by rw [List.reverse_cons, List.append_assoc, List.singleton_append]; rfl)

private theorem share_entries_cost_le (shared : Word) (entries : List Word) :
    shareEntriesCost shared entries ≤ 6 * (wordBatch entries).length + 4 * (shared.length * entries.length) := by
  induction entries with
  | nil => exact Nat.zero_le _
  | cons entry entries ih =>
    change shareEntryCost shared entry + shareEntriesCost shared entries ≤
      6 * (batchEntryWord entry ++ wordBatch entries).length + 4 * (shared.length * (entry :: entries).length)
    simp only [shareEntryCost, List.length_append, batch_entry_word_length, List.length_cons, Nat.mul_succ]
    omega

private noncomputable def sharedBatchMachine : PolyMachine where
  tm := sharedBatchTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  timeBound := Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 12 * Polynomial.X + Polynomial.C 7

/-- Append the shared word to each entry, updating each unary length
prefix. The machine restores the shared word and its length after each entry. -/
private theorem shared_batch_machine_computes (shared : Word) (entries : List Word) :
    sharedBatchMachine.computes (slackContextWord shared (wordBatch entries)) (sharedBatchWord shared entries) := by
  let w := slackContextWord shared (wordBatch entries)
  let out := sharedBatchWord shared entries
  let width := shared.length
  let prep := width + 1 + (width + 1) + (width + 1)
  let steps := out.length + 1 + (width + 1) + (width + 1) + (shareEntriesCost shared entries + 1) + prep
  refine ⟨⟨⟨steps, ?_⟩, ?_⟩⟩
  · have h₁ := share_prepare shared (wordBatch entries)
    have h₂ := share_entries_runs shared entries []
    have h₃ := share_clear_length_runs [] shared (List.replicate width true) out.reverse none
    have h₄ := share_clear_shared_runs [] shared out.reverse none
    have h₅ := share_print_runs [] out.reverse none
    rw [List.append_nil] at h₂
    rw [List.length_replicate] at h₃
    rw [List.length_reverse, List.reverse_reverse, List.append_nil] at h₅
    change shareRun^[steps] (some (initList sharedBatchTM (w.map (Equiv.refl Bool).symm))) =
      some (haltList sharedBatchTM (out.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, steps]
    rw [Function.iterate_add_apply, h₁, Function.iterate_add_apply, h₂, Function.iterate_add_apply,
      h₃, Function.iterate_add_apply, h₄]
    exact h₅
  · have hIn : w.length = 2 * width + 1 + (wordBatch entries).length := slack_context_word_length _ _
    have hOut : out.length = (wordBatch entries).length + 2 * (width * entries.length) := by
      change (sharedBatchWord shared entries).length = _
      rw [shared_batch_word_length, Nat.mul_assoc]
    have hBound : shareEntriesCost shared entries ≤ 6 * (wordBatch entries).length + 4 * (width * entries.length) :=
      share_entries_cost_le shared entries
    have hCount := word_batch_nonshort entries
    have hProduct : width * entries.length ≤ w.length ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    simp only [sharedBatchMachine, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    change steps ≤ 6 * w.length ^ 2 + 12 * w.length + 7
    dsimp only [steps, prep]
    omega

private theorem batch_machine_on_entries {α : Type*} (m : PolyMachine) (entries : List α)
    (encode decode : α → Word) (h : ∀ x ∈ entries, m.computes (encode x) (decode x)) :
    (batchMachine m).computes (wordBatch (entries.map encode)) (entries.flatMap decode) := by
  have hEntries : List.Forall₂ m.computes (entries.map encode) (entries.map decode) := by
    induction entries with
    | nil => exact .nil
    | cons a entries ih =>
      exact .cons (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))
  simpa only [List.flatten_eq_flatMap, List.flatMap_map, id_eq, Function.comp_def] using
    batch_machine_computes m _ _ hEntries

private noncomputable def framedBatchEntryMachine : PolyMachine :=
  composePolyMachines batchEntryMachine batchEntryMachine

private noncomputable def joinReversedFrameEntryMachine : PolyMachine :=
  composePolyMachines (composePolyMachines swapFrameMachine stripPrefixMachine) batchEntryMachine

private noncomputable def prefixBatchMachine : PolyMachine :=
  composePolyMachines
    (composePolyMachines (framePolyMachine (batchMachine framedBatchEntryMachine) true) sharedBatchMachine)
    (batchMachine joinReversedFrameEntryMachine)

/-- Prepend a shared word to every batch entry. Frame each body before
broadcasting the shared word so the joins can put it first. -/
private theorem prefix_batch_machine_computes (leading : Word) (entries : List Word) :
    prefixBatchMachine.computes (slackContextWord leading (wordBatch entries))
      (wordBatch (entries.map (leading ++ ·))) := by
  have hFrame := batch_machine_on_entries framedBatchEntryMachine entries id
    (fun w => batchEntryWord (batchEntryWord w)) (fun w _ =>
      compose_poly_machines_computes _ _ _ _ _ (batch_entry_machine_computes w)
        (batch_entry_machine_computes (batchEntryWord w)))
  have hFrame' : (batchMachine framedBatchEntryMachine).computes (wordBatch entries)
      (wordBatch (entries.map batchEntryWord)) := by
    simpa only [List.map_id, wordBatch, List.flatMap_map, Function.comp_def] using hFrame
  have hShare := shared_batch_machine_computes leading (entries.map batchEntryWord)
  have hSharedWord : sharedBatchWord leading (entries.map batchEntryWord) =
      wordBatch (entries.map fun w => slackContextWord w leading) := by
    simp only [sharedBatchWord, List.map_map, Function.comp_def, batchEntryWord, slackContextWord,
      List.append_assoc, List.cons_append]
  rw [hSharedWord] at hShare
  have hJoin := batch_machine_on_entries joinReversedFrameEntryMachine entries
    (fun w => slackContextWord w leading) (fun w => batchEntryWord (leading ++ w)) (fun w _ =>
      compose_poly_machines_computes _ _ _ _ _
        (compose_poly_machines_computes _ _ _ _ _ (swap_frame_machine_computes w leading)
          (strip_prefix_machine_computes leading w)) (batch_entry_machine_computes (leading ++ w)))
  have hJoin' : (batchMachine joinReversedFrameEntryMachine).computes
      (wordBatch (entries.map fun w => slackContextWord w leading))
      (wordBatch (entries.map (leading ++ ·))) := by
    simpa only [wordBatch, List.flatMap_map, Function.comp_def] using hJoin
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _
      (frame_machine_maps_payload _ leading _ _ hFrame') hShare) hJoin'

end BoundedWeights.ExactLP
