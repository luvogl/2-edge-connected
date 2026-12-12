module

public import Model
import all Solution.Machines.Composition
import all Solution.Machines.Framing

/-! Apply a machine to each entry in a length-prefixed word list.

Adapted from forest-augmentation, revision ff10561.
-/

public section
set_option autoImplicit false

namespace BoundedWeights

open Finset Function Turing

@[expose] def batchEntryWord (w : Word) : Word :=
  List.replicate w.length true ++ false :: w

@[expose] def wordBatch (ws : List Word) : Word := ws.flatMap batchEntryWord

lemma batch_entry_word_length (w : Word) : (batchEntryWord w).length = 2*w.length+1 := by
  simp only [batchEntryWord,List.length_append,List.length_replicate,List.length_cons]
  omega

lemma word_batch_nonshort (ws : List Word) : ws.length ≤ (wordBatch ws).length := by
  induction ws with
  | nil => simp [wordBatch]
  | cons w ws ih =>
    simp only [wordBatch,List.flatMap_cons,List.length_append,List.length_cons,batch_entry_word_length] at *
    omega

/-- Run the same machine on every length-prefixed word. The outer stacks
retain the unread input and the reverse of the concatenated outputs. -/
private def batchProgram (m : Machine) : FrameLabel m → FrameStmt m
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

private abbrev batchTM (m : Machine) : FinTM2 :=
  { frameTM m true with m := batchProgram m }

private abbrev batchRun (m : Machine) : Option (FrameCfg m) → Option (FrameCfg m) :=
  fun s => s.bind (batchTM m).step

private theorem batch_run_after {m : Machine} {a b c : FrameCfg m} {n : ℕ}
    (hab : (batchTM m).step a = some b) (hbc : (batchRun m)^[n] (some b) = some c) :
    (batchRun m)^[n + 1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change (batchRun m)^[n] ((batchTM m).step a) = some c
  rwa [hab]

private theorem batch_inner_step (m : Machine) (outer : FrameRegister → Word)
    (c c' : m.tm.Cfg) (h : m.tm.step c = some c') :
    (batchTM m).step (frameInnerCfg m outer c) = some (frameInnerCfg m outer c') := by
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => simp [FinTM2.step] at h
  | some l =>
    have he : TM2.stepAux (m.tm.m l) v S = c' := Option.some.inj h
    subst c'
    exact congrArg some (frame_inner_stmt_runs m outer _ _ _)

private theorem batch_length_more (m : Machine) (w c n : Word) (cache : Option Bool) :
    (batchTM m).step (frameAt m .readLength cache (true :: w) c n []) =
      some (frameAt m .readLength (some true) w c (true :: n) []) := by
  change some (TM2.stepAux (batchProgram m (.inr .readLength)) _ _) = _
  simp only [batchProgram, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto,
    frame_stacks_update_outer, frame_registers_write_wire, frame_registers_write_counter]

private theorem batch_length_delimiter (m : Machine) (w c n : Word) (cache : Option Bool) :
    (batchTM m).step (frameAt m .readLength cache (false :: w) c n []) =
      some (frameAt m .readContext (some false) w c n []) := by
  change some (TM2.stepAux (batchProgram m (.inr .readLength)) _ _) = _
  simp only [batchProgram, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, Bool.cond_false, frameCache, Option.getD_some,
    frameGoto, frame_stacks_update_outer, frame_registers_write_wire]

private theorem batch_length_runs (m : Machine) (k : ℕ) (w c n : Word) (cache : Option Bool) :
    (batchRun m)^[k + 1]
      (some (frameAt m .readLength cache (List.replicate k true ++ false :: w) c n [])) =
      some (frameAt m .readContext (some false) w c (List.replicate k true ++ n) []) := by
  induction k generalizing n cache with
  | zero => exact batch_length_delimiter m w c n cache
  | succ k ih =>
    apply batch_run_after (batch_length_more m _ c n cache)
    simpa only [List.replicate_succ', List.append_eq_has_append, List.append_assoc, List.singleton_append] using
      ih (true :: n) (some true)

private theorem batch_take_bit (m : Machine) (b : Bool) (w c n s : Word) (cache : Option Bool) :
    (batchTM m).step (frameAt m .readContext cache (b :: w) c (true :: n) s) =
      some (frameAt m .readContext (some b) w c n (b :: s)) := by
  change some (TM2.stepAux (batchProgram m (.inr .readContext)) _ _) = _
  simp only [batchProgram, frameMove, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto,
    frame_stacks_update_outer, frame_registers_write_counter, frame_registers_write_wire,
    frame_registers_write_scratch]

private theorem batch_take_done (m : Machine) (w c s : Word) (cache : Option Bool) :
    (batchTM m).step (frameAt m .readContext cache w c [] s) =
      some (frameAt m .feed none w c [] s) := by
  change some (TM2.stepAux (batchProgram m (.inr .readContext)) _ _) = _
  simp only [batchProgram, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, frameGoto, frame_stacks_update_outer,
    frame_registers_write_counter]

private theorem batch_take_runs (m : Machine) (body w c s : Word) (cache : Option Bool) :
    (batchRun m)^[body.length + 1]
      (some (frameAt m .readContext cache (body ++ w) c (List.replicate body.length true) s)) =
      some (frameAt m .feed none w c [] (body.reverse ++ s)) := by
  induction body generalizing s cache with
  | nil => exact batch_take_done m w c s cache
  | cons b body ih =>
    apply batch_run_after (batch_take_bit m b _ c _ s cache)
    simpa only [List.reverse_cons, List.length_cons, List.append_eq_has_append, List.append_assoc,
      List.singleton_append] using ih (b :: s) (some b)

private theorem batch_feed_bit (m : Machine) (b : Bool) (w c s : Word)
    (a : List (m.tm.Γ m.tm.k₀)) (cache : Option Bool) :
    (batchTM m).step (frameAt m .feed cache w c [] (b :: s) (serialOneStack m.tm m.tm.k₀ a)) =
      some (frameAt m .feed (some b) w c [] s
        (serialOneStack m.tm m.tm.k₀ (m.inputAlphabet.symm b :: a))) := by
  change some (TM2.stepAux (frameOuterStmt m .feed) _ _) = _
  simp only [frameOuterStmt, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto,
    frame_stacks_update_outer, frame_registers_write_scratch, frame_stacks_update_inner,
    serial_one_stack_at, frame_one_stack_update]

private theorem batch_feed_done (m : Machine) (w c : Word) (a : List (m.tm.Γ m.tm.k₀))
    (cache : Option Bool) :
    (batchTM m).step (frameAt m .feed cache w c [] [] (serialOneStack m.tm m.tm.k₀ a)) =
      some (frameInnerCfg m (frameRegisters w c [] []) (initList m.tm a)) := by
  change some (TM2.stepAux (frameOuterStmt m .feed) _ _) = _
  simp only [frameOuterStmt, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, frame_stacks_update_outer, frame_registers_write_scratch]
  unfold frameInnerCfg
  rw [serial_init_stack]
  rfl

private theorem batch_feed_runs (m : Machine) (w c s : Word) (a : List (m.tm.Γ m.tm.k₀))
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

private theorem batch_prepare_entry (m : Machine) (body tail out : Word) :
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

private theorem batch_unload_bit (m : Machine) (b : Bool) (w out body : Word) (cache : Option Bool) :
    (batchTM m).step (frameAt m .unload cache w out [] []
      (serialOneStack m.tm m.tm.k₁ ((b :: body).map m.outputAlphabet.symm))) =
      some (frameAt m .unload (some b) w (b :: out) [] []
        (serialOneStack m.tm m.tm.k₁ (body.map m.outputAlphabet.symm))) := by
  change some (TM2.stepAux (batchProgram m (.inr .unload)) _ _) = _
  simp only [batchProgram, TM2.stepAux, frameStacks, List.map_cons, serial_one_stack_at, List.head?_cons,
    Option.map_some, Equiv.apply_symm_apply, List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache,
    Option.getD_some, frameGoto, frame_stacks_update_inner, frame_one_stack_update,
    frame_stacks_update_outer, frameRegisters, frame_registers_write_context]

private theorem batch_unload_done (m : Machine) (w out : Word) (cache : Option Bool) :
    (batchTM m).step (frameAt m .unload cache w out [] [] (serialOneStack m.tm m.tm.k₁ [])) =
      some (frameAt m .readLength none w out [] []) := by
  change some (TM2.stepAux (batchProgram m (.inr .unload)) _ _) = _
  simp only [batchProgram, TM2.stepAux, frameStacks, List.head?_nil, Option.map_none, List.tail_nil,
    Option.isSome_none, Bool.cond_false, frameGoto, frame_stacks_update_inner, serial_one_stack_empty]
  have h := serial_one_stack_empty m.tm m.tm.k₁
  change update (fun _ => []) m.tm.k₁ [] = (fun _ => []) at h
  rw [h]

private theorem batch_unload_runs (m : Machine) (w out body : Word) (cache : Option Bool) :
    (batchRun m)^[body.length + 1]
      (some (frameAt m .unload cache w out [] [] (serialOneStack m.tm m.tm.k₁ (body.map m.outputAlphabet.symm)))) =
      some (frameAt m .readLength none w (body.reverse ++ out) [] []) := by
  induction body generalizing out cache with
  | nil => exact batch_unload_done m w out cache
  | cons b body ih =>
    apply batch_run_after (batch_unload_bit m b w out body cache)
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append] using
      ih (b :: out) (some b)

private theorem batch_halt_entry (m : Machine) (w out body : Word) :
    frameInnerCfg m (frameRegisters w out [] []) (haltList m.tm (body.map m.outputAlphabet.symm)) =
      frameAt m .unload none w out [] [] (serialOneStack m.tm m.tm.k₁ (body.map m.outputAlphabet.symm)) := by
  unfold frameInnerCfg
  rw [serial_halt_stack]
  rfl

private theorem batch_entry_runs (m : Machine) (body output tail acc : Word)
    (hm : m.runs body output) :
    ∃ n, n ≤ 3 * body.length + m.bound.eval body.length + output.length + 4 ∧
      (batchRun m)^[n] (some (frameAt m .readLength none (batchEntryWord body ++ tail) acc [] [])) =
        some (frameAt m .readLength none tail (output.reverse ++ acc) [] []) := by
  obtain ⟨h⟩ := hm
  change StateTransition.EvalsToInTime m.tm.step (initList m.tm (body.map m.inputAlphabet.symm))
    (some (haltList m.tm (output.map m.outputAlphabet.symm))) (m.bound.eval body.length) at h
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

private theorem batch_evaluate (m : Machine) (L : ℕ) (inputs outputs : List Word)
    (h : List.Forall₂ m.runs inputs outputs) (hLength : (wordBatch inputs).length ≤ L) (acc : Word) :
    let push := (Machine.outputLengthBound m).eval L
    let time := m.bound.eval L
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
      (Machine.output_length_le m body output hEntry).trans
        (serial_polynomial_mono (Machine.outputLengthBound m) hBody)
    have hTime : m.bound.eval body.length ≤ time := serial_polynomial_mono m.bound hBody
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

private theorem batch_begin_output (m : Machine) (acc : Word) :
    (batchTM m).step (frameAt m .readLength none [] acc [] []) =
      some (frameAt m .writeContext none [] acc [] []) := by
  change some (TM2.stepAux (batchProgram m (.inr .readLength)) _ _) = _
  simp only [batchProgram, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, frameGoto, frame_stacks_update_outer,
    frame_registers_write_wire]

private theorem batch_output_bit (m : Machine) (b : Bool) (w acc : Word) (cache : Option Bool) :
    (batchTM m).step (frameAt m .writeContext cache w (b :: acc) [] []) =
      some (frameAt m .writeContext (some b) (b :: w) acc [] []) := by
  change some (TM2.stepAux (batchProgram m (.inr .writeContext)) _ _) = _
  simp only [batchProgram, frameMove, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto,
    frame_stacks_update_outer, frame_registers_write_wire, frame_registers_write_context]

private theorem batch_output_done (m : Machine) (w : Word) (cache : Option Bool) :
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

private theorem batch_output_runs (m : Machine) (w acc : Word) (cache : Option Bool) :
    (batchRun m)^[acc.length + 1] (some (frameAt m .writeContext cache w acc [] [])) =
      some (haltList (batchTM m) (acc.reverse ++ w)) := by
  induction acc generalizing w cache with
  | nil => exact batch_output_done m w cache
  | cons b acc ih =>
    apply batch_run_after (batch_output_bit m b w acc cache)
    exact (ih (b :: w) (some b)).trans (by
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      rfl)

private theorem batch_finish (m : Machine) (w : Word) :
    (batchRun m)^[w.length + 1 + 1] (some (frameAt m .readLength none [] w.reverse [] [])) =
      some (haltList (batchTM m) w) := by
  apply batch_run_after (batch_begin_output m w.reverse)
  have h := batch_output_runs m [] w.reverse none
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at h
  exact h

noncomputable def Machine.batch (m : Machine) : Machine where
  tm := batchTM m
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun k => (frameMachine m true).finiteAlphabet k
  bound := Polynomial.X * (m.bound + Polynomial.C 2 * Machine.outputLengthBound m + Polynomial.C 4) +
    Polynomial.C 2

/-- Execute the same clocked machine on every word in a length-prefixed list.
Its output is the concatenation of the outputs in input order. -/
theorem Machine.runs_batch (m : Machine) (inputs outputs : List Word)
    (h : List.Forall₂ m.runs inputs outputs) :
    (Machine.batch m).runs (wordBatch inputs) outputs.flatten := by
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
  · let p := m.bound.eval L
    let q := (Machine.outputLengthBound m).eval L
    have hcount : inputs.length ≤ L := word_batch_nonshort inputs
    have ht' : steps ≤ 2 * L + L * (p + q + 2) :=
      ht.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcount) _)
    have hlen' : out.length ≤ L * q := hlen.trans (Nat.mul_le_mul_right _ hcount)
    simp only [Machine.batch, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    change out.length + 1 + 1 + steps ≤ L * (p + 2 * q + 4) + 2
    calc
      _ ≤ L * q + 2 + (2 * L + L * (p + q + 2)) := by omega
      _ = _ := by ring

end BoundedWeights
