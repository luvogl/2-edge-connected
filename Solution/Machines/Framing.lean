module

public import Model
import all Solution.Machines.Composition

/-! Prefix a payload with a length-delimited context and run machines on that payload.

The stack transfer and time analysis are adapted from
`forest-augmentation/Solution/Machines/Composition.lean` at revision `ff10561`.
-/

public section
set_option autoImplicit false

namespace BoundedWeights

open Finset Function Turing

/-- The length header distinguishes the preserved context from the remaining payload. -/
@[expose] def frameWord (context payload : Word) : Word :=
  List.replicate context.length true ++ false :: (context ++ payload)

lemma frameWord_length (context payload : Word) :
    (frameWord context payload).length = 2 * context.length + 1 + payload.length := by
  simp only [frameWord, List.length_append, List.length_replicate, List.length_cons]
  omega

private inductive FrameRegister
  | wire | context | counter | scratch
  deriving DecidableEq

private instance : Fintype FrameRegister where
  elems := {.wire, .context, .counter, .scratch}
  complete k := by cases k <;> simp

private inductive FramePhase
  | duplicate | readLength | readContext | readPayload | feed | unload
  | writePayload | writeContext | writeLength
  deriving DecidableEq

private instance : Fintype FramePhase where
  elems := {.duplicate, .readLength, .readContext, .readPayload, .feed, .unload,
    .writePayload, .writeContext, .writeLength}
  complete k := by cases k <;> simp

private abbrev FrameStack (m : Machine) := m.tm.K ⊕ FrameRegister
private abbrev FrameLabel (m : Machine) := m.tm.Λ ⊕ FramePhase
private abbrev FrameState (m : Machine) := m.tm.σ × Option Bool

private abbrev frameAlphabet (m : Machine) : FrameStack m → Type
  | .inl k => m.tm.Γ k
  | .inr _ => Bool

private abbrev FrameStmt (m : Machine) :=
  TM2.Stmt (frameAlphabet m) (FrameLabel m) (FrameState m)

private abbrev FrameCfg (m : Machine) :=
  TM2.Cfg (frameAlphabet m) (FrameLabel m) (FrameState m)

private def frameInnerStmt (m : Machine) : m.tm.Stmt → FrameStmt m
  | .push k f q => .push (.inl k) (fun v => f v.1) (frameInnerStmt m q)
  | .peek k f q => .peek (.inl k) (fun v a => (f v.1 a, v.2)) (frameInnerStmt m q)
  | .pop k f q => .pop (.inl k) (fun v a => (f v.1 a, v.2)) (frameInnerStmt m q)
  | .load f q => .load (fun v => (f v.1, v.2)) (frameInnerStmt m q)
  | .branch f q r => .branch (fun v => f v.1) (frameInnerStmt m q) (frameInnerStmt m r)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto (fun _ => .inr .unload)

private def frameCache {m : Machine} (v : FrameState m) : Bool := v.2.getD false

private def frameGoto {m : Machine} (p : FramePhase) : FrameStmt m := .goto fun _ => .inr p

private def framePop {m : Machine} (k : FrameRegister) (q : FrameStmt m) : FrameStmt m :=
  .pop (.inr k) (fun v a => (v.1, a)) q

private def frameMove {m : Machine} (src dst : FrameRegister) (again : FramePhase)
    (finished : FrameStmt m) : FrameStmt m :=
  framePop src (.branch (fun v => v.2.isSome)
    (.push (.inr dst) frameCache (frameGoto again)) finished)

/-- The external registers hold the raw word, the retained context, a unary
counter, and a stack for reversing the payload in and out of the inner machine. -/
private def frameOuterStmt (m : Machine) : FramePhase → FrameStmt m
  | .duplicate =>
    framePop .wire (.branch (fun v => v.2.isSome)
      (.push (.inr .context) frameCache (.push (.inr .scratch) frameCache (frameGoto .duplicate)))
      (frameGoto .feed))
  | .readLength =>
    framePop .wire (.branch (fun v => v.2.isSome)
      (.branch frameCache (.push (.inr .counter) (fun _ => true) (frameGoto .readLength))
        (frameGoto .readContext)) .halt)
  | .readContext =>
    framePop .counter (.branch (fun v => v.2.isSome)
      (frameMove .wire .context .readContext .halt)
      (frameGoto .readPayload))
  | .readPayload => frameMove .wire .scratch .readPayload (frameGoto .feed)
  | .feed =>
    framePop .scratch (.branch (fun v => v.2.isSome)
      (.push (.inl m.tm.k₀) (fun v => m.inputAlphabet.symm (frameCache v)) (frameGoto .feed))
      (.goto fun _ => .inl m.tm.main))
  | .unload =>
    .pop (.inl m.tm.k₁) (fun v a => (v.1, a.map m.outputAlphabet))
      (.branch (fun v => v.2.isSome)
        (.push (.inr .scratch) frameCache (frameGoto .unload))
        (frameGoto .writePayload))
  | .writePayload => frameMove .scratch .wire .writePayload (frameGoto .writeContext)
  | .writeContext =>
    framePop .context (.branch (fun v => v.2.isSome)
      (.push (.inr .wire) frameCache (.push (.inr .counter) (fun _ => true) (frameGoto .writeContext)))
      (.push (.inr .wire) (fun _ => false) (frameGoto .writeLength)))
  | .writeLength => frameMove .counter .wire .writeLength .halt

private def frameProgram (m : Machine) : FrameLabel m → FrameStmt m
  | .inl l => frameInnerStmt m (m.tm.m l)
  | .inr p => frameOuterStmt m p

private def frameEntry (framed : Bool) : FramePhase := if framed then .readLength else .duplicate

private abbrev frameTM (m : Machine) (framed : Bool) : FinTM2 := by
  letI : Fintype m.tm.K := m.tm.kFin
  letI : Fintype m.tm.Λ := m.tm.ΛFin
  letI : Fintype m.tm.σ := m.tm.σFin
  exact
    { K := FrameStack m
      k₀ := .inr .wire
      k₁ := .inr .wire
      Γ := frameAlphabet m
      Λ := FrameLabel m
      main := .inr (frameEntry framed)
      σ := FrameState m
      initialState := (m.tm.initialState, none)
      m := frameProgram m }

private def frameRegisters (wire context counter scratch : Word) : FrameRegister → Word
  | .wire => wire
  | .context => context
  | .counter => counter
  | .scratch => scratch

private def frameStacks (m : Machine) (inner : ∀ k, List (m.tm.Γ k))
    (outer : FrameRegister → Word) : ∀ k, List (frameAlphabet m k)
  | .inl k => inner k
  | .inr k => outer k

private theorem frame_stacks_update_inner (m : Machine) (inner : ∀ k, List (m.tm.Γ k))
    (outer : FrameRegister → Word) (k : m.tm.K) (xs : List (m.tm.Γ k)) :
    update (frameStacks m inner outer) (.inl k) xs = frameStacks m (update inner k xs) outer := by
  funext i
  rcases i with i | i
  · by_cases h : i = k
    · subst i
      simp [frameStacks]
    · rw [update_of_ne (fun he => h (Sum.inl.inj he)), frameStacks, frameStacks, update_of_ne h]
  · rw [update_of_ne (by simp)]
    rfl

private theorem frame_stacks_update_outer (m : Machine) (inner : ∀ k, List (m.tm.Γ k))
    (outer : FrameRegister → Word) (k : FrameRegister) (xs : Word) :
    update (frameStacks m inner outer) (.inr k) xs = frameStacks m inner (Function.update outer k xs) := by
  funext i
  rcases i with i | i
  · rw [update_of_ne (by simp)]
    rfl
  · by_cases h : i = k
    · subst i
      simp [frameStacks]
    · rw [update_of_ne (fun he => h (Sum.inr.inj he)), frameStacks, frameStacks, Function.update_of_ne h]

private theorem frame_registers_write_wire (w c n s v : Word) :
    Function.update (frameRegisters w c n s) .wire v = frameRegisters v c n s := by
  funext k
  cases k <;> rfl

private theorem frame_registers_write_context (w c n s v : Word) :
    Function.update (frameRegisters w c n s) .context v = frameRegisters w v n s := by
  funext k
  cases k <;> rfl

private theorem frame_registers_write_counter (w c n s v : Word) :
    Function.update (frameRegisters w c n s) .counter v = frameRegisters w c v s := by
  funext k
  cases k <;> rfl

private theorem frame_registers_write_scratch (w c n s v : Word) :
    Function.update (frameRegisters w c n s) .scratch v = frameRegisters w c n v := by
  funext k
  cases k <;> rfl

private abbrev frameAt (m : Machine) (p : FramePhase) (cache : Option Bool) (w c n s : Word)
    (inner : ∀ k, List (m.tm.Γ k) := fun _ => []) : FrameCfg m :=
  ⟨some (.inr p), (m.tm.initialState, cache), frameStacks m inner (frameRegisters w c n s)⟩

private def frameInnerCfg (m : Machine) (outer : FrameRegister → Word) (c : m.tm.Cfg) : FrameCfg m :=
  ⟨some (c.l.elim (.inr .unload) Sum.inl), (c.var, none), frameStacks m c.stk outer⟩

private theorem frame_inner_stmt_runs (m : Machine) (outer : FrameRegister → Word)
    (q : m.tm.Stmt) (v : m.tm.σ) (S : ∀ k, List (m.tm.Γ k)) :
    TM2.stepAux (frameInnerStmt m q) (v, none) (frameStacks m S outer) =
      frameInnerCfg m outer (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [frameInnerStmt, TM2.stepAux, frame_stacks_update_inner, frameStacks]
    exact ih _ _
  | peek k f q ih =>
    simp only [frameInnerStmt, TM2.stepAux, frameStacks]
    exact ih _ _
  | pop k f q ih =>
    simp only [frameInnerStmt, TM2.stepAux, frame_stacks_update_inner, frameStacks]
    exact ih _ _
  | load f q ih =>
    simp only [frameInnerStmt, TM2.stepAux]
    exact ih _ _
  | branch p q r hq hr =>
    cases h : p v
    · simp only [frameInnerStmt, TM2.stepAux, h, Bool.cond_false]
      exact hr _ _
    · simp only [frameInnerStmt, TM2.stepAux, h, Bool.cond_true]
      exact hq _ _
  | goto f => rfl
  | halt => rfl

private theorem frame_inner_step (m : Machine) (framed : Bool) (outer : FrameRegister → Word)
    (c c' : m.tm.Cfg) (h : m.tm.step c = some c') :
    (frameTM m framed).step (frameInnerCfg m outer c) = some (frameInnerCfg m outer c') := by
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => simp [FinTM2.step] at h
  | some l =>
    have he : TM2.stepAux (m.tm.m l) v S = c' := Option.some.inj h
    subst c'
    exact congrArg some (frame_inner_stmt_runs m outer _ _ _)

private abbrev frameRun (m : Machine) (framed : Bool) : Option (FrameCfg m) → Option (FrameCfg m) :=
  fun c => c.bind (frameTM m framed).step

private theorem frame_run_after_step (m : Machine) (framed : Bool) {a b c : FrameCfg m} {steps : ℕ}
    (hab : (frameTM m framed).step a = some b)
    (hbc : (frameRun m framed)^[steps] (some b) = some c) :
    (frameRun m framed)^[steps + 1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change (frameRun m framed)^[steps] ((frameTM m framed).step a) = some c
  rwa [hab]

private theorem frame_duplicate_cons (m : Machine) (framed : Bool) (b : Bool)
    (w c s : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .duplicate cache (b :: w) c [] s) =
      some (frameAt m .duplicate (some b) w (b :: c) [] (b :: s)) := by
  change some (TM2.stepAux (frameOuterStmt m .duplicate) _ _) = _
  simp only [frameOuterStmt, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto,
    frame_stacks_update_outer, frame_registers_write_wire, frame_registers_write_context,
    frame_registers_write_scratch]

private theorem frame_duplicate_empty (m : Machine) (framed : Bool)
    (c s : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .duplicate cache [] c [] s) =
      some (frameAt m .feed none [] c [] s) := by
  change some (TM2.stepAux (frameOuterStmt m .duplicate) _ _) = _
  simp only [frameOuterStmt, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, frameGoto, frame_stacks_update_outer,
    frame_registers_write_wire]

private theorem frame_duplicate_runs (m : Machine) (framed : Bool)
    (w c s : Word) (cache : Option Bool) :
    (frameRun m framed)^[w.length + 1] (some (frameAt m .duplicate cache w c [] s)) =
      some (frameAt m .feed none [] (w.reverse ++ c) [] (w.reverse ++ s)) := by
  induction w generalizing c s cache with
  | nil => exact frame_duplicate_empty m framed c s cache
  | cons b w ih =>
    apply frame_run_after_step m framed (frame_duplicate_cons m framed b w c s cache)
    simpa only [List.reverse_cons, List.length_cons, List.append_eq_has_append, List.append_assoc, List.singleton_append] using ih (b :: c) (b :: s) (some b)

private theorem frame_read_length_cons (m : Machine) (framed : Bool)
    (w n : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .readLength cache (true :: w) [] n []) =
      some (frameAt m .readLength (some true) w [] (true :: n) []) := by
  change some (TM2.stepAux (frameOuterStmt m .readLength) _ _) = _
  simp only [frameOuterStmt, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto,
    frame_stacks_update_outer, frame_registers_write_wire, frame_registers_write_counter]

private theorem frame_read_length_delimiter (m : Machine) (framed : Bool)
    (w n : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .readLength cache (false :: w) [] n []) =
      some (frameAt m .readContext (some false) w [] n []) := by
  change some (TM2.stepAux (frameOuterStmt m .readLength) _ _) = _
  simp only [frameOuterStmt, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, Bool.cond_false, frameCache, Option.getD_some,
    frameGoto, frame_stacks_update_outer, frame_registers_write_wire]

private theorem frame_read_length_runs (m : Machine) (framed : Bool)
    (k : ℕ) (w n : Word) (cache : Option Bool) :
    (frameRun m framed)^[k + 1]
      (some (frameAt m .readLength cache (List.replicate k true ++ false :: w) [] n [])) =
      some (frameAt m .readContext (some false) w [] (List.replicate k true ++ n) []) := by
  induction k generalizing n cache with
  | zero => exact frame_read_length_delimiter m framed w n cache
  | succ k ih =>
    apply frame_run_after_step m framed (frame_read_length_cons m framed _ n cache)
    simpa only [List.replicate_succ', List.append_eq_has_append, List.append_assoc, List.singleton_append] using ih (true :: n) (some true)

private theorem frame_read_context_cons (m : Machine) (framed : Bool) (b : Bool)
    (w c n : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .readContext cache (b :: w) c (true :: n) []) =
      some (frameAt m .readContext (some b) w (b :: c) n []) := by
  change some (TM2.stepAux (frameOuterStmt m .readContext) _ _) = _
  simp only [frameOuterStmt, frameMove, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto,
    frame_stacks_update_outer, frame_registers_write_counter, frame_registers_write_wire,
    frame_registers_write_context]

private theorem frame_read_context_empty (m : Machine) (framed : Bool)
    (w c : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .readContext cache w c [] []) =
      some (frameAt m .readPayload none w c [] []) := by
  change some (TM2.stepAux (frameOuterStmt m .readContext) _ _) = _
  simp only [frameOuterStmt, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, frameGoto, frame_stacks_update_outer,
    frame_registers_write_counter]

private theorem frame_read_context_runs (m : Machine) (framed : Bool)
    (context w c : Word) (cache : Option Bool) :
    (frameRun m framed)^[context.length + 1]
      (some (frameAt m .readContext cache (context ++ w) c (List.replicate context.length true) [])) =
      some (frameAt m .readPayload none w (context.reverse ++ c) [] []) := by
  induction context generalizing c cache with
  | nil => exact frame_read_context_empty m framed w c cache
  | cons b context ih =>
    apply frame_run_after_step m framed (frame_read_context_cons m framed b _ c _ cache)
    simpa only [List.reverse_cons, List.length_cons, List.append_eq_has_append, List.append_assoc, List.singleton_append] using ih (b :: c) (some b)

private theorem frame_read_payload_cons (m : Machine) (framed : Bool) (b : Bool)
    (w c s : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .readPayload cache (b :: w) c [] s) =
      some (frameAt m .readPayload (some b) w c [] (b :: s)) := by
  change some (TM2.stepAux (frameOuterStmt m .readPayload) _ _) = _
  simp only [frameOuterStmt, frameMove, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto,
    frame_stacks_update_outer, frame_registers_write_wire, frame_registers_write_scratch]

private theorem frame_read_payload_empty (m : Machine) (framed : Bool)
    (c s : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .readPayload cache [] c [] s) =
      some (frameAt m .feed none [] c [] s) := by
  change some (TM2.stepAux (frameOuterStmt m .readPayload) _ _) = _
  simp only [frameOuterStmt, frameMove, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, frameGoto, frame_stacks_update_outer,
    frame_registers_write_wire]

private theorem frame_read_payload_runs (m : Machine) (framed : Bool)
    (w c s : Word) (cache : Option Bool) :
    (frameRun m framed)^[w.length + 1] (some (frameAt m .readPayload cache w c [] s)) =
      some (frameAt m .feed none [] c [] (w.reverse ++ s)) := by
  induction w generalizing s cache with
  | nil => exact frame_read_payload_empty m framed c s cache
  | cons b w ih =>
    apply frame_run_after_step m framed (frame_read_payload_cons m framed b w c s cache)
    simpa only [List.reverse_cons, List.length_cons, List.append_eq_has_append, List.append_assoc, List.singleton_append] using ih (b :: s) (some b)

private theorem frame_one_stack_update (t : FinTM2) (k : t.K) (a b : List (t.Γ k)) :
    update (serialOneStack t k a) k b = serialOneStack t k b := by
  simp only [serialOneStack, update_idem]

private theorem frame_feed_cons (m : Machine) (framed : Bool) (b : Bool)
    (c s : Word) (a : List (m.tm.Γ m.tm.k₀)) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .feed cache [] c [] (b :: s) (serialOneStack m.tm m.tm.k₀ a)) =
      some (frameAt m .feed (some b) [] c [] s
        (serialOneStack m.tm m.tm.k₀ (m.inputAlphabet.symm b :: a))) := by
  change some (TM2.stepAux (frameOuterStmt m .feed) _ _) = _
  simp only [frameOuterStmt, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto,
    frame_stacks_update_outer, frame_registers_write_scratch, frame_stacks_update_inner,
    serial_one_stack_at, frame_one_stack_update]

private theorem frame_feed_empty (m : Machine) (framed : Bool)
    (c : Word) (a : List (m.tm.Γ m.tm.k₀)) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .feed cache [] c [] [] (serialOneStack m.tm m.tm.k₀ a)) =
      some (frameInnerCfg m (frameRegisters [] c [] []) (initList m.tm a)) := by
  change some (TM2.stepAux (frameOuterStmt m .feed) _ _) = _
  simp only [frameOuterStmt, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, frame_stacks_update_outer,
    frame_registers_write_scratch]
  unfold frameInnerCfg
  rw [serial_init_stack]
  rfl

private theorem frame_feed_runs (m : Machine) (framed : Bool)
    (c s : Word) (a : List (m.tm.Γ m.tm.k₀)) (cache : Option Bool) :
    (frameRun m framed)^[s.length + 1]
      (some (frameAt m .feed cache [] c [] s (serialOneStack m.tm m.tm.k₀ a))) =
      some (frameInnerCfg m (frameRegisters [] c [] [])
        (initList m.tm (s.reverse.map m.inputAlphabet.symm ++ a))) := by
  induction s generalizing a cache with
  | nil => exact frame_feed_empty m framed c a cache
  | cons b s ih =>
    apply frame_run_after_step m framed (frame_feed_cons m framed b c s a cache)
    simpa only [List.reverse_cons, List.length_cons, List.map_append, List.map_singleton,
      List.append_assoc, List.singleton_append] using ih (m.inputAlphabet.symm b :: a) (some b)

private theorem frame_unload_cons (m : Machine) (framed : Bool) (b : Bool)
    (c w s : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .unload cache [] c [] s
      (serialOneStack m.tm m.tm.k₁ ((b :: w).map m.outputAlphabet.symm))) =
      some (frameAt m .unload (some b) [] c [] (b :: s)
        (serialOneStack m.tm m.tm.k₁ (w.map m.outputAlphabet.symm))) := by
  change some (TM2.stepAux (frameOuterStmt m .unload) _ _) = _
  simp only [frameOuterStmt, TM2.stepAux, frameStacks, List.map_cons, serial_one_stack_at,
    List.head?_cons, Option.map_some, Equiv.apply_symm_apply, List.tail_cons, Option.isSome_some,
    Bool.cond_true, frameCache, Option.getD_some, frameGoto, frame_stacks_update_inner,
    frame_one_stack_update, frame_stacks_update_outer, frameRegisters, frame_registers_write_scratch]

private theorem frame_unload_empty (m : Machine) (framed : Bool)
    (c s : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .unload cache [] c [] s
      (serialOneStack m.tm m.tm.k₁ [])) = some (frameAt m .writePayload none [] c [] s) := by
  change some (TM2.stepAux (frameOuterStmt m .unload) _ _) = _
  simp only [frameOuterStmt, TM2.stepAux, frameStacks, List.head?_nil, Option.map_none, List.tail_nil,
    Option.isSome_none, Bool.cond_false, frameGoto, frame_stacks_update_inner, serial_one_stack_empty]
  have he := serial_one_stack_empty m.tm m.tm.k₁
  change update (fun _ => []) m.tm.k₁ [] = (fun _ => []) at he
  rw [he]

private theorem frame_unload_runs (m : Machine) (framed : Bool) (c w s : Word) (cache : Option Bool) :
    (frameRun m framed)^[w.length + 1]
      (some (frameAt m .unload cache [] c [] s (serialOneStack m.tm m.tm.k₁ (w.map m.outputAlphabet.symm)))) =
      some (frameAt m .writePayload none [] c [] (w.reverse ++ s)) := by
  induction w generalizing s cache with
  | nil => exact frame_unload_empty m framed c s cache
  | cons b w ih =>
    apply frame_run_after_step m framed (frame_unload_cons m framed b c w s cache)
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append] using
      ih (b :: s) (some b)

private theorem frame_write_payload_cons (m : Machine) (framed : Bool) (b : Bool)
    (w c s : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .writePayload cache w c [] (b :: s)) =
      some (frameAt m .writePayload (some b) (b :: w) c [] s) := by
  change some (TM2.stepAux (frameOuterStmt m .writePayload) _ _) = _
  simp only [frameOuterStmt, frameMove, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto,
    frame_stacks_update_outer, frame_registers_write_wire, frame_registers_write_scratch]

private theorem frame_write_payload_empty (m : Machine) (framed : Bool)
    (w c : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .writePayload cache w c [] []) =
      some (frameAt m .writeContext none w c [] []) := by
  change some (TM2.stepAux (frameOuterStmt m .writePayload) _ _) = _
  simp only [frameOuterStmt, frameMove, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, frameGoto, frame_stacks_update_outer,
    frame_registers_write_wire, frame_registers_write_scratch]

private theorem frame_write_payload_runs (m : Machine) (framed : Bool) (w c s : Word) (cache : Option Bool) :
    (frameRun m framed)^[s.length + 1] (some (frameAt m .writePayload cache w c [] s)) =
      some (frameAt m .writeContext none (s.reverse ++ w) c [] []) := by
  induction s generalizing w cache with
  | nil => exact frame_write_payload_empty m framed w c cache
  | cons b s ih =>
    apply frame_run_after_step m framed (frame_write_payload_cons m framed b w c s cache)
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append] using
      ih (b :: w) (some b)

private theorem frame_write_context_cons (m : Machine) (framed : Bool) (b : Bool)
    (w c n : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .writeContext cache w (b :: c) n []) =
      some (frameAt m .writeContext (some b) (b :: w) c (true :: n) []) := by
  change some (TM2.stepAux (frameOuterStmt m .writeContext) _ _) = _
  simp only [frameOuterStmt, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons, List.tail_cons,
    Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto, frame_stacks_update_outer,
    frame_registers_write_wire, frame_registers_write_context, frame_registers_write_counter]

private theorem frame_write_context_empty (m : Machine) (framed : Bool)
    (w n : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .writeContext cache w [] n []) =
      some (frameAt m .writeLength none (false :: w) [] n []) := by
  change some (TM2.stepAux (frameOuterStmt m .writeContext) _ _) = _
  simp only [frameOuterStmt, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false, frameGoto, frame_stacks_update_outer, frame_registers_write_context,
    frame_registers_write_wire]

private theorem frame_write_context_runs (m : Machine) (framed : Bool) (w c n : Word) (cache : Option Bool) :
    (frameRun m framed)^[c.length + 1] (some (frameAt m .writeContext cache w c n [])) =
      some (frameAt m .writeLength none (false :: (c.reverse ++ w)) [] (List.replicate c.length true ++ n) []) := by
  induction c generalizing w n cache with
  | nil => exact frame_write_context_empty m framed w n cache
  | cons b c ih =>
    apply frame_run_after_step m framed (frame_write_context_cons m framed b w c n cache)
    simpa only [List.reverse_cons, List.length_cons, List.replicate_succ', List.append_assoc,
      List.singleton_append] using ih (b :: w) (true :: n) (some b)

private theorem frame_write_length_cons (m : Machine) (framed : Bool) (b : Bool)
    (w n : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .writeLength cache w [] (b :: n) []) =
      some (frameAt m .writeLength (some b) (b :: w) [] n []) := by
  change some (TM2.stepAux (frameOuterStmt m .writeLength) _ _) = _
  simp only [frameOuterStmt, frameMove, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto,
    frame_stacks_update_outer, frame_registers_write_wire, frame_registers_write_counter]

private theorem frame_write_length_empty (m : Machine) (framed : Bool) (w : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .writeLength cache w [] [] []) =
      some (haltList (frameTM m framed) w) := by
  change some (TM2.stepAux (frameOuterStmt m .writeLength) _ _) = _
  simp only [frameOuterStmt, frameMove, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, frame_stacks_update_outer, frame_registers_write_counter]
  have hs : (haltList (frameTM m framed) w).stk =
      frameStacks m (fun _ => []) (frameRegisters w [] [] []) := by
    funext k
    rcases k with k | k
    · rfl
    · cases k <;> rfl
  exact congrArg (fun S => some (⟨none, (m.tm.initialState, none), S⟩ : FrameCfg m)) hs.symm

private theorem frame_write_length_runs (m : Machine) (framed : Bool) (w n : Word) (cache : Option Bool) :
    (frameRun m framed)^[n.length + 1] (some (frameAt m .writeLength cache w [] n [])) =
      some (haltList (frameTM m framed) (n.reverse ++ w)) := by
  induction n generalizing w cache with
  | nil => exact frame_write_length_empty m framed w cache
  | cons b n ih =>
    apply frame_run_after_step m framed (frame_write_length_cons m framed b w n cache)
    exact (ih (b :: w) (some b)).trans (by
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      rfl)

private theorem frame_initial (m : Machine) (framed : Bool) (w : Word) :
    initList (frameTM m framed) w = frameAt m (frameEntry framed) none w [] [] [] := by
  have hs : (initList (frameTM m framed) w).stk =
      frameStacks m (fun _ => []) (frameRegisters w [] [] []) := by
    funext k
    rcases k with k | k
    · rfl
    · cases k <;> rfl
  exact congrArg (fun S => (⟨some (.inr (frameEntry framed)), (m.tm.initialState, none), S⟩ :
    FrameCfg m)) hs

private theorem frame_prepare_unframed (m : Machine) (w : Word) :
    (frameRun m false)^[w.length + 1 + (w.length + 1)]
      (some (initList (frameTM m false) w)) =
      some (frameInnerCfg m (frameRegisters [] w.reverse [] []) (initList m.tm (w.map m.inputAlphabet.symm))) := by
  have hd := frame_duplicate_runs m false w [] [] none
  rw [List.append_nil] at hd
  have hf := frame_feed_runs m false w.reverse w.reverse [] none
  rw [List.reverse_reverse, List.length_reverse, List.append_nil, serial_one_stack_empty] at hf
  change (frameRun m false)^[w.length + 1] (some (frameAt m .feed none [] w.reverse [] w.reverse)) = _ at hf
  rw [frame_initial, frameEntry, ite_eq_right (by decide), Function.iterate_add_apply, hd]
  exact hf

private theorem frame_prepare_framed (m : Machine) (context body : Word) :
    (frameRun m true)^[body.length + 1 + (body.length + 1) + (context.length + 1) + (context.length + 1)]
      (some (initList (frameTM m true) (frameWord context body))) =
      some (frameInnerCfg m (frameRegisters [] context.reverse [] [])
        (initList m.tm (body.map m.inputAlphabet.symm))) := by
  have h₁ := frame_read_length_runs m true context.length (context ++ body) [] none
  rw [List.append_nil] at h₁
  have h₂ := frame_read_context_runs m true context body [] (some false)
  rw [List.append_nil] at h₂
  have h₃ := frame_read_payload_runs m true body context.reverse [] none
  rw [List.append_nil] at h₃
  have h₄ := frame_feed_runs m true context.reverse body.reverse [] none
  rw [List.reverse_reverse, List.length_reverse, List.append_nil, serial_one_stack_empty] at h₄
  change (frameRun m true)^[body.length + 1] (some (frameAt m .feed none [] context.reverse [] body.reverse)) = _ at h₄
  rw [frame_initial, Function.iterate_add_apply]
  change (frameRun m true)^[body.length + 1 + (body.length + 1) + (context.length + 1)]
    ((frameRun m true)^[context.length + 1] (some (frameAt m .readLength none
      (List.replicate context.length true ++ false :: (context ++ body)) [] [] []))) = _
  rw [h₁, Function.iterate_add_apply, h₂, Function.iterate_add_apply, h₃]
  exact h₄

private theorem frame_finish (m : Machine) (framed : Bool) (context body : Word) :
    (frameRun m framed)^[context.length + 1 + (context.length + 1) + (body.length + 1) + (body.length + 1)]
      (some (frameInnerCfg m (frameRegisters [] context.reverse [] [])
        (haltList m.tm (body.map m.outputAlphabet.symm)))) =
      some (haltList (frameTM m framed) (frameWord context body)) := by
  have hi : frameInnerCfg m (frameRegisters [] context.reverse [] []) (haltList m.tm (body.map m.outputAlphabet.symm)) =
      frameAt m .unload none [] context.reverse [] [] (serialOneStack m.tm m.tm.k₁ (body.map m.outputAlphabet.symm)) := by
    unfold frameInnerCfg
    rw [serial_halt_stack]
    rfl
  have h₁ := frame_unload_runs m framed context.reverse body [] none
  rw [List.append_nil] at h₁
  have h₂ := frame_write_payload_runs m framed [] context.reverse body.reverse none
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at h₂
  have h₃ := frame_write_context_runs m framed body context.reverse [] none
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at h₃
  have h₄ := frame_write_length_runs m framed (false :: (context ++ body)) (List.replicate context.length true) none
  rw [List.length_replicate, List.reverse_replicate] at h₄
  rw [hi, Function.iterate_add_apply, h₁, Function.iterate_add_apply, h₂, Function.iterate_add_apply, h₃]
  exact h₄

/-- With an unframed input, keep a copy of the original word. With a framed
input, run only on its payload and copy the context to the new frame. -/
private noncomputable def frameMachine (m : Machine) (framed : Bool) : Machine where
  tm := frameTM m framed
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := by
    intro k
    change Finite (frameAlphabet m k)
    rcases k with k | k
    · exact m.finiteAlphabet k
    · exact inferInstanceAs (Finite Bool)
  bound := m.bound + Polynomial.C 2 * Machine.outputLengthBound m +
    Polynomial.C 4 * Polynomial.X + Polynomial.C 8

private theorem frame_machine_from_preparation (m : Machine) (framed : Bool)
    (wire context body output : Word) (steps : ℕ)
    (hPre : (frameRun m framed)^[steps] (some (initList (frameTM m framed) wire)) =
      some (frameInnerCfg m (frameRegisters [] context.reverse [] []) (initList m.tm (body.map m.inputAlphabet.symm))))
    (hTime : steps ≤ 2 * wire.length + 4) (hContext : context.length ≤ wire.length)
    (hBody : body.length ≤ wire.length) (hm : m.runs body output) :
    (frameMachine m framed).runs wire (frameWord context output) := by
  have hSize := (Machine.output_length_le m body output hm).trans
    (serial_polynomial_mono (Machine.outputLengthBound m) hBody)
  obtain ⟨run⟩ := hm
  have hInner : (frameRun m framed)^[run.steps]
      (some (frameInnerCfg m (frameRegisters [] context.reverse [] []) (initList m.tm (body.map m.inputAlphabet.symm)))) =
      some (frameInnerCfg m (frameRegisters [] context.reverse [] []) (haltList m.tm (output.map m.outputAlphabet.symm))) :=
    lift_successful_iteration m.tm.step (frameTM m framed).step
      (frameInnerCfg m (frameRegisters [] context.reverse [] [])) (frame_inner_step m framed _)
      run.steps _ _ run.evals_in_steps
  let finishSteps := context.length + 1 + (context.length + 1) + (output.length + 1) + (output.length + 1)
  refine ⟨⟨⟨finishSteps + run.steps + steps, ?_⟩, ?_⟩⟩
  · change (frameRun m framed)^[finishSteps + run.steps + steps]
      (some (initList (frameTM m framed) (wire.map (Equiv.refl Bool).symm))) =
      some (haltList (frameTM m framed) ((frameWord context output).map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, Function.iterate_add_apply, hPre, hInner]
    exact frame_finish m framed context output
  · have hInnerTime := run.steps_le_m.trans (serial_polynomial_mono m.bound hBody)
    simp only [frameMachine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    dsimp only [finishSteps] at *
    omega

private theorem frame_machine_retains_input (m : Machine) (input output : Word)
    (hm : m.runs input output) :
    (frameMachine m false).runs input (frameWord input output) :=
  frame_machine_from_preparation m false input input input output _ (frame_prepare_unframed m input)
    (by omega) le_rfl le_rfl hm

private theorem frame_machine_maps_payload (m : Machine) (context body output : Word)
    (hm : m.runs body output) :
    (frameMachine m true).runs (frameWord context body) (frameWord context output) := by
  apply frame_machine_from_preparation m true _ context body output _ (frame_prepare_framed m context body) _ _ _ hm
  all_goals rw [frameWord_length]; omega

/-- Apply the machine and retain the original word as context. -/
noncomputable def Machine.retainInput (m : Machine) : Machine := frameMachine m false

/-- Apply the machine to the payload of an existing frame and preserve its context. -/
noncomputable def Machine.mapFramePayload (m : Machine) : Machine := frameMachine m true

theorem Machine.runs_retainInput (m : Machine) {input output : Word} (h : m.runs input output) :
    m.retainInput.runs input (frameWord input output) := frame_machine_retains_input m input output h

theorem Machine.runs_mapFramePayload (m : Machine) (context : Word) {input output : Word}
    (h : m.runs input output) : m.mapFramePayload.runs (frameWord context input) (frameWord context output) :=
  frame_machine_maps_payload m context input output h

end BoundedWeights
