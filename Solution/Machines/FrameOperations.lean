module

public import Solution.Machines.Framing
import Solution.Machines.Composition
import all Solution.Machines.GraphHeader

/-! Swap, project, and transform the two words carried in a frame.

Adapted from forest-augmentation, revision ff10561.
-/

public section
set_option autoImplicit false

namespace BoundedWeights

open Function Turing

private inductive FrameExchangeRegister
  | wire | count | target | matrix
  deriving DecidableEq

private instance : Fintype FrameExchangeRegister where
  elems := {.wire, .count, .target, .matrix}
  complete k := by cases k <;> simp

private inductive FrameExchangePhase
  | length (keep : Bool)
  | field (keep : Bool)
  | matrix
  | write (target : Bool)
  | writeCount
  deriving DecidableEq

private instance : Fintype FrameExchangePhase where
  elems := {.length true, .length false, .field true, .field false, .matrix, .write true, .write false, .writeCount}
  complete p := by
    cases p with
    | length b | field b | write b => cases b <;> simp
    | matrix | writeCount => simp

private abbrev FrameExchangeStmt := TM2.Stmt (fun _ : FrameExchangeRegister => Bool) FrameExchangePhase (Option Bool)
private abbrev FrameExchangeCfg := TM2.Cfg (fun _ : FrameExchangeRegister => Bool) FrameExchangePhase (Option Bool)

private def cfGoto (p : FrameExchangePhase) : FrameExchangeStmt := .goto fun _ => p
private def cfPop (k : FrameExchangeRegister) (q : FrameExchangeStmt) : FrameExchangeStmt := .pop k (fun _ b => b) q
private def cfBit (b : Option Bool) : Bool := b.getD false

private def frameExchangeProgram : FrameExchangePhase → FrameExchangeStmt
  | .length keep => cfPop .wire (.branch Option.isSome
      (.branch cfBit (.push .count (fun _ => true) (cfGoto (.length keep))) (cfGoto (.field keep))) .halt)
  | .field keep => cfPop .count (.branch Option.isSome
      (cfPop .wire (.branch Option.isSome
        (if keep then .push .target cfBit (cfGoto (.field keep)) else cfGoto (.field keep)) .halt))
      (if keep then cfGoto (.length false) else cfGoto .matrix))
  | .matrix => cfPop .wire (.branch Option.isSome
      (.push .matrix cfBit (.push .count (fun _ => true) (cfGoto .matrix))) (cfGoto (.write true)))
  | .write target => cfPop (if target then .target else .matrix) (.branch Option.isSome
      (.push .wire cfBit (cfGoto (.write target)))
      (if target then cfGoto (.write false) else .push .wire (fun _ => false) (cfGoto .writeCount)))
  | .writeCount => cfPop .count (.branch Option.isSome
      (.push .wire cfBit (cfGoto .writeCount)) .halt)

private abbrev frameExchangeTM : FinTM2 where
  K := FrameExchangeRegister
  k₀ := .wire
  k₁ := .wire
  Γ := fun _ => Bool
  Λ := FrameExchangePhase
  main := .length true
  σ := Option Bool
  initialState := none
  m := frameExchangeProgram

private def cfRegisters (wire count target matrix : Word) : FrameExchangeRegister → Word
  | .wire => wire
  | .count => count
  | .target => target
  | .matrix => matrix

private theorem cf_set_wire (w c t m v : Word) :
    update (cfRegisters w c t m) .wire v = cfRegisters v c t m := by funext k; cases k <;> rfl
private theorem cf_set_count (w c t m v : Word) :
    update (cfRegisters w c t m) .count v = cfRegisters w v t m := by funext k; cases k <;> rfl
private theorem cf_set_target (w c t m v : Word) :
    update (cfRegisters w c t m) .target v = cfRegisters w c v m := by funext k; cases k <;> rfl
private theorem cf_set_matrix (w c t m v : Word) :
    update (cfRegisters w c t m) .matrix v = cfRegisters w c t v := by funext k; cases k <;> rfl

private abbrev cfAt (phase : FrameExchangePhase) (cache : Option Bool) (w c t m : Word) : FrameExchangeCfg :=
  ⟨some phase, cache, cfRegisters w c t m⟩

private abbrev cfRun : Option FrameExchangeCfg → Option FrameExchangeCfg := fun c => c.bind frameExchangeTM.step

private theorem cf_run_after {a b c : FrameExchangeCfg} {n : ℕ}
    (hab : frameExchangeTM.step a = some b) (hbc : cfRun^[n] (some b) = some c) :
    cfRun^[n + 1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change cfRun^[n] (frameExchangeTM.step a) = some c
  rwa [hab]

private theorem cf_read_length_step (keep bit : Bool) (w c t : Word) (cache : Option Bool) :
    frameExchangeTM.step (cfAt (.length keep) cache (bit :: w) c t []) =
      some (if bit then cfAt (.length keep) (some true) w (true :: c) t []
        else cfAt (.field keep) (some false) w c t []) := by
  cases bit
  all_goals
    change some (TM2.stepAux (frameExchangeProgram (.length keep)) _ _) = _
    simp [frameExchangeProgram, cfPop, cfBit, cfGoto, TM2.stepAux, cfRegisters, cf_set_wire, cf_set_count]

private theorem cf_read_length_runs (keep : Bool) (n : ℕ) (w c t : Word) (cache : Option Bool) :
    cfRun^[n + 1] (some (cfAt (.length keep) cache (List.replicate n true ++ false :: w) c t [])) =
      some (cfAt (.field keep) (some false) w (List.replicate n true ++ c) t []) := by
  induction n generalizing c cache with
  | zero => exact cf_read_length_step keep false w c t cache
  | succ n ih =>
    apply cf_run_after (cf_read_length_step keep true (List.replicate n true ++ false :: w) c t cache)
    simpa only [ite_true, List.replicate_succ', List.append_assoc, List.singleton_append] using ih (true :: c) (some true)

private theorem cf_read_field_step (keep bit : Bool) (w c t : Word) (cache : Option Bool) :
    frameExchangeTM.step (cfAt (.field keep) cache (bit :: w) (true :: c) t []) =
      some (cfAt (.field keep) (some bit) w c (if keep then bit :: t else t) []) := by
  cases keep
  all_goals
    change some (TM2.stepAux (frameExchangeProgram (.field _)) _ _) = _
    simp [frameExchangeProgram, cfPop, cfBit, cfGoto, TM2.stepAux, cfRegisters, cf_set_wire, cf_set_count, cf_set_target]

private theorem cf_read_field_end (keep : Bool) (w t : Word) (cache : Option Bool) :
    frameExchangeTM.step (cfAt (.field keep) cache w [] t []) =
      some (cfAt (if keep then .length false else .matrix) none w [] t []) := by
  cases keep
  all_goals
    change some (TM2.stepAux (frameExchangeProgram (.field _)) _ _) = _
    simp [frameExchangeProgram, cfPop, cfGoto, TM2.stepAux, cfRegisters, cf_set_count]

private theorem cf_read_field_runs (keep : Bool) (field w t : Word) (cache : Option Bool) :
    cfRun^[field.length + 1] (some (cfAt (.field keep) cache (field ++ w) (List.replicate field.length true) t [])) =
      some (cfAt (if keep then .length false else .matrix) none w []
        (if keep then field.reverse ++ t else t) []) := by
  induction field generalizing t cache with
  | nil => cases keep <;> exact cf_read_field_end _ w t cache
  | cons bit field ih =>
    cases keep
    · have hs := cf_read_field_step false bit (field ++ w) (List.replicate field.length true) t cache
      simp only [Bool.false_eq_true, ite_false] at hs ⊢
      exact cf_run_after hs (ih t (some bit))
    · have hs := cf_read_field_step true bit (field ++ w) (List.replicate field.length true) t cache
      simp only [ite_true] at hs ⊢
      apply cf_run_after hs
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih (bit :: t) (some bit)

private theorem cf_read_matrix_step (bit : Bool) (w c t m : Word) (cache : Option Bool) :
    frameExchangeTM.step (cfAt .matrix cache (bit :: w) c t m) =
      some (cfAt .matrix (some bit) w (true :: c) t (bit :: m)) := by
  change some (TM2.stepAux (frameExchangeProgram .matrix) _ _) = _
  simp [frameExchangeProgram, cfPop, cfBit, cfGoto, TM2.stepAux, cfRegisters, cf_set_wire, cf_set_count, cf_set_matrix]

private theorem cf_read_matrix_end (c t m : Word) (cache : Option Bool) :
    frameExchangeTM.step (cfAt .matrix cache [] c t m) = some (cfAt (.write true) none [] c t m) := by
  change some (TM2.stepAux (frameExchangeProgram .matrix) _ _) = _
  simp [frameExchangeProgram, cfPop, cfGoto, TM2.stepAux, cfRegisters, cf_set_wire]

private theorem cf_read_matrix_runs (matrix c t m : Word) (cache : Option Bool) :
    cfRun^[matrix.length + 1] (some (cfAt .matrix cache matrix c t m)) =
      some (cfAt (.write true) none [] (List.replicate matrix.length true ++ c) t (matrix.reverse ++ m)) := by
  induction matrix generalizing c m cache with
  | nil => exact cf_read_matrix_end c t m cache
  | cons bit matrix ih =>
    apply cf_run_after (cf_read_matrix_step bit matrix c t m cache)
    rw [List.reverse_cons, List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append,
      List.append_assoc, List.singleton_append]
    exact ih (true :: c) (bit :: m) (some bit)

private abbrev cfWriteAt (target : Bool) (cache : Option Bool) (w c todo other : Word) : FrameExchangeCfg :=
  cfAt (.write target) cache w c (if target then todo else other) (if target then other else todo)

private theorem cf_write_step (target bit : Bool) (w c todo other : Word) (cache : Option Bool) :
    frameExchangeTM.step (cfWriteAt target cache w c (bit :: todo) other) =
      some (cfWriteAt target (some bit) (bit :: w) c todo other) := by
  cases target
  all_goals
    change some (TM2.stepAux (frameExchangeProgram (.write _)) _ _) = _
    simp [frameExchangeProgram, cfPop, cfBit, cfGoto, TM2.stepAux, cfRegisters, cf_set_wire, cf_set_target, cf_set_matrix]

private theorem cf_write_end (target : Bool) (w c other : Word) (cache : Option Bool) :
    frameExchangeTM.step (cfWriteAt target cache w c [] other) =
      some (if target then cfAt (.write false) none w c [] other
        else cfAt .writeCount none (false :: w) c other []) := by
  cases target
  all_goals
    change some (TM2.stepAux (frameExchangeProgram (.write _)) _ _) = _
    simp [frameExchangeProgram, cfPop, cfGoto, TM2.stepAux, cfRegisters, cf_set_wire, cf_set_target, cf_set_matrix]

private theorem cf_write_runs (target : Bool) (todo w c other : Word) (cache : Option Bool) :
    cfRun^[todo.length + 1] (some (cfWriteAt target cache w c todo other)) =
      some (if target then cfAt (.write false) none (todo.reverse ++ w) c [] other
        else cfAt .writeCount none (false :: (todo.reverse ++ w)) c other []) := by
  induction todo generalizing w cache with
  | nil => exact cf_write_end target w c other cache
  | cons bit todo ih =>
    apply cf_run_after (cf_write_step target bit w c todo other cache)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (bit :: w) (some bit)

private theorem cf_write_count_runs (ticks w : Word) (cache : Option Bool) :
    cfRun^[ticks.length + 1] (some (cfAt .writeCount cache w ticks [] [])) =
      some (haltList frameExchangeTM (ticks.reverse ++ w)) := by
  induction ticks generalizing w cache with
  | nil =>
    change some (TM2.stepAux (frameExchangeProgram .writeCount) _ _) = _
    simp only [frameExchangeProgram, cfPop, TM2.stepAux, cfRegisters, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, cf_set_count, List.reverse_nil, List.nil_append]
    have hs : (haltList frameExchangeTM w).stk = cfRegisters w [] [] [] := by funext k; cases k <;> rfl
    exact congrArg (fun S => some (⟨none, none, S⟩ : FrameExchangeCfg)) hs.symm
  | cons bit ticks ih =>
    have h : frameExchangeTM.step (cfAt .writeCount cache w (bit :: ticks) [] []) =
        some (cfAt .writeCount (some bit) (bit :: w) ticks [] []) := by
      change some (TM2.stepAux (frameExchangeProgram .writeCount) _ _) = _
      simp [frameExchangeProgram, cfPop, cfBit, cfGoto, TM2.stepAux, cfRegisters, cf_set_count, cf_set_wire]
    apply cf_run_after h
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (bit :: w) (some bit)

private noncomputable def frameExchangeMachine : Machine where
  tm := frameExchangeTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  bound := Polynomial.C 3 * Polynomial.X + Polynomial.C 2

/-- Move the tagged matrix to the context field, preserving the target
mask and discarding the opaque potential. -/
private theorem frame_exchange_machine_computes (target potential matrix : Word) :
    frameExchangeMachine.runs (frameWord target (frameWord potential matrix))
      (frameWord matrix target) := by
  let w := frameWord target (frameWord potential matrix)
  let out := frameWord matrix target
  let ticks := List.replicate matrix.length true
  let rest := frameWord potential matrix
  let steps := matrix.length + 1 + (matrix.length + 1) + (target.length + 1) + (matrix.length + 1) +
    (potential.length + 1) + (potential.length + 1) + (target.length + 1) + (target.length + 1)
  refine ⟨⟨⟨steps, ?_⟩, ?_⟩⟩
  · have hi : initList frameExchangeTM w = cfAt (.length true) none w [] [] [] := by
      have hs : (initList frameExchangeTM w).stk = cfRegisters w [] [] [] := by funext k; cases k <;> rfl
      exact congrArg (fun S => (⟨some (.length true), none, S⟩ : FrameExchangeCfg)) hs
    have h₁ := cf_read_length_runs true target.length (target ++ rest) [] [] none
    have h₂ := cf_read_field_runs true target rest [] (some false)
    have h₃ := cf_read_length_runs false potential.length (potential ++ matrix) [] target.reverse none
    have h₄ := cf_read_field_runs false potential matrix target.reverse (some false)
    have h₅ := cf_read_matrix_runs matrix [] target.reverse [] none
    have h₆ := cf_write_runs true target.reverse [] ticks matrix.reverse none
    have h₇ := cf_write_runs false matrix.reverse target ticks [] none
    have h₈ := cf_write_count_runs ticks (false :: (matrix ++ target)) none
    simp only [List.append_nil] at h₁ h₂ h₃ h₅ h₆
    simp only [cfWriteAt, ticks, ite_true, Bool.false_eq_true, ite_false, List.length_reverse, List.reverse_reverse] at h₆ h₇
    simp only [ite_true, Bool.false_eq_true, ite_false] at h₂ h₄
    simp only [ticks, List.length_replicate, List.reverse_replicate] at h₈
    change cfRun^[steps] (some (initList frameExchangeTM (w.map (Equiv.refl Bool).symm))) =
      some (haltList frameExchangeTM (out.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, steps, hi]
    change cfRun^[_] (some (cfAt (.length true) none (List.replicate target.length true ++ false :: (target ++ rest))
      [] [] [])) = _
    rw [Function.iterate_add_apply, h₁, Function.iterate_add_apply, h₂, Function.iterate_add_apply]
    change cfRun^[_] (cfRun^[_] (some (cfAt (.length false) none
      (List.replicate potential.length true ++ false :: (potential ++ matrix)) [] target.reverse []))) = _
    rw [h₃, Function.iterate_add_apply, h₄, Function.iterate_add_apply, h₅, Function.iterate_add_apply, h₆,
      Function.iterate_add_apply, h₇]
    exact h₈
  · have hIn : w.length = 2 * target.length + 1 + (2 * potential.length + 1 + matrix.length) := by
      simp only [w, frameWord_length]
    simp only [frameExchangeMachine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change steps ≤ 3 * w.length + 2
    dsimp only [steps]
    omega

private abbrev FrameTailStmt := TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool)
private abbrev FrameTailCfg := TM2.Cfg (fun _ : Unit => Bool) Unit (Option Bool)

private def frameTailProgram (erase : Bool) : FrameTailStmt :=
  if erase then .pop () (fun _ bit => bit) (.branch Option.isSome (.goto fun _ => ()) .halt)
  else .push () (fun _ => false) .halt

private abbrev frameTailTM (erase : Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m := fun _ => frameTailProgram erase

private abbrev ftAt (phase : Option Unit) (cache : Option Bool) (w : Word) : FrameTailCfg :=
  ⟨phase, cache, fun _ => w⟩

private abbrev ftRun (erase : Bool) : Option FrameTailCfg → Option FrameTailCfg :=
  fun c => c.bind (frameTailTM erase).step

private theorem ft_init (erase : Bool) (w : Word) : initList (frameTailTM erase) w = ftAt (some ()) none w := by
  have hs : (initList (frameTailTM erase) w).stk = fun _ => w := by funext k; cases k; rfl
  exact congrArg (fun S => (⟨some (), none, S⟩ : FrameTailCfg)) hs

private theorem ft_halt (erase : Bool) (w : Word) : haltList (frameTailTM erase) w = ftAt none none w := by
  have hs : (haltList (frameTailTM erase) w).stk = fun _ => w := by funext k; cases k; rfl
  exact congrArg (fun S => (⟨none, none, S⟩ : FrameTailCfg)) hs

private theorem ft_erase_runs (w : Word) (cache : Option Bool) :
    (ftRun true)^[w.length + 1] (some (ftAt (some ()) cache w)) = some (ftAt none none []) := by
  induction w generalizing cache with
  | nil =>
    change some (TM2.stepAux (frameTailProgram true) cache (fun _ => [])) = _
    simp [frameTailProgram, TM2.stepAux]
  | cons bit w ih =>
    have h : (frameTailTM true).step (ftAt (some ()) cache (bit :: w)) = some (ftAt (some ()) (some bit) w) := by
      change some (TM2.stepAux (frameTailProgram true) cache (fun _ => bit :: w)) = _
      simp [frameTailProgram, TM2.stepAux, unit_stack_update]
    change (ftRun true)^[w.length + 1 + 1] (some (ftAt (some ()) cache (bit :: w))) = _
    rw [Function.iterate_succ_apply]
    change (ftRun true)^[w.length + 1] ((frameTailTM true).step (ftAt (some ()) cache (bit :: w))) = _
    rw [h]
    exact ih (some bit)

private noncomputable def frameTailMachine (erase : Bool) : Machine where
  tm := frameTailTM erase
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  bound := Polynomial.X + Polynomial.C 1

private theorem erase_frame_tail_computes (w : Word) : (frameTailMachine true).runs w [] := by
  refine ⟨⟨⟨w.length + 1, ?_⟩, ?_⟩⟩
  · change (ftRun true)^[w.length + 1] (some (initList (frameTailTM true) (w.map (Equiv.refl Bool).symm))) =
      some (haltList (frameTailTM true) ([].map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, ft_init, ft_halt]
    exact ft_erase_runs w none
  · simp only [frameTailMachine, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact le_rfl

private theorem prepend_empty_frame_computes (w : Word) : (frameTailMachine false).runs w (false :: w) := by
  refine ⟨⟨⟨1, ?_⟩, ?_⟩⟩
  · change (ftRun false)^[1] (some (initList (frameTailTM false) (w.map (Equiv.refl Bool).symm))) =
      some (haltList (frameTailTM false) ((false :: w).map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, ft_init, ft_halt]
    change some (TM2.stepAux (frameTailProgram false) none (fun _ => w)) = _
    simp [frameTailProgram, TM2.stepAux, unit_stack_update]
    rfl
  · simp only [frameTailMachine, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega

noncomputable def Machine.keepFrameContext : Machine :=
  ((frameTailMachine true).mapFramePayload).compose Machine.dropUnaryPrefix

theorem Machine.runs_keepFrameContext (context payload : Word) :
    Machine.keepFrameContext.runs (frameWord context payload) context := by
  have h := Machine.runs_mapFramePayload (frameTailMachine true) context (erase_frame_tail_computes payload)
  have ht : Machine.dropUnaryPrefix.runs (frameWord context []) context := by
    simpa only [frameWord,List.append_nil] using Machine.runs_dropUnaryPrefix context.length context
  exact Machine.runs_compose _ _ _ _ _ h ht

noncomputable def Machine.swapFrame : Machine :=
  ((frameTailMachine false).mapFramePayload).compose frameExchangeMachine

theorem Machine.runs_swapFrame (context payload : Word) :
    Machine.swapFrame.runs (frameWord context payload) (frameWord payload context) := by
  have h := Machine.runs_mapFramePayload (frameTailMachine false) context (prepend_empty_frame_computes payload)
  exact Machine.runs_compose _ _ _ _ _ h (frame_exchange_machine_computes context [] payload)

noncomputable def Machine.takeFramePayload : Machine :=
  Machine.swapFrame.compose Machine.keepFrameContext

theorem Machine.runs_takeFramePayload (context payload : Word) :
    Machine.takeFramePayload.runs (frameWord context payload) payload :=
  Machine.runs_compose _ _ _ _ _ (Machine.runs_swapFrame context payload)
    (Machine.runs_keepFrameContext payload context)

noncomputable def Machine.mapFrameContext (m : Machine) : Machine :=
  (Machine.swapFrame.compose m.mapFramePayload).compose Machine.swapFrame

theorem Machine.runs_mapFrameContext (m : Machine) (context payload output : Word)
    (h : m.runs context output) :
    (m.mapFrameContext).runs (frameWord context payload) (frameWord output payload) :=
  Machine.runs_compose _ _ _ _ _
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_swapFrame context payload)
      (Machine.runs_mapFramePayload m payload h))
    (Machine.runs_swapFrame payload output)

/-- Run two machines on the same input and retain both outputs in a frame. -/
noncomputable def Machine.pairOutput (left right : Machine) : Machine :=
  right.retainInput.compose left.mapFrameContext

theorem Machine.runs_pairOutput (left right : Machine) (input l r : Word)
    (hl : left.runs input l) (hr : right.runs input r) :
    (left.pairOutput right).runs input (frameWord l r) :=
  Machine.runs_compose _ _ _ _ _ (Machine.runs_retainInput right hr)
    (Machine.runs_mapFrameContext left input r l hl)

noncomputable def Machine.concatOutput (left right : Machine) : Machine :=
  (left.pairOutput right).compose Machine.dropUnaryPrefix

theorem Machine.runs_concatOutput (left right : Machine) (input l r : Word)
    (hl : left.runs input l) (hr : right.runs input r) :
    (left.concatOutput right).runs input (l ++ r) := by
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput left right input l r hl hr)
    (Machine.runs_dropUnaryPrefix l.length (l ++ r))

end BoundedWeights
