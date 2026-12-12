module

public import Solution.Optimization.ExactLP.Machines.Composition
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Machines.Composition

/-! # Frame and word operations, and strided matrix access -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset
open Function Turing

private abbrev StripPrefixStmt := TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool)
private abbrev StripPrefixCfg := TM2.Cfg (fun _ : Unit => Bool) Unit (Option Bool)

private def stripPrefixStmt : StripPrefixStmt :=
  .pop () (fun _ b => b)
    (.branch (fun b => b.getD false) (.goto fun _ => ()) (.load (fun _ => none) .halt))

private abbrev stripPrefixTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m := fun _ => stripPrefixStmt

private abbrev stripPrefixAt (label : Option Unit) (cache : Option Bool) (w : Word) : StripPrefixCfg :=
  ⟨label, cache, fun _ => w⟩

private abbrev stripPrefixRun : Option StripPrefixCfg → Option StripPrefixCfg :=
  fun c => c.bind stripPrefixTM.step

private theorem strip_prefix_true (w : Word) (cache : Option Bool) :
    stripPrefixTM.step (stripPrefixAt (some ()) cache (true :: w)) =
      some (stripPrefixAt (some ()) (some true) w) := by
  change some (TM2.stepAux stripPrefixStmt cache (fun _ => true :: w)) = _
  simp only [stripPrefixStmt, TM2.stepAux, List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true,
    unit_stack_update]

private theorem strip_prefix_false (w : Word) (cache : Option Bool) :
    stripPrefixTM.step (stripPrefixAt (some ()) cache (false :: w)) =
      some (stripPrefixAt none none w) := by
  change some (TM2.stepAux stripPrefixStmt cache (fun _ => false :: w)) = _
  simp only [stripPrefixStmt, TM2.stepAux, List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false,
    unit_stack_update]

private theorem strip_prefix_runs (n : ℕ) (w : Word) (cache : Option Bool) :
    stripPrefixRun^[n + 1] (some (stripPrefixAt (some ()) cache (List.replicate n true ++ false :: w))) =
      some (stripPrefixAt none none w) := by
  induction n generalizing cache with
  | zero => exact strip_prefix_false w cache
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change stripPrefixRun^[n + 1]
      (stripPrefixTM.step (stripPrefixAt (some ()) cache (true :: (List.replicate n true ++ false :: w)))) = _
    rw [strip_prefix_true]
    exact ih (some true)

private noncomputable def stripPrefixMachine : PolyMachine where
  tm := stripPrefixTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  timeBound := Polynomial.X

/-- Removing the frame header leaves the context followed by the payload. -/
private theorem strip_prefix_machine_computes (context payload : Word) :
    stripPrefixMachine.computes (slackContextWord context payload) (context ++ payload) := by
  let w := slackContextWord context payload
  refine ⟨⟨⟨context.length + 1, ?_⟩, ?_⟩⟩
  · have hi : initList stripPrefixTM w = stripPrefixAt (some ()) none w := by
      have hs : (initList stripPrefixTM w).stk = fun _ => w := by funext u; cases u; rfl
      exact congrArg (fun S => (⟨some (), none, S⟩ : StripPrefixCfg)) hs
    have ho : haltList stripPrefixTM (context ++ payload) = stripPrefixAt none none (context ++ payload) := by
      have hs : (haltList stripPrefixTM (context ++ payload)).stk = fun _ => context ++ payload := by
        funext u
        cases u
        rfl
      exact congrArg (fun S => (⟨none, none, S⟩ : StripPrefixCfg)) hs
    change stripPrefixRun^[context.length + 1] (some (initList stripPrefixTM (w.map (Equiv.refl Bool).symm))) =
      some (haltList stripPrefixTM ((context ++ payload).map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, hi, ho]
    exact strip_prefix_runs context.length (context ++ payload) none
  · simp only [stripPrefixMachine, Polynomial.eval_X, slack_context_word_length]
    omega

private inductive CoverageFrameRegister
  | wire | count | target | matrix
  deriving DecidableEq

private instance : Fintype CoverageFrameRegister where
  elems := {.wire, .count, .target, .matrix}
  complete k := by cases k <;> simp

private inductive CoverageFramePhase
  | length (keep : Bool)
  | field (keep : Bool)
  | matrix
  | write (target : Bool)
  | writeCount
  deriving DecidableEq

private instance : Fintype CoverageFramePhase where
  elems := {.length true, .length false, .field true, .field false, .matrix, .write true, .write false, .writeCount}
  complete p := by
    cases p with
    | length b | field b | write b => cases b <;> simp
    | matrix | writeCount => simp

private abbrev CoverageFrameStmt := TM2.Stmt (fun _ : CoverageFrameRegister => Bool) CoverageFramePhase (Option Bool)
private abbrev CoverageFrameCfg := TM2.Cfg (fun _ : CoverageFrameRegister => Bool) CoverageFramePhase (Option Bool)

private def cfGoto (p : CoverageFramePhase) : CoverageFrameStmt := .goto fun _ => p
private def cfPop (k : CoverageFrameRegister) (q : CoverageFrameStmt) : CoverageFrameStmt := .pop k (fun _ b => b) q
private def cfBit (b : Option Bool) : Bool := b.getD false

private def coverageFrameProgram : CoverageFramePhase → CoverageFrameStmt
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

private abbrev coverageFrameTM : FinTM2 where
  K := CoverageFrameRegister
  k₀ := .wire
  k₁ := .wire
  Γ := fun _ => Bool
  Λ := CoverageFramePhase
  main := .length true
  σ := Option Bool
  initialState := none
  m := coverageFrameProgram

private def cfRegisters (wire count target matrix : Word) : CoverageFrameRegister → Word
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

private abbrev cfAt (phase : CoverageFramePhase) (cache : Option Bool) (w c t m : Word) : CoverageFrameCfg :=
  ⟨some phase, cache, cfRegisters w c t m⟩

private abbrev cfRun : Option CoverageFrameCfg → Option CoverageFrameCfg := fun c => c.bind coverageFrameTM.step

private theorem cf_run_after {a b c : CoverageFrameCfg} {n : ℕ}
    (hab : coverageFrameTM.step a = some b) (hbc : cfRun^[n] (some b) = some c) :
    cfRun^[n + 1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change cfRun^[n] (coverageFrameTM.step a) = some c
  rwa [hab]

private theorem cf_read_length_step (keep bit : Bool) (w c t : Word) (cache : Option Bool) :
    coverageFrameTM.step (cfAt (.length keep) cache (bit :: w) c t []) =
      some (if bit then cfAt (.length keep) (some true) w (true :: c) t []
        else cfAt (.field keep) (some false) w c t []) := by
  cases bit
  all_goals
    change some (TM2.stepAux (coverageFrameProgram (.length keep)) _ _) = _
    simp [coverageFrameProgram, cfPop, cfBit, cfGoto, TM2.stepAux, cfRegisters, cf_set_wire, cf_set_count]

private theorem cf_read_length_runs (keep : Bool) (n : ℕ) (w c t : Word) (cache : Option Bool) :
    cfRun^[n + 1] (some (cfAt (.length keep) cache (List.replicate n true ++ false :: w) c t [])) =
      some (cfAt (.field keep) (some false) w (List.replicate n true ++ c) t []) := by
  induction n generalizing c cache with
  | zero => exact cf_read_length_step keep false w c t cache
  | succ n ih =>
    apply cf_run_after (cf_read_length_step keep true (List.replicate n true ++ false :: w) c t cache)
    simpa only [ite_true, List.replicate_succ', List.append_assoc, List.singleton_append] using ih (true :: c) (some true)

private theorem cf_read_field_step (keep bit : Bool) (w c t : Word) (cache : Option Bool) :
    coverageFrameTM.step (cfAt (.field keep) cache (bit :: w) (true :: c) t []) =
      some (cfAt (.field keep) (some bit) w c (if keep then bit :: t else t) []) := by
  cases keep
  all_goals
    change some (TM2.stepAux (coverageFrameProgram (.field _)) _ _) = _
    simp [coverageFrameProgram, cfPop, cfBit, cfGoto, TM2.stepAux, cfRegisters, cf_set_wire, cf_set_count, cf_set_target]

private theorem cf_read_field_end (keep : Bool) (w t : Word) (cache : Option Bool) :
    coverageFrameTM.step (cfAt (.field keep) cache w [] t []) =
      some (cfAt (if keep then .length false else .matrix) none w [] t []) := by
  cases keep
  all_goals
    change some (TM2.stepAux (coverageFrameProgram (.field _)) _ _) = _
    simp [coverageFrameProgram, cfPop, cfGoto, TM2.stepAux, cfRegisters, cf_set_count]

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
    coverageFrameTM.step (cfAt .matrix cache (bit :: w) c t m) =
      some (cfAt .matrix (some bit) w (true :: c) t (bit :: m)) := by
  change some (TM2.stepAux (coverageFrameProgram .matrix) _ _) = _
  simp [coverageFrameProgram, cfPop, cfBit, cfGoto, TM2.stepAux, cfRegisters, cf_set_wire, cf_set_count, cf_set_matrix]

private theorem cf_read_matrix_end (c t m : Word) (cache : Option Bool) :
    coverageFrameTM.step (cfAt .matrix cache [] c t m) = some (cfAt (.write true) none [] c t m) := by
  change some (TM2.stepAux (coverageFrameProgram .matrix) _ _) = _
  simp [coverageFrameProgram, cfPop, cfGoto, TM2.stepAux, cfRegisters, cf_set_wire]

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

private abbrev cfWriteAt (target : Bool) (cache : Option Bool) (w c todo other : Word) : CoverageFrameCfg :=
  cfAt (.write target) cache w c (if target then todo else other) (if target then other else todo)

private theorem cf_write_step (target bit : Bool) (w c todo other : Word) (cache : Option Bool) :
    coverageFrameTM.step (cfWriteAt target cache w c (bit :: todo) other) =
      some (cfWriteAt target (some bit) (bit :: w) c todo other) := by
  cases target
  all_goals
    change some (TM2.stepAux (coverageFrameProgram (.write _)) _ _) = _
    simp [coverageFrameProgram, cfPop, cfBit, cfGoto, TM2.stepAux, cfRegisters, cf_set_wire, cf_set_target, cf_set_matrix]

private theorem cf_write_end (target : Bool) (w c other : Word) (cache : Option Bool) :
    coverageFrameTM.step (cfWriteAt target cache w c [] other) =
      some (if target then cfAt (.write false) none w c [] other
        else cfAt .writeCount none (false :: w) c other []) := by
  cases target
  all_goals
    change some (TM2.stepAux (coverageFrameProgram (.write _)) _ _) = _
    simp [coverageFrameProgram, cfPop, cfGoto, TM2.stepAux, cfRegisters, cf_set_wire, cf_set_target, cf_set_matrix]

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
      some (haltList coverageFrameTM (ticks.reverse ++ w)) := by
  induction ticks generalizing w cache with
  | nil =>
    change some (TM2.stepAux (coverageFrameProgram .writeCount) _ _) = _
    simp only [coverageFrameProgram, cfPop, TM2.stepAux, cfRegisters, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, cf_set_count, List.reverse_nil, List.nil_append]
    have hs : (haltList coverageFrameTM w).stk = cfRegisters w [] [] [] := by funext k; cases k <;> rfl
    exact congrArg (fun S => some (⟨none, none, S⟩ : CoverageFrameCfg)) hs.symm
  | cons bit ticks ih =>
    have h : coverageFrameTM.step (cfAt .writeCount cache w (bit :: ticks) [] []) =
        some (cfAt .writeCount (some bit) (bit :: w) ticks [] []) := by
      change some (TM2.stepAux (coverageFrameProgram .writeCount) _ _) = _
      simp [coverageFrameProgram, cfPop, cfBit, cfGoto, TM2.stepAux, cfRegisters, cf_set_count, cf_set_wire]
    apply cf_run_after h
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (bit :: w) (some bit)

private noncomputable def coverageFrameMachine : PolyMachine where
  tm := coverageFrameTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  timeBound := Polynomial.C 3 * Polynomial.X + Polynomial.C 2

/-- Move the tagged matrix to the context field, preserving the target
mask and discarding the opaque potential. -/
private theorem coverage_frame_machine_computes (target potential matrix : Word) :
    coverageFrameMachine.computes (slackContextWord target (slackContextWord potential matrix))
      (slackContextWord matrix target) := by
  let w := slackContextWord target (slackContextWord potential matrix)
  let out := slackContextWord matrix target
  let ticks := List.replicate matrix.length true
  let rest := slackContextWord potential matrix
  let steps := matrix.length + 1 + (matrix.length + 1) + (target.length + 1) + (matrix.length + 1) +
    (potential.length + 1) + (potential.length + 1) + (target.length + 1) + (target.length + 1)
  refine ⟨⟨⟨steps, ?_⟩, ?_⟩⟩
  · have hi : initList coverageFrameTM w = cfAt (.length true) none w [] [] [] := by
      have hs : (initList coverageFrameTM w).stk = cfRegisters w [] [] [] := by funext k; cases k <;> rfl
      exact congrArg (fun S => (⟨some (.length true), none, S⟩ : CoverageFrameCfg)) hs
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
    change cfRun^[steps] (some (initList coverageFrameTM (w.map (Equiv.refl Bool).symm))) =
      some (haltList coverageFrameTM (out.map (Equiv.refl Bool).symm))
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
      simp only [w, slack_context_word_length]
    simp only [coverageFrameMachine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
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

private noncomputable def frameTailMachine (erase : Bool) : PolyMachine where
  tm := frameTailTM erase
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  timeBound := Polynomial.X + Polynomial.C 1

private theorem erase_frame_tail_computes (w : Word) : (frameTailMachine true).computes w [] := by
  refine ⟨⟨⟨w.length + 1, ?_⟩, ?_⟩⟩
  · change (ftRun true)^[w.length + 1] (some (initList (frameTailTM true) (w.map (Equiv.refl Bool).symm))) =
      some (haltList (frameTailTM true) ([].map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, ft_init, ft_halt]
    exact ft_erase_runs w none
  · simp only [frameTailMachine, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact le_rfl

private theorem prepend_empty_frame_computes (w : Word) : (frameTailMachine false).computes w (false :: w) := by
  refine ⟨⟨⟨1, ?_⟩, ?_⟩⟩
  · change (ftRun false)^[1] (some (initList (frameTailTM false) (w.map (Equiv.refl Bool).symm))) =
      some (haltList (frameTailTM false) ((false :: w).map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, ft_init, ft_halt]
    change some (TM2.stepAux (frameTailProgram false) none (fun _ => w)) = _
    simp [frameTailProgram, TM2.stepAux, unit_stack_update]
    rfl
  · simp only [frameTailMachine, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega

private noncomputable def keepFrameContextMachine : PolyMachine :=
  composePolyMachines (framePolyMachine (frameTailMachine true) true) stripPrefixMachine

private theorem keep_frame_context_machine_computes (context payload : Word) :
    keepFrameContextMachine.computes (slackContextWord context payload) context := by
  have h := frame_machine_maps_payload (frameTailMachine true) context payload [] (erase_frame_tail_computes payload)
  have ht := strip_prefix_machine_computes context []
  rw [List.append_nil] at ht
  exact compose_poly_machines_computes _ _ _ _ _ h ht

private noncomputable def swapFrameMachine : PolyMachine :=
  composePolyMachines (framePolyMachine (frameTailMachine false) true) coverageFrameMachine

private theorem swap_frame_machine_computes (context payload : Word) :
    swapFrameMachine.computes (slackContextWord context payload) (slackContextWord payload context) := by
  have h := frame_machine_maps_payload (frameTailMachine false) context payload (false :: payload)
    (prepend_empty_frame_computes payload)
  exact compose_poly_machines_computes _ _ _ _ _ h (coverage_frame_machine_computes context [] payload)

private noncomputable def takeFramePayloadMachine : PolyMachine :=
  composePolyMachines swapFrameMachine keepFrameContextMachine

private theorem take_frame_payload_computes (context payload : Word) :
    takeFramePayloadMachine.computes (slackContextWord context payload) payload :=
  compose_poly_machines_computes _ _ _ _ _ (swap_frame_machine_computes context payload)
    (keep_frame_context_machine_computes payload context)

private noncomputable def mapFrameContextMachine (m : PolyMachine) : PolyMachine :=
  composePolyMachines (composePolyMachines swapFrameMachine (framePolyMachine m true)) swapFrameMachine

private theorem map_frame_context_computes (m : PolyMachine) (context payload output : Word)
    (h : m.computes context output) :
    (mapFrameContextMachine m).computes (slackContextWord context payload) (slackContextWord output payload) :=
  compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (swap_frame_machine_computes context payload)
      (frame_machine_maps_payload m payload context output h))
    (swap_frame_machine_computes payload output)

private noncomputable def pairOutputMachine (left right : PolyMachine) : PolyMachine :=
  composePolyMachines (framePolyMachine right false) (mapFrameContextMachine left)

/-- Run two machines on the same input and retain both outputs in a frame. -/
private theorem pair_output_machine_computes (left right : PolyMachine) (input l r : Word)
    (hl : left.computes input l) (hr : right.computes input r) :
    (pairOutputMachine left right).computes input (slackContextWord l r) :=
  compose_poly_machines_computes _ _ _ _ _ (frame_machine_retains_input right input r hr)
    (map_frame_context_computes left input r l hl)

private noncomputable def batchEntryMachine : PolyMachine :=
  framePolyMachine (frameTailMachine true) false

private theorem batch_entry_machine_computes (w : Word) : batchEntryMachine.computes w (batchEntryWord w) := by
  simpa only [batchEntryMachine, slackContextWord, batchEntryWord, List.append_nil] using
    frame_machine_retains_input _ w [] (erase_frame_tail_computes w)

private inductive MapWordStack
  | wire | buffer
  deriving DecidableEq

private instance : Fintype MapWordStack where
  elems := {.wire, .buffer}
  complete k := by cases k <;> simp

private inductive MapWordPhase
  | read | print
  deriving DecidableEq

private instance : Fintype MapWordPhase where
  elems := {.read, .print}
  complete p := by cases p <;> simp

private abbrev MapWordStmt := TM2.Stmt (fun _ : MapWordStack => Bool) MapWordPhase (Option Bool)
private abbrev MapWordCfg := TM2.Cfg (fun _ : MapWordStack => Bool) MapWordPhase (Option Bool)

private def mwPushChunk : Word → MapWordStmt → MapWordStmt
  | [], next => next
  | b :: bs, next => .push .buffer (fun _ => b) (mwPushChunk bs next)

private def mapWordProgram (chunk : Bool → Word) (tail : Word) : MapWordPhase → MapWordStmt
  | .read => .pop .wire (fun _ bit => bit) (.branch Option.isSome
      (.branch (·.getD false) (mwPushChunk (chunk true) (.goto fun _ => .read))
        (mwPushChunk (chunk false) (.goto fun _ => .read)))
      (mwPushChunk tail (.goto fun _ => .print)))
  | .print => .pop .buffer (fun _ bit => bit) (.branch Option.isSome
      (.push .wire (·.getD false) (.goto fun _ => .print)) .halt)

private abbrev mapWordTM (chunk : Bool → Word) (tail : Word) : FinTM2 where
  K := MapWordStack
  k₀ := .wire
  k₁ := .wire
  Γ := fun _ => Bool
  Λ := MapWordPhase
  main := .read
  σ := Option Bool
  initialState := none
  m := mapWordProgram chunk tail

private def mwStacks (wire buffer : Word) : MapWordStack → Word
  | .wire => wire
  | .buffer => buffer

private theorem mw_set_wire (w s b : Word) : update (mwStacks w s) .wire b = mwStacks b s := by
  funext k
  cases k <;> rfl

private theorem mw_set_buffer (w s b : Word) : update (mwStacks w s) .buffer b = mwStacks w b := by
  funext k
  cases k <;> rfl

private abbrev mwAt (phase : MapWordPhase) (cache : Option Bool) (wire buffer : Word) : MapWordCfg :=
  ⟨some phase, cache, mwStacks wire buffer⟩

private abbrev mwRun (chunk : Bool → Word) (tail : Word) : Option MapWordCfg → Option MapWordCfg :=
  fun cfg => cfg.bind (mapWordTM chunk tail).step

private theorem mw_push_chunk (bits : Word) (next : MapWordStmt)
    (cache : Option Bool) (w buffer : Word) :
    TM2.stepAux (mwPushChunk bits next) cache (mwStacks w buffer) =
      TM2.stepAux next cache (mwStacks w (bits.reverse ++ buffer)) := by
  induction bits generalizing buffer with
  | nil => rfl
  | cons b bs ih =>
    simp only [mwPushChunk, TM2.stepAux, mwStacks, mw_set_buffer, List.reverse_cons,
      List.append_assoc, List.singleton_append]
    exact ih (b :: buffer)

private theorem mw_read_runs (chunk : Bool → Word) (tail w buffer : Word) (cache : Option Bool) :
    (mwRun chunk tail)^[w.length + 1] (some (mwAt .read cache w buffer)) =
      some (mwAt .print none [] ((w.flatMap chunk ++ tail).reverse ++ buffer)) := by
  induction w generalizing buffer cache with
  | nil =>
    change some (TM2.stepAux (mapWordProgram chunk tail .read) cache (mwStacks [] buffer)) = _
    simp only [mapWordProgram, TM2.stepAux, mwStacks, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, mw_set_wire, mw_push_chunk, List.flatMap_nil, List.nil_append]
  | cons b w ih =>
    have hs : (mapWordTM chunk tail).step (mwAt .read cache (b :: w) buffer) =
        some (mwAt .read (some b) w ((chunk b).reverse ++ buffer)) := by
      cases b <;> change some (TM2.stepAux (mapWordProgram chunk tail .read) _ _) = _
      all_goals
        simp only [mapWordProgram, TM2.stepAux, mwStacks, List.head?_cons, List.tail_cons, Option.isSome_some,
          Option.getD_some, Bool.cond_true, Bool.cond_false, mw_set_wire, mw_push_chunk]
    change (mwRun chunk tail)^[w.length + 1 + 1] (some (mwAt .read cache (b :: w) buffer)) = _
    rw [Function.iterate_succ_apply]
    change (mwRun chunk tail)^[w.length + 1] ((mapWordTM chunk tail).step _) = _
    rw [hs, List.flatMap_cons, List.append_assoc, List.reverse_append, List.append_assoc]
    exact ih ((chunk b).reverse ++ buffer) (some b)

private theorem mw_print_runs (chunk : Bool → Word) (tail w buffer : Word) (cache : Option Bool) :
    (mwRun chunk tail)^[buffer.length + 1] (some (mwAt .print cache w buffer)) =
      some (haltList (mapWordTM chunk tail) (buffer.reverse ++ w)) := by
  induction buffer generalizing w cache with
  | nil =>
    change some (TM2.stepAux (mapWordProgram chunk tail .print) cache (mwStacks w [])) = _
    simp only [mapWordProgram, TM2.stepAux, mwStacks, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, mw_set_buffer, List.reverse_nil, List.nil_append]
    have hs : (haltList (mapWordTM chunk tail) w).stk = mwStacks w [] := by funext k; cases k <;> rfl
    exact congrArg (fun S => some (⟨none, none, S⟩ : MapWordCfg)) hs.symm
  | cons b buffer ih =>
    have hs : (mapWordTM chunk tail).step (mwAt .print cache w (b :: buffer)) =
        some (mwAt .print (some b) (b :: w) buffer) := by
      change some (TM2.stepAux (mapWordProgram chunk tail .print) _ _) = _
      simp [mapWordProgram, TM2.stepAux, mwStacks, mw_set_wire, mw_set_buffer]
    change (mwRun chunk tail)^[buffer.length + 1 + 1] (some (mwAt .print cache w (b :: buffer))) = _
    rw [Function.iterate_succ_apply]
    change (mwRun chunk tail)^[buffer.length + 1] ((mapWordTM chunk tail).step _) = _
    rw [hs, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (b :: w) (some b)

private noncomputable def mapWordMachine (chunk : Bool → Word) (tail : Word) : PolyMachine where
  tm := mapWordTM chunk tail
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  timeBound := Polynomial.C (max (chunk false).length (chunk true).length + 1) * Polynomial.X +
    Polynomial.C (tail.length + 2)

/-- Encode each bit with a fixed word and append a fixed trailer. -/
private theorem map_word_machine_computes (chunk : Bool → Word) (tail w : Word) :
    (mapWordMachine chunk tail).computes w (w.flatMap chunk ++ tail) := by
  let out := w.flatMap chunk ++ tail
  refine ⟨⟨⟨out.length + 1 + (w.length + 1), ?_⟩, ?_⟩⟩
  · have hi : initList (mapWordTM chunk tail) w = mwAt .read none w [] := by
      have hs : (initList (mapWordTM chunk tail) w).stk = mwStacks w [] := by funext k; cases k <;> rfl
      exact congrArg (fun S => (⟨some .read, none, S⟩ : MapWordCfg)) hs
    have hRead := mw_read_runs chunk tail w [] none
    change (mwRun chunk tail)^[out.length + 1 + (w.length + 1)]
      (some (initList (mapWordTM chunk tail) (w.map (Equiv.refl Bool).symm))) =
      some (haltList (mapWordTM chunk tail) (out.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, hi]
    rw [show (w.flatMap chunk ++ tail).reverse ++ [] = out.reverse by simp [out]] at hRead
    rw [Function.iterate_add_apply, hRead]
    simpa only [List.length_reverse, List.reverse_reverse, List.append_nil] using
      mw_print_runs chunk tail [] out.reverse none
  · have hLen := list_flat_map_length_bound w chunk (max (chunk false).length (chunk true).length)
      (fun bit _ => by cases bit; exacts [le_max_left _ _, le_max_right _ _])
    simp only [mapWordMachine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, out, List.length_append, Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_comm w.length] at hLen
    omega

private abbrev DropHeadStmt := TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool)

private def dropHeadStmt : DropHeadStmt :=
  .pop () (fun _ _ => none) .halt

private abbrev dropHeadTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m := fun _ => dropHeadStmt

private noncomputable def dropHeadMachine : PolyMachine where
  tm := dropHeadTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  timeBound := Polynomial.C 1

private theorem drop_head_machine_computes (w : Word) : dropHeadMachine.computes w w.tail := by
  refine ⟨⟨⟨1, ?_⟩, ?_⟩⟩
  · have hi : (initList dropHeadTM w).stk = fun _ => w := by funext k; cases k; rfl
    have ho : (haltList dropHeadTM w.tail).stk = fun _ => w.tail := by funext k; cases k; rfl
    change ((fun c : Option dropHeadTM.Cfg => c.bind dropHeadTM.step)^[1])
      (some (initList dropHeadTM (w.map (Equiv.refl Bool).symm))) =
      some (haltList dropHeadTM (w.tail.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, Function.iterate_one, Option.bind_some]
    change some (TM2.stepAux dropHeadStmt none (initList dropHeadTM w).stk) = _
    rw [hi]
    simp only [dropHeadStmt, TM2.stepAux, unit_stack_update]
    exact congrArg (fun stk => some (⟨none, none, stk⟩ : dropHeadTM.Cfg)) ho.symm
  · simp [dropHeadMachine]

private noncomputable def addWordPrefixMachine (pre : Word) : PolyMachine :=
  composePolyMachines (framePolyMachine (mapWordMachine (fun _ => []) pre) false)
    (composePolyMachines swapFrameMachine stripPrefixMachine)

private theorem add_word_prefix_machine_computes (pre body : Word) :
    (addWordPrefixMachine pre).computes body (pre ++ body) := by
  have hEmpty (w : Word) : w.flatMap (fun _ => ([] : Word)) = [] := by
    induction w with
    | nil => rfl
    | cons b w ih => exact ih
  have h := map_word_machine_computes (fun _ => []) pre body
  rw [hEmpty, List.nil_append] at h
  exact compose_poly_machines_computes _ _ _ _ _ (frame_machine_retains_input _ body pre h)
    (compose_poly_machines_computes _ _ _ _ _ (swap_frame_machine_computes body pre)
      (strip_prefix_machine_computes pre body))

end BoundedWeights.ExactLP
