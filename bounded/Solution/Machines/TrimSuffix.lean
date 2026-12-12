module

public import Solution.Machines.Framing

/-! Retain the part of a word before a suffix of a supplied length.

Adapted from `forest-augmentation/Solution/Slack/InputParsing.lean` at revision `ff10561`.
-/

public section
set_option autoImplicit false

namespace BoundedWeights

open Finset Function Turing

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

noncomputable def Machine.trimSuffix : Machine where
  tm := trimSuffixTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  bound := Polynomial.C 2 * Polynomial.X + Polynomial.C 3

/-- Remove a suffix of the length given by the first field. The operation
uses only its length, so the field may also contain the suffix itself. -/
theorem Machine.runs_trimSuffix (marker start suffix : Word) (hWidth : marker.length = suffix.length) :
    Machine.trimSuffix.runs (frameWord marker (start ++ suffix)) start := by
  let w := frameWord marker (start ++ suffix)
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
  · have hw := frameWord_length marker (start ++ suffix)
    change w.length = _ at hw
    simp only [Machine.trimSuffix, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change steps ≤ 2 * w.length + 3
    dsimp only [steps]
    simp only [List.length_append] at hw ⊢
    omega

end BoundedWeights
