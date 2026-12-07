module

public import Solution.Optimization.ExactLP.Machines.Reachability
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Machines.Reachability

/-! # Strided reads of encoded bit matrices -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset
open Function Turing

/-- Read the first row after `offset` skipped rows, then read one row
after every `gap` skipped rows. -/
private def stridedRows {α : Type*} (gap : ℕ) : ℕ → List α → List α
  | _, [] => []
  | 0, row :: rows => row :: stridedRows gap gap rows
  | offset + 1, _ :: rows => stridedRows gap offset rows

private def stridedRowWord (offset gap : ℕ) (rows : List Word) : Word :=
  List.replicate offset true ++ false :: (List.replicate gap true ++ false :: maskMatrixWord rows)

private inductive StrideStack
  | wire | wait | period | saved | output
  deriving DecidableEq

private instance : Fintype StrideStack where
  elems := {.wire, .wait, .period, .saved, .output}
  complete k := by cases k <;> simp

private inductive StridePhase
  | length (period : Bool) | next | row (keep : Bool) | loadWait | restorePeriod
  | clear (period : Bool) | print
  deriving DecidableEq

private instance : Fintype StridePhase where
  elems := {.length false, .length true, .next, .row false, .row true, .loadWait,
    .restorePeriod, .clear false, .clear true, .print}
  complete p := by cases p <;> simp

private abbrev StrideStmt := TM2.Stmt (fun _ : StrideStack => Bool) StridePhase (Option Bool)
private abbrev StrideCfg := TM2.Cfg (fun _ : StrideStack => Bool) StridePhase (Option Bool)

private def strideGoto (p : StridePhase) : StrideStmt := .goto fun _ => p
private def stridePop (k : StrideStack) (q : StrideStmt) : StrideStmt :=
  .pop k (fun _ b => b) q
private def strideBit (c : Option Bool) : Bool := c.getD false

private def strideProgram : StridePhase → StrideStmt
  | .length period => stridePop .wire (.branch Option.isSome
      (.branch strideBit
        (.push (if period then .period else .wait) (fun _ => true) (strideGoto (.length period)))
        (strideGoto (if period then .next else .length true))) .halt)
  | .next => .peek .wire (fun _ b => b) (.branch Option.isSome
      (stridePop .wait (.branch Option.isSome (strideGoto (.row false)) (strideGoto (.row true))))
      (strideGoto (.clear false)))
  | .row keep => stridePop .wire (.branch Option.isSome
      (.branch strideBit
        (stridePop .wire (.branch Option.isSome
          (if keep then .push .output (fun _ => true) (.push .output strideBit (strideGoto (.row true)))
           else strideGoto (.row false)) .halt))
        (if keep then .push .output (fun _ => false) (strideGoto .loadWait) else strideGoto .next)) .halt)
  | .loadWait => stridePop .period (.branch Option.isSome
      (.push .wait strideBit (.push .saved strideBit (strideGoto .loadWait))) (strideGoto .restorePeriod))
  | .restorePeriod => stridePop .saved (.branch Option.isSome
      (.push .period strideBit (strideGoto .restorePeriod)) (strideGoto .next))
  | .clear period => stridePop (if period then .period else .wait) (.branch Option.isSome
      (strideGoto (.clear period)) (strideGoto (if period then .print else .clear true)))
  | .print => stridePop .output (.branch Option.isSome (.push .wire strideBit (strideGoto .print)) .halt)

private abbrev strideTM : FinTM2 where
  K := StrideStack
  k₀ := .wire
  k₁ := .wire
  Γ := fun _ => Bool
  Λ := StridePhase
  main := .length false
  σ := Option Bool
  initialState := none
  m := strideProgram

private def strideStacks (wire wait period saved output : Word) : StrideStack → Word
  | .wire => wire
  | .wait => wait
  | .period => period
  | .saved => saved
  | .output => output

private theorem stride_set_wire (w t p s o v : Word) :
    update (strideStacks w t p s o) .wire v = strideStacks v t p s o := by funext k; cases k <;> rfl
private theorem stride_set_wait (w t p s o v : Word) :
    update (strideStacks w t p s o) .wait v = strideStacks w v p s o := by funext k; cases k <;> rfl
private theorem stride_set_period (w t p s o v : Word) :
    update (strideStacks w t p s o) .period v = strideStacks w t v s o := by funext k; cases k <;> rfl
private theorem stride_set_saved (w t p s o v : Word) :
    update (strideStacks w t p s o) .saved v = strideStacks w t p v o := by funext k; cases k <;> rfl
private theorem stride_set_output (w t p s o v : Word) :
    update (strideStacks w t p s o) .output v = strideStacks w t p s v := by funext k; cases k <;> rfl

private abbrev strideAt (phase : StridePhase) (cache : Option Bool) (w t p s o : Word) : StrideCfg :=
  ⟨some phase, cache, strideStacks w t p s o⟩

private abbrev strideRun : Option StrideCfg → Option StrideCfg :=
  fun cfg => cfg.bind strideTM.step

private theorem stride_run_after {a b c : StrideCfg} {steps : ℕ}
    (hab : strideTM.step a = some b) (hbc : strideRun^[steps] (some b) = some c) :
    strideRun^[steps + 1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change strideRun^[steps] (strideTM.step a) = some c
  rwa [hab]

private theorem stride_read_lengths (period : Bool) (count : ℕ) (w wait gap : Word) (cache : Option Bool) :
    strideRun^[count + 1]
      (some (strideAt (.length period) cache (List.replicate count true ++ false :: w) wait gap [] [])) =
      some (strideAt (if period then .next else .length true) (some false) w
        (if period then wait else List.replicate count true ++ wait)
        (if period then List.replicate count true ++ gap else gap) [] []) := by
  induction count generalizing wait gap cache with
  | zero =>
    cases period <;> change some (TM2.stepAux (strideProgram (.length _)) _ _) = _
    all_goals simp [strideProgram, stridePop, strideBit, strideGoto, TM2.stepAux, strideStacks, stride_set_wire]
  | succ n ih =>
    let r := List.replicate n true ++ false :: w
    have hs : strideTM.step (strideAt (.length period) cache (true :: r) wait gap [] []) =
        some (strideAt (.length period) (some true) r
          (if period then wait else true :: wait) (if period then true :: gap else gap) [] []) := by
      cases period <;> change some (TM2.stepAux (strideProgram (.length _)) _ _) = _
      all_goals simp [strideProgram, stridePop, strideBit, strideGoto, TM2.stepAux, strideStacks, stride_set_wire,
        stride_set_wait, stride_set_period]
    change strideRun^[n + 1 + 1] (some (strideAt (.length period) cache (true :: r) wait gap [] [])) = _
    apply stride_run_after hs
    cases period
    · simpa only [Bool.false_eq_true, ite_false, List.replicate_succ', List.append_assoc, List.singleton_append] using
        ih (true :: wait) gap (some true)
    · simpa only [ite_true, List.replicate_succ', List.append_assoc, List.singleton_append] using
        ih wait (true :: gap) (some true)

private theorem stride_next_row (count : ℕ) (w gap o : Word) (marker : Bool) (cache : Option Bool) :
    strideTM.step (strideAt .next cache (marker :: w) (List.replicate count true) gap [] o) =
      some (strideAt (.row (count = 0)) (if count = 0 then none else some true)
        (marker :: w) (List.replicate (count - 1) true) gap [] o) := by
  cases count <;> change some (TM2.stepAux (strideProgram .next) _ _) = _
  all_goals simp [strideProgram, stridePop, strideGoto, TM2.stepAux, strideStacks, stride_set_wait,
    List.replicate_succ]

private theorem stride_next_end (wait gap o : Word) (cache : Option Bool) :
    strideTM.step (strideAt .next cache [] wait gap [] o) =
      some (strideAt (.clear false) none [] wait gap [] o) := rfl

private theorem stride_row_runs (keep : Bool) (row w wait gap o : Word) (cache : Option Bool) :
    strideRun^[row.length + 1] (some (strideAt (.row keep) cache (maskRowWord row ++ w) wait gap [] o)) =
      some (strideAt (if keep then .loadWait else .next) (some false) w wait gap []
        (if keep then (maskRowWord row).reverse ++ o else o)) := by
  induction row generalizing o cache with
  | nil =>
    cases keep <;> change some (TM2.stepAux (strideProgram (.row _)) _ _) = _
    all_goals simp [strideProgram, stridePop, strideBit, strideGoto, TM2.stepAux, strideStacks, stride_set_wire,
      stride_set_output, maskRowWord]
  | cons b row ih =>
    let tail := maskRowWord row ++ w
    have hs : strideTM.step (strideAt (.row keep) cache (true :: b :: tail) wait gap [] o) =
        some (strideAt (.row keep) (some b) tail wait gap [] (if keep then b :: true :: o else o)) := by
      cases keep <;> change some (TM2.stepAux (strideProgram (.row _)) _ _) = _
      all_goals simp [strideProgram, stridePop, strideBit, strideGoto, TM2.stepAux, strideStacks, stride_set_wire,
        stride_set_output]
    change strideRun^[row.length + 1 + 1]
      (some (strideAt (.row keep) cache (true :: b :: tail) wait gap [] o)) = _
    apply stride_run_after hs
    cases keep
    · simpa only [Bool.false_eq_true, ite_false] using ih o (some b)
    · have hRow : maskRowWord (b :: row) = true :: b :: maskRowWord row := rfl
      simpa only [ite_true, hRow, tail, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] using
        ih (b :: true :: o) (some b)

private theorem stride_copy_period (bits w wait saved o : Word) (cache : Option Bool) :
    strideRun^[bits.length + 1] (some (strideAt .loadWait cache w wait bits saved o)) =
      some (strideAt .restorePeriod none w (bits.reverse ++ wait) [] (bits.reverse ++ saved) o) := by
  induction bits generalizing wait saved cache with
  | nil =>
    change some (TM2.stepAux (strideProgram .loadWait) _ _) = _
    simp [strideProgram, stridePop, strideGoto, TM2.stepAux, strideStacks, stride_set_period]
  | cons b bits ih =>
    have hs : strideTM.step (strideAt .loadWait cache w wait (b :: bits) saved o) =
        some (strideAt .loadWait (some b) w (b :: wait) bits (b :: saved) o) := by
      change some (TM2.stepAux (strideProgram .loadWait) _ _) = _
      simp [strideProgram, stridePop, strideBit, strideGoto, TM2.stepAux, strideStacks,
        stride_set_period, stride_set_wait, stride_set_saved]
    apply stride_run_after hs
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons] using ih (b :: wait) (b :: saved) (some b)

private theorem stride_restore_period (bits w wait gap o : Word) (cache : Option Bool) :
    strideRun^[bits.length + 1] (some (strideAt .restorePeriod cache w wait gap bits o)) =
      some (strideAt .next none w wait (bits.reverse ++ gap) [] o) := by
  induction bits generalizing gap cache with
  | nil =>
    change some (TM2.stepAux (strideProgram .restorePeriod) _ _) = _
    simp [strideProgram, stridePop, strideGoto, TM2.stepAux, strideStacks, stride_set_saved]
  | cons b bits ih =>
    have hs : strideTM.step (strideAt .restorePeriod cache w wait gap (b :: bits) o) =
        some (strideAt .restorePeriod (some b) w wait (b :: gap) bits o) := by
      change some (TM2.stepAux (strideProgram .restorePeriod) _ _) = _
      simp [strideProgram, stridePop, strideBit, strideGoto, TM2.stepAux, strideStacks, stride_set_saved,
        stride_set_period]
    apply stride_run_after hs
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons] using ih (b :: gap) (some b)

private theorem stride_reset_wait (gap : ℕ) (w o : Word) (cache : Option Bool) :
    strideRun^[2 * (gap + 1)]
      (some (strideAt .loadWait cache w [] (List.replicate gap true) [] o)) =
      some (strideAt .next none w (List.replicate gap true) (List.replicate gap true) [] o) := by
  have h₁ := stride_copy_period (List.replicate gap true) w [] [] o cache
  have h₂ := stride_restore_period (List.replicate gap true) w (List.replicate gap true) [] o none
  simp only [List.length_replicate, List.reverse_replicate, List.append_nil] at h₁ h₂
  rw [two_mul, Function.iterate_add_apply, h₁]
  exact h₂

private theorem stride_rows_run (gap count : ℕ) (rows : List Word) (o : Word) (cache : Option Bool) :
    ∃ steps remaining, steps ≤ (maskMatrixWord rows).length + rows.length * (2 * gap + 3) + 1 ∧
      remaining ≤ max count gap ∧
      strideRun^[steps] (some (strideAt .next cache (maskMatrixWord rows)
        (List.replicate count true) (List.replicate gap true) [] o)) =
        some (strideAt (.clear false) none [] (List.replicate remaining true) (List.replicate gap true) []
          ((maskMatrixWord (stridedRows gap count rows)).reverse ++ o)) := by
  induction rows generalizing count o cache with
  | nil =>
    exact ⟨1, count, by simp [maskMatrixWord], le_max_left _ _, stride_next_end _ _ _ _⟩
  | cons row rows ih =>
    let tail := maskMatrixWord rows
    let tagged := maskRowWord row
    have hInput : maskMatrixWord (row :: rows) = tagged ++ tail := rfl
    have hNonempty : ∃ marker rest, tagged ++ tail = marker :: rest := by
      cases row with
      | nil => exact ⟨false, tail, rfl⟩
      | cons b row => exact ⟨true, b :: (maskRowWord row ++ tail), rfl⟩
    obtain ⟨marker, rest, hWire⟩ := hNonempty
    have hNext := stride_next_row count rest (List.replicate gap true) o marker cache
    rw [← hWire] at hNext
    have hLen : (maskMatrixWord (row :: rows)).length = 2 * row.length + 1 + tail.length := by
      rw [hInput, List.length_append, mask_row_word_length]
    cases count with
    | zero =>
      let out := tagged.reverse ++ o
      obtain ⟨steps, remaining, hSteps, hWait, hRun⟩ := ih gap out none
      have hRow := stride_row_runs true row tail [] (List.replicate gap true) o none
      have hReset := stride_reset_wait gap tail out (some false)
      simp only [Nat.zero_sub, decide_true, ite_true, List.replicate_zero] at hNext
      simp only [ite_true] at hRow
      refine ⟨steps + 2 * (gap + 1) + (row.length + 1) + 1, remaining, ?_, ?_, ?_⟩
      · rw [hLen, List.length_cons, Nat.add_mul, Nat.one_mul]
        change steps ≤ tail.length + rows.length * (2 * gap + 3) + 1 at hSteps
        omega
      · simpa only [max_self, zero_max] using hWait
      · rw [hInput]
        apply stride_run_after hNext
        rw [Function.iterate_add_apply, hRow, Function.iterate_add_apply, hReset, hRun]
        change _ = some (strideAt (.clear false) none [] (List.replicate remaining true)
          (List.replicate gap true) [] ((tagged ++ maskMatrixWord (stridedRows gap gap rows)).reverse ++ o))
        rw [List.reverse_append, List.append_assoc]
    | succ count =>
      obtain ⟨steps, remaining, hSteps, hWait, hRun⟩ := ih count o (some false)
      have hRow := stride_row_runs false row tail (List.replicate count true) (List.replicate gap true) o (some true)
      simp only [Nat.succ_ne_zero, decide_false, ite_false, Nat.add_sub_cancel] at hNext
      simp only [Bool.false_eq_true, ite_false] at hRow
      refine ⟨steps + (row.length + 1) + 1, remaining, ?_, hWait.trans (max_le_max (Nat.le_succ _) le_rfl), ?_⟩
      · rw [hLen, List.length_cons, Nat.add_mul, Nat.one_mul]
        change steps ≤ tail.length + rows.length * (2 * gap + 3) + 1 at hSteps
        omega
      · rw [hInput]
        apply stride_run_after hNext
        rw [Function.iterate_add_apply, hRow]
        exact hRun

private theorem stride_clear_runs (period : Bool) (bits other o : Word) (cache : Option Bool) :
    strideRun^[bits.length + 1]
      (some (strideAt (.clear period) cache [] (if period then [] else bits) (if period then bits else other) [] o)) =
      some (strideAt (if period then .print else .clear true) none [] [] (if period then [] else other) [] o) := by
  induction bits generalizing cache with
  | nil =>
    cases period <;> change some (TM2.stepAux (strideProgram (.clear _)) _ _) = _
    all_goals simp [strideProgram, stridePop, strideGoto, TM2.stepAux, strideStacks, stride_set_period, stride_set_wait]
  | cons b bits ih =>
    have hs : strideTM.step
        (strideAt (.clear period) cache [] (if period then [] else b :: bits) (if period then b :: bits else other) [] o) =
        some (strideAt (.clear period) (some b) [] (if period then [] else bits) (if period then bits else other) [] o) := by
      cases period <;> change some (TM2.stepAux (strideProgram (.clear _)) _ _) = _
      all_goals simp [strideProgram, stridePop, strideGoto, TM2.stepAux, strideStacks, stride_set_period, stride_set_wait]
    exact stride_run_after hs (ih (some b))

private theorem stride_print_runs (w o : Word) (cache : Option Bool) :
    strideRun^[o.length + 1] (some (strideAt .print cache w [] [] [] o)) =
      some (haltList strideTM (o.reverse ++ w)) := by
  induction o generalizing w cache with
  | nil =>
    change some (TM2.stepAux (strideProgram .print) _ _) = _
    simp only [strideProgram, stridePop, TM2.stepAux, strideStacks, List.head?_nil, List.tail_nil,
      Option.isSome_none, Bool.cond_false, stride_set_output, List.reverse_nil, List.nil_append]
    have hs : (haltList strideTM w).stk = strideStacks w [] [] [] [] := by funext k; cases k <;> rfl
    exact congrArg (fun S => some (⟨none, none, S⟩ : StrideCfg)) hs.symm
  | cons b o ih =>
    have hs : strideTM.step (strideAt .print cache w [] [] [] (b :: o)) =
        some (strideAt .print (some b) (b :: w) [] [] [] o) := by
      change some (TM2.stepAux (strideProgram .print) _ _) = _
      simp [strideProgram, stridePop, strideBit, strideGoto, TM2.stepAux, strideStacks,
        stride_set_wire, stride_set_output]
    apply stride_run_after hs
    exact (ih (b :: w) (some b)).trans (by rw [List.reverse_cons, List.append_assoc, List.singleton_append]; rfl)

private theorem strided_mask_matrix_length (gap offset : ℕ) (rows : List Word) :
    (maskMatrixWord (stridedRows gap offset rows)).length ≤ (maskMatrixWord rows).length := by
  induction rows generalizing offset with
  | nil => exact le_rfl
  | cons row rows ih =>
    cases offset with
    | zero =>
      change (maskRowWord row ++ maskMatrixWord (stridedRows gap gap rows)).length ≤
        (maskRowWord row ++ maskMatrixWord rows).length
      simp only [List.length_append]
      exact Nat.add_le_add_left (ih gap) _
    | succ offset =>
      change (maskMatrixWord (stridedRows gap offset rows)).length ≤ (maskRowWord row ++ maskMatrixWord rows).length
      rw [List.length_append]
      exact (ih offset).trans (Nat.le_add_left _ _)

private noncomputable def stridedRowMachine : PolyMachine where
  tm := strideTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  timeBound := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 11 * Polynomial.X + Polynomial.C 6

/-- Select one residue class of the row indices of a tagged matrix. The
position of the first selected row and the intervening gap are unary. -/
private theorem strided_row_machine_computes (offset gap : ℕ) (rows : List Word) :
    stridedRowMachine.computes (stridedRowWord offset gap rows) (maskMatrixWord (stridedRows gap offset rows)) := by
  let input := stridedRowWord offset gap rows
  let output := maskMatrixWord (stridedRows gap offset rows)
  let body := maskMatrixWord rows
  obtain ⟨scan, remaining, hScan, hRemaining, hRun⟩ := stride_rows_run gap offset rows [] (some false)
  rw [List.append_nil] at hRun
  let steps := output.length + 1 + (gap + 1) + (remaining + 1) + scan + (gap + 1) + (offset + 1)
  refine ⟨⟨⟨steps, ?_⟩, ?_⟩⟩
  · have hInit : initList strideTM input = strideAt (.length false) none input [] [] [] [] := by
      have hs : (initList strideTM input).stk = strideStacks input [] [] [] [] := by funext k; cases k <;> rfl
      exact congrArg (fun S => (⟨some (.length false), none, S⟩ : StrideCfg)) hs
    have h₁ := stride_read_lengths false offset (List.replicate gap true ++ false :: body) [] [] none
    have h₂ := stride_read_lengths true gap body (List.replicate offset true) [] (some false)
    have h₃ := stride_clear_runs false (List.replicate remaining true) (List.replicate gap true) output.reverse none
    have h₄ := stride_clear_runs true (List.replicate gap true) [] output.reverse none
    have h₅ := stride_print_runs [] output.reverse none
    simp only [ite_true, Bool.false_eq_true, ite_false, List.length_replicate, List.append_nil] at h₁ h₂ h₃ h₄
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h₅
    change strideRun^[steps] (some (initList strideTM (input.map (Equiv.refl Bool).symm))) =
      some (haltList strideTM (output.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, steps, hInit]
    change strideRun^[_] (some (strideAt (.length false) none
      (List.replicate offset true ++ false :: (List.replicate gap true ++ false :: body)) [] [] [] [])) = _
    rw [Function.iterate_add_apply, h₁, Function.iterate_add_apply, h₂, Function.iterate_add_apply, hRun,
      Function.iterate_add_apply, h₃, Function.iterate_add_apply, h₄]
    exact h₅
  · have hIn : input.length = offset + gap + body.length + 2 := by
      simp only [input, stridedRowWord, List.length_append, List.length_replicate, List.length_cons, body]
      omega
    have hOut : output.length ≤ body.length := strided_mask_matrix_length gap offset rows
    have hCount : rows.length ≤ body.length := mask_matrix_row_count_le rows
    have hProduct : rows.length * (2 * gap + 3) ≤ 2 * input.length ^ 2 + 3 * input.length := by
      calc
        _ ≤ input.length * (2 * input.length + 3) := Nat.mul_le_mul (by omega) (by omega)
        _ = _ := by ring
    have hWait : remaining ≤ input.length := hRemaining.trans (max_le (by omega) (by omega))
    change scan ≤ body.length + rows.length * (2 * gap + 3) + 1 at hScan
    simp only [stridedRowMachine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]
    change steps ≤ 2 * input.length ^ 2 + 11 * input.length + 6
    dsimp only [steps]
    omega

private theorem strided_rows_skip_append {α : Type*} (gap count : ℕ) (skipped rows : List α) :
    stridedRows gap (skipped.length + count) (skipped ++ rows) = stridedRows gap count rows := by
  induction skipped with
  | nil => simp
  | cons head skipped ih =>
    rw [List.length_cons, List.cons_append, Nat.succ_add, stridedRows]
    exact ih

private theorem strided_rows_cartesian {α β γ : Type*} (sources : List α)
    (before : List β) (selected : β) (after : List β) (entry : α → β → γ) :
    stridedRows (before.length + after.length) before.length
      (sources.flatMap fun a => ((before ++ selected :: after).map (entry a))) = sources.map (entry · selected) := by
  induction sources with
  | nil => rfl
  | cons a sources ih =>
    let rest := sources.flatMap fun a => ((before ++ selected :: after).map (entry a))
    let gap := before.length + after.length
    change stridedRows gap before.length
      (((before ++ selected :: after).map (entry a)) ++ rest) = entry a selected :: sources.map (entry · selected)
    rw [List.map_append, List.map_cons, List.append_assoc]
    have hBefore := strided_rows_skip_append gap 0 (before.map (entry a)) (entry a selected :: (after.map (entry a) ++ rest))
    rw [List.length_map, Nat.add_zero] at hBefore
    rw [List.cons_append, hBefore, stridedRows]
    have hAfter := strided_rows_skip_append gap before.length (after.map (entry a)) rest
    rw [List.length_map, Nat.add_comm after.length before.length] at hAfter
    rw [hAfter, ih]

private theorem strided_rows_cartesian_at {α β γ : Type*} (sources : List α) (columns : List β)
    (i : ℕ) (hi : i < columns.length) (entry : α → β → γ) :
    stridedRows (columns.length - 1) i (sources.flatMap fun a => columns.map (entry a)) =
      sources.map (entry · columns[i]) := by
  let selected := columns[i]
  let before := columns.take i
  let after := columns.drop (i + 1)
  have hb : before.length = i := List.length_take_of_le hi.le
  have hs := List.take_append_drop i columns
  rw [List.drop_eq_getElem_cons hi] at hs
  change before ++ selected :: after = columns at hs
  have hg : columns.length - 1 = before.length + after.length := by
    have hl := congrArg List.length hs
    simp only [List.length_append, List.length_cons] at hl
    omega
  conv_lhs => rw [hg, ← hb, ← hs]
  exact strided_rows_cartesian _ before selected after _

end BoundedWeights.ExactLP
