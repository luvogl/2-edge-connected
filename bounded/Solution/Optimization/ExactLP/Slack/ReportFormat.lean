module

public import Solution.Optimization.ExactLP.Slack.ShorePruning
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Slack.ShorePruning

/-! # Report encoding, normalization, and parsing -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset
open Function Turing

private def retainedReportInput (potential : Word) (rows : List Word) (flags count : Word) : Word :=
  wordBatch [potential, maskMatrixWord rows, flags] ++ count

private inductive RetainedReportRegister
  | wire | ticks | scratch | rows | front
  deriving DecidableEq

private instance : Fintype RetainedReportRegister where
  elems := {.wire, .ticks, .scratch, .rows, .front}
  complete k := by cases k <;> simp

private inductive RetainedReportField
  | potential | matrix | flags
  deriving DecidableEq

private inductive RetainedReportPhase
  | length (field : RetainedReportField)
  | takePotential | takeMatrix | restoreMatrix | nextFlag | row | readCount | writeRows | writePrefix
  deriving DecidableEq

private instance : Fintype RetainedReportPhase where
  elems := {.length .potential, .length .matrix, .length .flags, .takePotential, .takeMatrix, .restoreMatrix,
    .nextFlag, .row, .readCount, .writeRows, .writePrefix}
  complete p := by cases p with
    | length field => cases field <;> simp
    | _ => simp

private abbrev RetainedReportMemory := Option Bool × Bool
private abbrev RetainedReportStmt :=
  TM2.Stmt (fun _ : RetainedReportRegister => Bool) RetainedReportPhase RetainedReportMemory
private abbrev RetainedReportCfg :=
  TM2.Cfg (fun _ : RetainedReportRegister => Bool) RetainedReportPhase RetainedReportMemory

private def reportGoto (phase : RetainedReportPhase) : RetainedReportStmt := .goto fun _ => phase

private def reportPop (register : RetainedReportRegister) (next : RetainedReportStmt) : RetainedReportStmt :=
  .pop register (fun memory bit => (bit, memory.2)) next

private def reportBit (memory : RetainedReportMemory) : Bool := memory.1.getD false

private def reportHasBit (memory : RetainedReportMemory) : Bool := memory.1.isSome

private def reportMove (src dst : RetainedReportRegister) (again : RetainedReportPhase)
    (finish : RetainedReportStmt) : RetainedReportStmt :=
  reportPop src (.branch reportHasBit (.push dst reportBit (reportGoto again)) finish)

private def reportLengthNext : RetainedReportField → RetainedReportPhase
  | .potential => .takePotential
  | .matrix => .takeMatrix
  | .flags => .nextFlag

private def reportTakeRecord (dst : RetainedReportRegister) (again next : RetainedReportPhase) :
    RetainedReportStmt :=
  reportPop .ticks (.branch reportHasBit (reportMove .wire dst again .halt) (reportGoto next))

/-- The matrix rows and flags are scanned in order. Only a row whose flag
is true contributes bits, and the initial potential and final count are
copied verbatim to the beginning of the output. -/
private def retainedReportProgram : RetainedReportPhase → RetainedReportStmt
  | .length field =>
    reportPop .wire (.branch reportHasBit
      (.branch reportBit (.push .ticks (fun _ => true) (reportGoto (.length field)))
        (reportGoto (reportLengthNext field)))
      .halt)
  | .takePotential => reportTakeRecord .front .takePotential (.length .matrix)
  | .takeMatrix => reportTakeRecord .scratch .takeMatrix .restoreMatrix
  | .restoreMatrix => reportMove .scratch .rows .restoreMatrix (reportGoto (.length .flags))
  | .nextFlag =>
    reportPop .ticks (.branch reportHasBit
      (.pop .wire (fun _ flag => (flag, flag.getD false))
        (.branch reportHasBit (reportGoto .row) .halt))
      (reportGoto .readCount))
  | .row =>
    reportPop .rows (.branch reportHasBit
      (.branch reportBit
        (reportPop .rows (.branch reportHasBit
          (.branch Prod.snd (.push .scratch reportBit (reportGoto .row)) (reportGoto .row)) .halt))
        (.load (fun v => (v.1, false)) (reportGoto .nextFlag)))
      .halt)
  | .readCount => reportMove .wire .front .readCount (reportGoto .writeRows)
  | .writeRows => reportMove .scratch .wire .writeRows (reportGoto .writePrefix)
  | .writePrefix => reportMove .front .wire .writePrefix .halt

private abbrev retainedReportTM : FinTM2 where
  K := RetainedReportRegister
  k₀ := .wire
  k₁ := .wire
  Γ := fun _ => Bool
  Λ := RetainedReportPhase
  main := .length .potential
  σ := RetainedReportMemory
  initialState := (none, false)
  m := retainedReportProgram

private def reportRegisters (wire ticks scratch rows front : Word) : RetainedReportRegister → Word
  | .wire => wire
  | .ticks => ticks
  | .scratch => scratch
  | .rows => rows
  | .front => front

private theorem report_set_wire (w n s r p v : Word) :
    update (reportRegisters w n s r p) .wire v = reportRegisters v n s r p := by
  funext k
  cases k <;> rfl

private theorem report_set_ticks (w n s r p v : Word) :
    update (reportRegisters w n s r p) .ticks v = reportRegisters w v s r p := by
  funext k
  cases k <;> rfl

private theorem report_set_scratch (w n s r p v : Word) :
    update (reportRegisters w n s r p) .scratch v = reportRegisters w n v r p := by
  funext k
  cases k <;> rfl

private theorem report_set_rows (w n s r p v : Word) :
    update (reportRegisters w n s r p) .rows v = reportRegisters w n s v p := by
  funext k
  cases k <;> rfl

private theorem report_set_prefix (w n s r p v : Word) :
    update (reportRegisters w n s r p) .front v = reportRegisters w n s r v := by
  funext k
  cases k <;> rfl

private abbrev reportAt (phase : RetainedReportPhase) (cache : Option Bool) (keep : Bool)
    (wire ticks scratch rows front : Word) : RetainedReportCfg :=
  ⟨some phase, (cache, keep), reportRegisters wire ticks scratch rows front⟩

private abbrev reportRun : Option RetainedReportCfg → Option RetainedReportCfg :=
  fun c => c.bind retainedReportTM.step

private theorem report_run_after {a b c : RetainedReportCfg} {n : ℕ}
    (hab : retainedReportTM.step a = some b) (hbc : reportRun^[n] (some b) = some c) :
    reportRun^[n + 1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change reportRun^[n] (retainedReportTM.step a) = some c
  rwa [hab]

private theorem report_length_more (field : RetainedReportField) (w n scratch rows front : Word)
    (cache : Option Bool) :
    retainedReportTM.step (reportAt (.length field) cache false (true :: w) n scratch rows front) =
      some (reportAt (.length field) (some true) false w (true :: n) scratch rows front) := by
  change some (TM2.stepAux (retainedReportProgram (.length field)) _ _) = _
  simp only [retainedReportProgram, reportPop, TM2.stepAux, reportRegisters, List.head?_cons, List.tail_cons,
    reportHasBit, Option.isSome_some, Bool.cond_true, reportBit, Option.getD_some, reportGoto,
    report_set_wire, report_set_ticks]

private theorem report_length_done (field : RetainedReportField) (w n scratch rows front : Word)
    (cache : Option Bool) :
    retainedReportTM.step (reportAt (.length field) cache false (false :: w) n scratch rows front) =
      some (reportAt (reportLengthNext field) (some false) false w n scratch rows front) := by
  change some (TM2.stepAux (retainedReportProgram (.length field)) _ _) = _
  simp only [retainedReportProgram, reportPop, TM2.stepAux, reportRegisters, List.head?_cons, List.tail_cons,
    reportHasBit, Option.isSome_some, Bool.cond_true, Bool.cond_false, reportBit, Option.getD_some,
    reportGoto, report_set_wire]

private theorem report_length_runs (field : RetainedReportField) (k : ℕ)
    (w n scratch rows front : Word) (cache : Option Bool) :
    reportRun^[k + 1]
      (some (reportAt (.length field) cache false (List.replicate k true ++ false :: w) n scratch rows front)) =
      some (reportAt (reportLengthNext field) (some false) false w (List.replicate k true ++ n) scratch rows front) := by
  induction k generalizing n cache with
  | zero => exact report_length_done field w n scratch rows front cache
  | succ k ih =>
    apply report_run_after (report_length_more field _ n scratch rows front cache)
    simpa only [List.replicate_succ', List.append_eq_has_append, List.append_assoc, List.singleton_append]
      using ih (true :: n) (some true)

private theorem report_take_potential_bit (b : Bool) (w n front : Word) (cache : Option Bool) :
    retainedReportTM.step (reportAt .takePotential cache false (b :: w) (true :: n) [] [] front) =
      some (reportAt .takePotential (some b) false w n [] [] (b :: front)) := by
  change some (TM2.stepAux (retainedReportProgram .takePotential) _ _) = _
  simp only [retainedReportProgram, reportTakeRecord, reportMove, reportPop, TM2.stepAux, reportRegisters,
    List.head?_cons, List.tail_cons, reportHasBit, Option.isSome_some, Bool.cond_true, reportBit, Option.getD_some,
    reportGoto, report_set_ticks, report_set_wire, report_set_prefix]

private theorem report_take_potential_done (w front : Word) (cache : Option Bool) :
    retainedReportTM.step (reportAt .takePotential cache false w [] [] [] front) =
      some (reportAt (.length .matrix) none false w [] [] [] front) := by
  change some (TM2.stepAux (retainedReportProgram .takePotential) _ _) = _
  simp only [retainedReportProgram, reportTakeRecord, reportPop, TM2.stepAux, reportRegisters, List.head?_nil,
    List.tail_nil, reportHasBit, Option.isSome_none, Bool.cond_false, reportGoto, report_set_ticks]

private theorem report_take_potential_runs (potential w front : Word) (cache : Option Bool) :
    reportRun^[potential.length + 1] (some (reportAt .takePotential cache false (potential ++ w)
      (List.replicate potential.length true) [] [] front)) =
      some (reportAt (.length .matrix) none false w [] [] [] (potential.reverse ++ front)) := by
  induction potential generalizing cache front with
  | nil => exact report_take_potential_done w front cache
  | cons b potential ih =>
    apply report_run_after (report_take_potential_bit b _ _ front cache)
    simpa only [List.reverse_cons, List.length_cons, List.append_eq_has_append, List.append_assoc, List.singleton_append]
      using ih (b :: front) (some b)

private theorem report_take_matrix_bit (b : Bool) (w n scratch front : Word) (cache : Option Bool) :
    retainedReportTM.step (reportAt .takeMatrix cache false (b :: w) (true :: n) scratch [] front) =
      some (reportAt .takeMatrix (some b) false w n (b :: scratch) [] front) := by
  change some (TM2.stepAux (retainedReportProgram .takeMatrix) _ _) = _
  simp only [retainedReportProgram, reportTakeRecord, reportMove, reportPop, TM2.stepAux, reportRegisters,
    List.head?_cons, List.tail_cons, reportHasBit, Option.isSome_some, Bool.cond_true, reportBit, Option.getD_some,
    reportGoto, report_set_ticks, report_set_wire, report_set_scratch]

private theorem report_take_matrix_done (w scratch front : Word) (cache : Option Bool) :
    retainedReportTM.step (reportAt .takeMatrix cache false w [] scratch [] front) =
      some (reportAt .restoreMatrix none false w [] scratch [] front) := by
  change some (TM2.stepAux (retainedReportProgram .takeMatrix) _ _) = _
  simp only [retainedReportProgram, reportTakeRecord, reportPop, TM2.stepAux, reportRegisters,
    List.head?_nil, List.tail_nil, reportHasBit, Option.isSome_none, Bool.cond_false, reportGoto, report_set_ticks]

private theorem report_take_matrix_runs (matrix w scratch front : Word) (cache : Option Bool) :
    reportRun^[matrix.length + 1] (some (reportAt .takeMatrix cache false (matrix ++ w)
      (List.replicate matrix.length true) scratch [] front)) =
      some (reportAt .restoreMatrix none false w [] (matrix.reverse ++ scratch) [] front) := by
  induction matrix generalizing cache scratch with
  | nil => exact report_take_matrix_done w scratch front cache
  | cons b matrix ih =>
    apply report_run_after (report_take_matrix_bit b _ _ scratch front cache)
    simpa only [List.reverse_cons, List.length_cons, List.append_eq_has_append, List.append_assoc, List.singleton_append]
      using ih (b :: scratch) (some b)

private theorem report_move_more (phase : RetainedReportPhase) (src dst : RetainedReportRegister)
    (finish : RetainedReportStmt) (hCode : retainedReportProgram phase = reportMove src dst phase finish)
    (hne : dst ≠ src) (S : RetainedReportRegister → Word) (cache : Option Bool) (b : Bool) (bs : Word)
    (h : S src = b :: bs) :
    retainedReportTM.step ⟨some phase, (cache, false), S⟩ =
      some (⟨some phase, (some b, false), update (update S src bs) dst (b :: S dst)⟩ : RetainedReportCfg) := by
  change some (TM2.stepAux (retainedReportProgram phase) (cache, false) S) = _
  simp only [hCode, reportMove, reportPop, TM2.stepAux, h, List.head?_cons, List.tail_cons, reportHasBit,
    Option.isSome_some, Bool.cond_true, reportBit, Option.getD_some, reportGoto, update_of_ne hne]

private theorem report_move_runs (phase : RetainedReportPhase) (src dst : RetainedReportRegister)
    (finish : RetainedReportStmt) (hCode : retainedReportProgram phase = reportMove src dst phase finish)
    (hne : dst ≠ src) (r : Word) (S : RetainedReportRegister → Word) (h : S src = r) (cache : Option Bool) :
    reportRun^[r.length + 1] (some (⟨some phase, (cache, false), S⟩ : RetainedReportCfg)) =
      some (TM2.stepAux finish (none, false) (update (update S src []) dst (r.reverse ++ S dst))) := by
  induction r generalizing S cache with
  | nil =>
    change some (TM2.stepAux (retainedReportProgram phase) (cache, false) S) = _
    have hu : update S src [] = S := by rw [← h, update_eq_self]
    simp only [hCode, reportMove, reportPop, TM2.stepAux, h, List.head?_nil, List.tail_nil, reportHasBit,
      Option.isSome_none, Bool.cond_false, hu, List.reverse_nil, List.nil_append, update_eq_self]
  | cons b r ih =>
    apply report_run_after (report_move_more phase src dst finish hCode hne S cache b r h)
    let S' := update (update S src r) dst (b :: S dst)
    have hs : S' src = r := by simp only [S', update_of_ne (Ne.symm hne), update_self]
    have he := ih S' hs (some b)
    apply he.trans
    have ht : S' dst = b :: S dst := update_self _ _ _
    simp only [ht, List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 2
    funext k
    by_cases hs' : k = src
    · subst k
      simp only [update_of_ne (Ne.symm hne), update_self]
    by_cases hd' : k = dst
    · subst k
      simp only [update_self]
    simp only [S', update_of_ne hs', update_of_ne hd']

private theorem report_restore_matrix (matrix wire front : Word) :
    reportRun^[matrix.length + 1] (some (reportAt .restoreMatrix none false wire [] matrix.reverse [] front)) =
      some (reportAt (.length .flags) none false wire [] [] matrix front) := by
  have h := report_move_runs .restoreMatrix .scratch .rows (reportGoto (.length .flags)) rfl (by decide)
    matrix.reverse (reportRegisters wire [] matrix.reverse [] front) rfl none
  simpa only [List.length_reverse, List.reverse_reverse, List.append_nil, reportRegisters,
    report_set_scratch, report_set_rows, reportGoto, TM2.stepAux] using h

private theorem report_flag_bit (flag : Bool) (w n scratch rows front : Word) (cache : Option Bool) :
    retainedReportTM.step (reportAt .nextFlag cache false (flag :: w) (true :: n) scratch rows front) =
      some (reportAt .row (some flag) flag w n scratch rows front) := by
  change some (TM2.stepAux (retainedReportProgram .nextFlag) _ _) = _
  simp only [retainedReportProgram, reportPop, TM2.stepAux, reportRegisters, List.head?_cons, List.tail_cons,
    reportHasBit, Option.isSome_some, Bool.cond_true, Option.getD_some, reportGoto, report_set_ticks, report_set_wire]

private theorem report_flag_end (w scratch front : Word) (cache : Option Bool) :
    retainedReportTM.step (reportAt .nextFlag cache false w [] scratch [] front) =
      some (reportAt .readCount none false w [] scratch [] front) := by
  change some (TM2.stepAux (retainedReportProgram .nextFlag) _ _) = _
  simp only [retainedReportProgram, reportPop, TM2.stepAux, reportRegisters, List.head?_nil, List.tail_nil,
    reportHasBit, Option.isSome_none, Bool.cond_false, reportGoto, report_set_ticks]

private theorem report_row_bit (b keep : Bool) (w n scratch rows front : Word) (cache : Option Bool) :
    retainedReportTM.step (reportAt .row cache keep w n scratch (true :: b :: rows) front) =
      some (reportAt .row (some b) keep w n (if keep then b :: scratch else scratch) rows front) := by
  cases keep <;> change some (TM2.stepAux (retainedReportProgram .row) _ _) = _
  all_goals
    simp only [retainedReportProgram, reportPop, TM2.stepAux, reportRegisters, List.head?_cons, List.tail_cons,
      reportHasBit, Option.isSome_some, Bool.cond_true, Bool.cond_false, reportBit, Option.getD_some,
      reportGoto, report_set_rows, report_set_scratch, ite_true, Bool.false_eq_true, ite_false]

private theorem report_row_end (keep : Bool) (w n scratch rows front : Word) (cache : Option Bool) :
    retainedReportTM.step (reportAt .row cache keep w n scratch (false :: rows) front) =
      some (reportAt .nextFlag (some false) false w n scratch rows front) := by
  change some (TM2.stepAux (retainedReportProgram .row) _ _) = _
  simp only [retainedReportProgram, reportPop, TM2.stepAux, reportRegisters, List.head?_cons, List.tail_cons,
    reportHasBit, Option.isSome_some, Bool.cond_true, Bool.cond_false, reportBit, Option.getD_some,
    reportGoto, report_set_rows]

private theorem report_row_runs (row w n scratch rows front : Word) (keep : Bool) (cache : Option Bool) :
    reportRun^[row.length + 1]
      (some (reportAt .row cache keep w n scratch (maskRowWord row ++ rows) front)) =
      some (reportAt .nextFlag (some false) false w n ((if keep then row.reverse else []) ++ scratch) rows front) := by
  induction row generalizing cache scratch with
  | nil => cases keep <;> exact report_row_end _ _ _ _ _ _ _
  | cons b row ih =>
    apply report_run_after (report_row_bit b keep w n scratch (maskRowWord row ++ rows) front cache)
    have h := ih (if keep then b :: scratch else scratch) (some b)
    cases keep <;>
      simpa only [Bool.false_eq_true, ite_false, ite_true, List.nil_append, List.length_cons, List.reverse_cons,
        List.append_assoc, List.singleton_append] using h

private def retainedReportRows (rows : List Word) (flags : Word) : Word :=
  (selectByMask rows flags).flatten

private theorem retained_report_rows_cons (row : Word) (rows : List Word) (keep : Bool) (flags : Word) :
    retainedReportRows (row :: rows) (keep :: flags) =
      (if keep then row else []) ++ retainedReportRows rows flags := by
  cases keep <;>
    simp only [retainedReportRows, selectByMask, List.zipWith_cons_cons, Bool.false_eq_true, ite_false, ite_true,
      List.filterMap_cons, id_eq, List.flatten_cons, List.nil_append]

private def reportScanCost (rows : List Word) : ℕ :=
  (rows.map fun row => row.length + 2).sum

private theorem report_scan_cost_bound (rows : List Word) : reportScanCost rows ≤ 2 * (maskMatrixWord rows).length := by
  induction rows with
  | nil => decide
  | cons row rows ih =>
    change row.length + 2 + reportScanCost rows ≤ 2 * (maskRowWord row ++ maskMatrixWord rows).length
    rw [List.length_append, mask_row_word_length]
    omega

private theorem retained_report_rows_length (rows : List Word) (flags : Word) :
    (retainedReportRows rows flags).length ≤ (maskMatrixWord rows).length := by
  induction rows generalizing flags with
  | nil => cases flags <;> simp [retainedReportRows, selectByMask, maskMatrixWord]
  | cons row rows ih =>
    have hrows : (maskMatrixWord (row :: rows)).length = 2 * row.length + 1 + (maskMatrixWord rows).length := by
      change (maskRowWord row ++ maskMatrixWord rows).length = _
      rw [List.length_append, mask_row_word_length]
    cases flags with
    | nil => exact Nat.zero_le _
    | cons keep flags =>
      rw [retained_report_rows_cons, List.length_append, hrows]
      have h := ih flags
      cases keep <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.length_nil] <;> omega

private theorem report_scan_rows (rows : List Word) (flags count scratch front : Word) (cache : Option Bool)
    (h : flags.length = rows.length) :
    reportRun^[reportScanCost rows + 1]
      (some (reportAt .nextFlag cache false (flags ++ count) (List.replicate flags.length true)
        scratch (maskMatrixWord rows) front)) =
      some (reportAt .readCount none false count [] ((retainedReportRows rows flags).reverse ++ scratch) [] front) := by
  induction rows generalizing flags scratch cache with
  | nil =>
    have he : flags = [] := List.length_eq_zero_iff.mp h
    subst flags
    exact report_flag_end count scratch front cache
  | cons row rows ih =>
    cases flags with
    | nil => simp at h
    | cons b flags =>
      have hrest : flags.length = rows.length := by simpa only [List.length_cons, Nat.add_right_cancel_iff] using h
      have hs : reportScanCost (row :: rows) + 1 = reportScanCost rows + 1 + (row.length + 1) + 1 := by
        change row.length + 2 + reportScanCost rows + 1 = _
        omega
      rw [hs]
      apply report_run_after (report_flag_bit b (flags ++ count) (List.replicate flags.length true)
        scratch (maskMatrixWord (row :: rows)) front cache)
      have hRow := report_row_runs row (flags ++ count) (List.replicate flags.length true)
        scratch (maskMatrixWord rows) front b (some b)
      change reportRun^[reportScanCost rows + 1 + (row.length + 1)]
        (some (reportAt .row (some b) b (flags ++ count) (List.replicate flags.length true)
          scratch (maskRowWord row ++ maskMatrixWord rows) front)) = _
      rw [Function.iterate_add_apply, hRow, ih flags _ (some false) hrest, retained_report_rows_cons,
        List.reverse_append, List.append_assoc]
      cases b <;> rfl

private theorem report_read_count (count scratch front : Word) :
    reportRun^[count.length + 1] (some (reportAt .readCount none false count [] scratch [] front)) =
      some (reportAt .writeRows none false [] [] scratch [] (count.reverse ++ front)) := by
  have h := report_move_runs .readCount .wire .front (reportGoto .writeRows) rfl (by decide)
    count (reportRegisters count [] scratch [] front) rfl none
  simpa only [reportRegisters, report_set_wire, report_set_prefix, reportGoto, TM2.stepAux] using h

private theorem report_write_rows (selected front : Word) :
    reportRun^[selected.length + 1] (some (reportAt .writeRows none false [] [] selected.reverse [] front)) =
      some (reportAt .writePrefix none false selected [] [] [] front) := by
  have h := report_move_runs .writeRows .scratch .wire (reportGoto .writePrefix) rfl (by decide)
    selected.reverse (reportRegisters [] [] selected.reverse [] front) rfl none
  simpa only [List.length_reverse, List.reverse_reverse, List.append_nil, reportRegisters,
    report_set_scratch, report_set_wire, reportGoto, TM2.stepAux] using h

private theorem report_write_prefix (front selected : Word) :
    reportRun^[front.length + 1] (some (reportAt .writePrefix none false selected [] [] [] front.reverse)) =
      some (haltList retainedReportTM (front ++ selected)) := by
  have h := report_move_runs .writePrefix .front .wire .halt rfl (by decide)
    front.reverse (reportRegisters selected [] [] [] front.reverse) rfl none
  simp only [List.length_reverse, List.reverse_reverse, reportRegisters, report_set_prefix, report_set_wire,
    TM2.stepAux] at h
  have hs : (haltList retainedReportTM (front ++ selected)).stk =
      reportRegisters (front ++ selected) [] [] [] [] := by funext k; cases k <;> rfl
  exact h.trans (congrArg (fun S => some (⟨none, (none, false), S⟩ : RetainedReportCfg)) hs.symm)

private theorem report_batch_entry_append (entry tail : Word) :
    batchEntryWord entry ++ tail = List.replicate entry.length true ++ false :: (entry ++ tail) := by
  simp only [batchEntryWord, List.append_assoc, List.cons_append]

private theorem report_prepare (potential : Word) (rows : List Word) (flags count : Word) :
    let matrix := maskMatrixWord rows
    reportRun^[flags.length + 1 + (matrix.length + 1) + (matrix.length + 1) + (matrix.length + 1) +
      (potential.length + 1) + (potential.length + 1)]
      (some (initList retainedReportTM (retainedReportInput potential rows flags count))) =
      some (reportAt .nextFlag (some false) false (flags ++ count) (List.replicate flags.length true)
        [] matrix potential.reverse) := by
  intro matrix
  let tail := batchEntryWord flags ++ count
  let rest := batchEntryWord matrix ++ tail
  let w := retainedReportInput potential rows flags count
  have hi : initList retainedReportTM w = reportAt (.length .potential) none false w [] [] [] [] := by
    have hs : (initList retainedReportTM w).stk = reportRegisters w [] [] [] [] := by funext k; cases k <;> rfl
    exact congrArg (fun S => (⟨some (.length .potential), (none, false), S⟩ : RetainedReportCfg)) hs
  have hW : w = batchEntryWord potential ++ rest := by
    simp only [w, retainedReportInput, wordBatch, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc, rest, tail, matrix]
  have h₁ := report_length_runs .potential potential.length (potential ++ rest) [] [] [] [] none
  have h₂ := report_take_potential_runs potential rest [] (some false)
  have h₃ := report_length_runs .matrix matrix.length (matrix ++ tail) [] [] [] potential.reverse none
  have h₄ := report_take_matrix_runs matrix tail [] potential.reverse (some false)
  have h₅ := report_restore_matrix matrix tail potential.reverse
  have h₆ := report_length_runs .flags flags.length (flags ++ count) [] [] matrix potential.reverse none
  rw [List.append_nil] at h₁ h₂ h₃ h₄ h₆
  simp only [reportLengthNext] at h₁ h₃ h₆
  rw [hi, hW, report_batch_entry_append potential rest, Function.iterate_add_apply, h₁,
    Function.iterate_add_apply, h₂]
  have hrest : rest = List.replicate matrix.length true ++ false :: (matrix ++ tail) :=
    report_batch_entry_append matrix tail
  rw [hrest, Function.iterate_add_apply, h₃, Function.iterate_add_apply, h₄, Function.iterate_add_apply, h₅]
  have ht : tail = List.replicate flags.length true ++ false :: (flags ++ count) :=
    report_batch_entry_append flags count
  rw [ht]
  exact h₆

private theorem report_finish (potential selected count : Word) :
    reportRun^[(potential ++ count).length + 1 + (selected.length + 1) + (count.length + 1)]
      (some (reportAt .readCount none false count [] selected.reverse [] potential.reverse)) =
      some (haltList retainedReportTM (potential ++ count ++ selected)) := by
  have h₁ := report_read_count count selected.reverse potential.reverse
  have h₂ := report_write_rows selected (potential ++ count).reverse
  have h₃ := report_write_prefix (potential ++ count) selected
  rw [Function.iterate_add_apply, h₁, ← List.reverse_append, Function.iterate_add_apply, h₂]
  exact h₃

private noncomputable def retainedReportMachine : PolyMachine where
  tm := retainedReportTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  timeBound := Polynomial.C 3 * Polynomial.X + Polynomial.C 10

/-- Emit the exact certificate tail from one flag per row. The count and
potential have already been encoded and are copied without re-encoding. -/
private theorem retained_report_machine_computes (potential : Word) (rows : List Word) (flags count : Word)
    (h : flags.length = rows.length) :
    retainedReportMachine.computes (retainedReportInput potential rows flags count)
      (potential ++ count ++ retainedReportRows rows flags) := by
  let matrix := maskMatrixWord rows
  let selected := retainedReportRows rows flags
  let w := retainedReportInput potential rows flags count
  let prepare := flags.length + 1 + (matrix.length + 1) + (matrix.length + 1) + (matrix.length + 1) +
    (potential.length + 1) + (potential.length + 1)
  let finish := (potential ++ count).length + 1 + (selected.length + 1) + (count.length + 1)
  let steps := finish + (reportScanCost rows + 1) + prepare
  refine ⟨⟨⟨steps, ?_⟩, ?_⟩⟩
  · have h₁ := report_prepare potential rows flags count
    have h₂ := report_scan_rows rows flags count [] potential.reverse (some false) h
    rw [List.append_nil] at h₂
    have h₃ := report_finish potential selected count
    change reportRun^[steps] (some (initList retainedReportTM (w.map (Equiv.refl Bool).symm))) =
      some (haltList retainedReportTM ((potential ++ count ++ selected).map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, steps, prepare, finish]
    rw [Function.iterate_add_apply, h₁, Function.iterate_add_apply, h₂]
    exact h₃
  · have hw : w.length = 2 * potential.length + 2 * matrix.length + 2 * flags.length + count.length + 3 := by
      simp only [w, retainedReportInput, wordBatch, matrix, List.flatMap_cons, List.flatMap_nil,
        List.length_append, List.length_nil, Nat.add_zero, batch_entry_word_length]
      omega
    have hScan : reportScanCost rows ≤ 2 * matrix.length := report_scan_cost_bound rows
    have hOut : selected.length ≤ matrix.length := retained_report_rows_length rows flags
    simp only [retainedReportMachine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change steps ≤ 3 * w.length + 10
    simp only [steps, prepare, finish, List.length_append]
    omega

private theorem select_by_mask_map {α β : Type*} (f : α → β) (rows : List α) (flags : Word) :
    selectByMask (rows.map f) flags = (selectByMask rows flags).map f := by
  induction rows generalizing flags with
  | nil => cases flags <;> rfl
  | cons A rows ih =>
    cases flags with
    | nil => rfl
    | cons b flags =>
      have h := ih flags
      cases b <;>
        simp only [selectByMask, List.map_cons, List.zipWith_cons_cons, List.filterMap_cons, id_eq,
          Bool.false_eq_true, ite_false, ite_true] at h ⊢
      · exact h
      · exact congrArg (List.cons (f A)) h

private theorem retained_report_vertex_masks {n : ℕ} (rows : List (Finset (Fin n))) (flags : Word) :
    retainedReportRows (rows.map vertexMask) flags = (selectByMask rows flags).flatMap vertexMask := by
  rw [retainedReportRows, select_by_mask_map, List.flatten_eq_flatMap, List.flatMap_map]
  rfl

private def retainedReportMetadata (potential : Word) (rows : List Word) : Word :=
  wordBatch [potential, maskMatrixWord rows]

private theorem retained_report_input_metadata (potential : Word) (rows : List Word) (flags count : Word) :
    retainedReportMetadata potential rows ++ slackContextWord flags count =
      retainedReportInput potential rows flags count := by
  simp only [retainedReportMetadata, retainedReportInput, wordBatch, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc, slackContextWord, batchEntryWord, List.cons_append]

private def expandedPruningData : ExpandedReportRows → Word
  | ⟨_, Z, potential, rows⟩ =>
    slackContextWord (retainedReportMetadata potential (rows.map vertexMask)) (pruneFoldWord Z rows)

private def prepareExpandedPruningReport (w : Word) : Option Word :=
  (readExpandedSlackReport w).map expandedPruningData

/-- The only assumed machine prepares the coverage tasks and copies the
original rows and potential. Pruning, counting and final printing are all
performed by the verified stack machines. -/
private theorem expanded_slack_report_from_preparer (prepare : PolyMachine)
    (hPrepare : ∀ w packed : Word, prepareExpandedPruningReport w = some packed → prepare.computes w packed) :
    let prune := framePolyMachine pruneFoldMachine true
    let count := framePolyMachine (framePolyMachine countFlagsMachine false) true
    let emit := composePolyMachines (composePolyMachines (composePolyMachines (composePolyMachines prepare prune)
      count) stripPrefixMachine) retainedReportMachine
    ∀ w report : Word, renderExpandedSlackReport w = some report → emit.computes w report := by
  intro prune count emit w report h
  unfold renderExpandedSlackReport at h
  cases hRead : readExpandedSlackReport w with
  | none => simp [hRead] at h
  | some decoded =>
    obtain ⟨n, Z, potential, rows⟩ := decoded
    let D := selectByMask rows (keepShoreMask Z rows)
    let flags := keepShoreMask Z rows
    let encodedCount := natWord D.length
    let bits := rows.map vertexMask
    let metadata := retainedReportMetadata potential bits
    let tasks := pruneFoldWord Z rows
    have h₁ := hPrepare w (slackContextWord metadata tasks) (by
      simp only [prepareExpandedPruningReport, expandedPruningData, hRead, Option.map_some, metadata, bits, tasks])
    have hPrune := prune_fold_machine_computes Z rows
    have h₂ := frame_machine_maps_payload pruneFoldMachine metadata tasks flags hPrune
    have hWidth := prune_fold_preserves_mask_width Z rows
    have hCount : countFlagsMachine.computes flags encodedCount :=
      count_selected_rows_machine_computes rows flags hWidth.symm
    have h₃ := frame_machine_maps_payload (framePolyMachine countFlagsMachine false) metadata flags
      (slackContextWord flags encodedCount) (frame_machine_retains_input countFlagsMachine flags encodedCount hCount)
    have h₄ := strip_prefix_machine_computes metadata (slackContextWord flags encodedCount)
    have hPrint := retained_report_machine_computes potential bits flags encodedCount (hWidth.trans (List.length_map _).symm)
    have he : retainedReportRows bits flags = D.flatMap vertexMask := retained_report_vertex_masks rows flags
    rw [he, ← retained_report_input_metadata] at hPrint
    simp only [hRead, Option.map_some, Option.some.injEq] at h
    rw [← h]
    exact compose_poly_machines_computes _ _ _ _ _
      (compose_poly_machines_computes _ _ _ _ _
        (compose_poly_machines_computes _ _ _ _ _
          (compose_poly_machines_computes _ _ _ _ _ h₁ h₂) h₃) h₄) hPrint

private def flatShoreReportWord (target potential : Word) (rows : List Word) : Word :=
  slackContextWord (slackContextWord target potential) rows.flatten

private def normalizedShoreReportWord (target potential : Word) (rows : List Word) : Word :=
  batchEntryWord target ++ batchEntryWord potential ++ maskMatrixWord rows

private inductive NormalizeReportRegister
  | wire | header | width | scratch | output
  deriving DecidableEq

private instance : Fintype NormalizeReportRegister where
  elems := {.wire, .header, .width, .scratch, .output}
  complete k := by cases k <;> simp

private inductive NormalizeReportPhase
  | readHeader | readWidth | takeTarget | potentialLength | takePotential
  | nextRow | row | restoreWidth | clearWidth | print
  deriving DecidableEq

private instance : Fintype NormalizeReportPhase where
  elems := {.readHeader, .readWidth, .takeTarget, .potentialLength, .takePotential,
    .nextRow, .row, .restoreWidth, .clearWidth, .print}
  complete k := by cases k <;> simp

private abbrev NormalizeReportStmt :=
  TM2.Stmt (fun _ : NormalizeReportRegister => Bool) NormalizeReportPhase (Option Bool)
private abbrev NormalizeReportCfg :=
  TM2.Cfg (fun _ : NormalizeReportRegister => Bool) NormalizeReportPhase (Option Bool)

private def normGoto (p : NormalizeReportPhase) : NormalizeReportStmt := .goto fun _ => p
private def normPop (k : NormalizeReportRegister) (q : NormalizeReportStmt) : NormalizeReportStmt :=
  .pop k (fun _ b => b) q
private def normPush (k : NormalizeReportRegister) (q : NormalizeReportStmt) : NormalizeReportStmt :=
  .push k (fun b => b.getD false) q
private def normPopRequired (k : NormalizeReportRegister) (q : NormalizeReportStmt) : NormalizeReportStmt :=
  normPop k (.branch Option.isSome q .halt)

private def normTransfer (src dst : NormalizeReportRegister) (again : NormalizeReportPhase)
    (done : NormalizeReportStmt) : NormalizeReportStmt :=
  normPop src (.branch Option.isSome (normPush dst (normGoto again)) done)

/-- Convert the two unary headers and the flat array of shore masks into
two length-prefixed fields followed by delimiter-encoded matrix rows. -/
private def normalizeReportProgram : NormalizeReportPhase → NormalizeReportStmt
  | .readHeader => normPopRequired .wire (.branch (fun a => a.getD false)
      (.push .header (fun _ => true) (normGoto .readHeader)) (normGoto .readWidth))
  | .readWidth => normPopRequired .header (normPopRequired .wire (.branch (fun a => a.getD false)
      (.push .width (fun _ => true) (.push .scratch (fun _ => true)
        (.push .output (fun _ => true) (normGoto .readWidth))))
      (.push .output (fun _ => false) (normGoto .takeTarget))))
  | .takeTarget => normPop .scratch (.branch Option.isSome
      (normPopRequired .header (normPopRequired .wire (normPush .output (normGoto .takeTarget))))
      (normGoto .potentialLength))
  | .potentialLength => normPop .header (.branch Option.isSome
      (.push .scratch (fun _ => true) (.push .output (fun _ => true) (normGoto .potentialLength)))
      (.push .output (fun _ => false) (normGoto .takePotential)))
  | .takePotential => normPop .scratch (.branch Option.isSome
      (normPopRequired .wire (normPush .output (normGoto .takePotential))) (normGoto .nextRow))
  | .nextRow => .peek .wire (fun _ b => b)
      (.branch Option.isSome (normGoto .row) (normGoto .clearWidth))
  | .row => normPop .width (.branch Option.isSome
      (normPopRequired .wire (.push .output (fun _ => true)
        (normPush .output (.push .scratch (fun _ => true) (normGoto .row)))))
      (.push .output (fun _ => false) (normGoto .restoreWidth)))
  | .restoreWidth => normTransfer .scratch .width .restoreWidth (normGoto .nextRow)
  | .clearWidth => normPop .width (.branch Option.isSome (normGoto .clearWidth) (normGoto .print))
  | .print => normTransfer .output .wire .print .halt

private abbrev normalizeReportTM : FinTM2 where
  K := NormalizeReportRegister
  k₀ := .wire
  k₁ := .wire
  Γ := fun _ => Bool
  Λ := NormalizeReportPhase
  main := .readHeader
  σ := Option Bool
  initialState := none
  m := normalizeReportProgram

private def normRegisters (wire header width scratch output : Word) : NormalizeReportRegister → Word
  | .wire => wire
  | .header => header
  | .width => width
  | .scratch => scratch
  | .output => output

private theorem norm_set_wire (w h n s o v : Word) :
    update (normRegisters w h n s o) .wire v = normRegisters v h n s o := by funext k; cases k <;> rfl
private theorem norm_set_header (w h n s o v : Word) :
    update (normRegisters w h n s o) .header v = normRegisters w v n s o := by funext k; cases k <;> rfl
private theorem norm_set_width (w h n s o v : Word) :
    update (normRegisters w h n s o) .width v = normRegisters w h v s o := by funext k; cases k <;> rfl
private theorem norm_set_scratch (w h n s o v : Word) :
    update (normRegisters w h n s o) .scratch v = normRegisters w h n v o := by funext k; cases k <;> rfl
private theorem norm_set_output (w h n s o v : Word) :
    update (normRegisters w h n s o) .output v = normRegisters w h n s v := by funext k; cases k <;> rfl

private abbrev normAt (phase : NormalizeReportPhase) (cache : Option Bool)
    (w h n s o : Word) : NormalizeReportCfg := ⟨some phase, cache, normRegisters w h n s o⟩

private abbrev normRun : Option NormalizeReportCfg → Option NormalizeReportCfg :=
  fun c => c.bind normalizeReportTM.step

private theorem norm_run_after {a b c : NormalizeReportCfg} {n : ℕ}
    (hab : normalizeReportTM.step a = some b) (hbc : normRun^[n] (some b) = some c) :
    normRun^[n + 1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change normRun^[n] (normalizeReportTM.step a) = some c
  rwa [hab]

private theorem norm_read_header_bit (b : Bool) (w h : Word) (cache : Option Bool) :
    normalizeReportTM.step (normAt .readHeader cache (b :: w) h [] [] []) =
      some (if b then normAt .readHeader (some true) w (true :: h) [] [] []
        else normAt .readWidth (some false) w h [] [] []) := by
  cases b <;> change some (TM2.stepAux (normalizeReportProgram .readHeader) _ _) = _
  all_goals simp only [normalizeReportProgram, normPopRequired, normPop, TM2.stepAux, normRegisters,
    List.head?_cons, List.tail_cons, Option.getD_some, Option.isSome_some, Bool.cond_true, Bool.cond_false,
    normGoto, norm_set_wire, norm_set_header, ite_true, ite_false, Bool.false_eq_true]

private theorem norm_read_header_runs (length : ℕ) (w h : Word) (cache : Option Bool) :
    normRun^[length + 1]
      (some (normAt .readHeader cache (List.replicate length true ++ false :: w) h [] [] [])) =
      some (normAt .readWidth (some false) w (List.replicate length true ++ h) [] [] []) := by
  induction length generalizing h cache with
  | zero => exact norm_read_header_bit false w h cache
  | succ n ih =>
    apply norm_run_after (norm_read_header_bit true (List.replicate n true ++ false :: w) h cache)
    simpa only [ite_true, List.replicate_succ', List.append_assoc, List.singleton_append] using ih (true :: h) (some true)

private theorem norm_read_width_bit (b : Bool) (w h n s o : Word) (cache : Option Bool) :
    normalizeReportTM.step (normAt .readWidth cache (b :: w) (true :: h) n s o) =
      some (if b then normAt .readWidth (some true) w h (true :: n) (true :: s) (true :: o)
        else normAt .takeTarget (some false) w h n s (false :: o)) := by
  cases b <;> change some (TM2.stepAux (normalizeReportProgram .readWidth) _ _) = _
  all_goals simp only [normalizeReportProgram, normPopRequired, normPop, TM2.stepAux, normRegisters,
    List.head?_cons, List.tail_cons, Option.getD_some, Option.isSome_some, Bool.cond_true, Bool.cond_false, normGoto,
    norm_set_header, norm_set_wire, norm_set_width, norm_set_scratch, norm_set_output, ite_true, ite_false,
    Bool.false_eq_true]

private theorem norm_read_width_runs (width : ℕ) (w h n s o : Word) (cache : Option Bool) :
    normRun^[width + 1] (some (normAt .readWidth cache (List.replicate width true ++ false :: w)
      (List.replicate (width + 1) true ++ h) n s o)) =
      some (normAt .takeTarget (some false) w h (List.replicate width true ++ n)
        (List.replicate width true ++ s) (false :: (List.replicate width true ++ o))) := by
  induction width generalizing n s o cache with
  | zero => exact norm_read_width_bit false w h n s o cache
  | succ k ih =>
    apply norm_run_after (norm_read_width_bit true (List.replicate k true ++ false :: w)
      (List.replicate (k + 1) true ++ h) n s o cache)
    simpa only [ite_true, List.replicate_succ', List.append_assoc, List.singleton_append] using
      ih (true :: n) (true :: s) (true :: o) (some true)

private theorem norm_take_target_bit (b : Bool) (w h n s o : Word) (cache : Option Bool) :
    normalizeReportTM.step (normAt .takeTarget cache (b :: w) (true :: h) n (true :: s) o) =
      some (normAt .takeTarget (some b) w h n s (b :: o)) := by
  change some (TM2.stepAux (normalizeReportProgram .takeTarget) _ _) = _
  simp only [normalizeReportProgram, normPopRequired, normPop, normPush, TM2.stepAux, normRegisters,
    List.head?_cons, List.tail_cons, Option.getD_some, Option.isSome_some, Bool.cond_true, normGoto,
    norm_set_scratch, norm_set_header, norm_set_wire, norm_set_output]

private theorem norm_take_target_end (w h n o : Word) (cache : Option Bool) :
    normalizeReportTM.step (normAt .takeTarget cache w h n [] o) =
      some (normAt .potentialLength none w h n [] o) := by
  change some (TM2.stepAux (normalizeReportProgram .takeTarget) _ _) = _
  simp only [normalizeReportProgram, normPop, TM2.stepAux, normRegisters, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false, normGoto, norm_set_scratch]

private theorem norm_take_target_runs (target w h n o : Word) (cache : Option Bool) :
    normRun^[target.length + 1]
      (some (normAt .takeTarget cache (target ++ w) (List.replicate target.length true ++ h)
        n (List.replicate target.length true) o)) =
      some (normAt .potentialLength none w h n [] (target.reverse ++ o)) := by
  induction target generalizing o cache with
  | nil => exact norm_take_target_end w h n o cache
  | cons b target ih =>
    apply norm_run_after (norm_take_target_bit b _ _ n _ o cache)
    simpa only [List.reverse_cons, List.length_cons, List.append_eq_has_append, List.append_assoc, List.singleton_append]
      using ih (b :: o) (some b)

private theorem norm_length_potential_bit (w h n s o : Word) (cache : Option Bool) :
    normalizeReportTM.step (normAt .potentialLength cache w (true :: h) n s o) =
      some (normAt .potentialLength (some true) w h n (true :: s) (true :: o)) := by
  change some (TM2.stepAux (normalizeReportProgram .potentialLength) _ _) = _
  simp only [normalizeReportProgram, normPop, TM2.stepAux, normRegisters, List.head?_cons, List.tail_cons,
    Option.isSome_some, Bool.cond_true, normGoto, norm_set_header, norm_set_scratch, norm_set_output]

private theorem norm_length_potential_end (w n s o : Word) (cache : Option Bool) :
    normalizeReportTM.step (normAt .potentialLength cache w [] n s o) =
      some (normAt .takePotential none w [] n s (false :: o)) := by
  change some (TM2.stepAux (normalizeReportProgram .potentialLength) _ _) = _
  simp only [normalizeReportProgram, normPop, TM2.stepAux, normRegisters, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false, normGoto, norm_set_header, norm_set_output]

private theorem norm_length_potential_runs (length : ℕ) (w n s o : Word) (cache : Option Bool) :
    normRun^[length + 1] (some (normAt .potentialLength cache w (List.replicate length true) n s o)) =
      some (normAt .takePotential none w [] n (List.replicate length true ++ s)
        (false :: (List.replicate length true ++ o))) := by
  induction length generalizing s o cache with
  | zero => exact norm_length_potential_end w n s o cache
  | succ k ih =>
    apply norm_run_after (norm_length_potential_bit w (List.replicate k true) n s o cache)
    simpa only [List.replicate_succ', List.append_assoc, List.singleton_append] using
      ih (true :: s) (true :: o) (some true)

private theorem norm_take_potential_bit (b : Bool) (w n s o : Word) (cache : Option Bool) :
    normalizeReportTM.step (normAt .takePotential cache (b :: w) [] n (true :: s) o) =
      some (normAt .takePotential (some b) w [] n s (b :: o)) := by
  change some (TM2.stepAux (normalizeReportProgram .takePotential) _ _) = _
  simp only [normalizeReportProgram, normPopRequired, normPop, normPush, TM2.stepAux, normRegisters,
    List.head?_cons, List.tail_cons, Option.getD_some, Option.isSome_some, Bool.cond_true, normGoto,
    norm_set_scratch, norm_set_wire, norm_set_output]

private theorem norm_take_potential_end (w n o : Word) (cache : Option Bool) :
    normalizeReportTM.step (normAt .takePotential cache w [] n [] o) = some (normAt .nextRow none w [] n [] o) := by
  change some (TM2.stepAux (normalizeReportProgram .takePotential) _ _) = _
  simp only [normalizeReportProgram, normPop, TM2.stepAux, normRegisters, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false, normGoto, norm_set_scratch]

private theorem norm_take_potential_runs (potential w n o : Word) (cache : Option Bool) :
    normRun^[potential.length + 1] (some (normAt .takePotential cache (potential ++ w) [] n
      (List.replicate potential.length true) o)) =
      some (normAt .nextRow none w [] n [] (potential.reverse ++ o)) := by
  induction potential generalizing o cache with
  | nil => exact norm_take_potential_end w n o cache
  | cons b potential ih =>
    apply norm_run_after (norm_take_potential_bit b _ n _ o cache)
    simpa only [List.reverse_cons, List.length_cons, List.append_eq_has_append, List.append_assoc, List.singleton_append]
      using ih (b :: o) (some b)

private theorem norm_next_row_bit (b : Bool) (w n o : Word) (cache : Option Bool) :
    normalizeReportTM.step (normAt .nextRow cache (b :: w) [] n [] o) =
      some (normAt .row (some b) (b :: w) [] n [] o) := by
  change some (TM2.stepAux (normalizeReportProgram .nextRow) _ _) = _
  simp only [normalizeReportProgram, TM2.stepAux, normRegisters, List.head?_cons, Option.isSome_some, Bool.cond_true,
    normGoto]

private theorem norm_next_row_end (n o : Word) (cache : Option Bool) :
    normalizeReportTM.step (normAt .nextRow cache [] [] n [] o) = some (normAt .clearWidth none [] [] n [] o) := by
  change some (TM2.stepAux (normalizeReportProgram .nextRow) _ _) = _
  simp only [normalizeReportProgram, TM2.stepAux, normRegisters, List.head?_nil, Option.isSome_none, Bool.cond_false,
    normGoto]

private theorem norm_row_bit (b : Bool) (w n s o : Word) (cache : Option Bool) :
    normalizeReportTM.step (normAt .row cache (b :: w) [] (true :: n) s o) =
      some (normAt .row (some b) w [] n (true :: s) (b :: true :: o)) := by
  change some (TM2.stepAux (normalizeReportProgram .row) _ _) = _
  simp only [normalizeReportProgram, normPopRequired, normPop, normPush, TM2.stepAux, normRegisters,
    List.head?_cons, List.tail_cons, Option.getD_some, Option.isSome_some, Bool.cond_true, normGoto,
    norm_set_width, norm_set_wire, norm_set_output, norm_set_scratch]

private theorem norm_row_end (w s o : Word) (cache : Option Bool) :
    normalizeReportTM.step (normAt .row cache w [] [] s o) =
      some (normAt .restoreWidth none w [] [] s (false :: o)) := by
  change some (TM2.stepAux (normalizeReportProgram .row) _ _) = _
  simp only [normalizeReportProgram, normPop, TM2.stepAux, normRegisters, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false, normGoto, norm_set_width, norm_set_output]

private theorem norm_row_runs (row w s o : Word) (cache : Option Bool) :
    normRun^[row.length + 1] (some (normAt .row cache (row ++ w) [] (List.replicate row.length true) s o)) =
      some (normAt .restoreWidth none w [] [] (List.replicate row.length true ++ s) ((maskRowWord row).reverse ++ o)) := by
  induction row generalizing s o cache with
  | nil => exact norm_row_end w s o cache
  | cons b row ih =>
    apply norm_run_after (norm_row_bit b _ _ s o cache)
    have hr : maskRowWord (b :: row) = true :: b :: maskRowWord row := rfl
    simpa only [hr, List.reverse_cons, List.length_cons, List.replicate_succ', List.append_eq_has_append,
      List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
      ih (true :: s) (b :: true :: o) (some b)

private theorem norm_restore_width_bit (w n s o : Word) (cache : Option Bool) :
    normalizeReportTM.step (normAt .restoreWidth cache w [] n (true :: s) o) =
      some (normAt .restoreWidth (some true) w [] (true :: n) s o) := by
  change some (TM2.stepAux (normalizeReportProgram .restoreWidth) _ _) = _
  simp only [normalizeReportProgram, normTransfer, normPop, normPush, TM2.stepAux, normRegisters,
    List.head?_cons, List.tail_cons, Option.getD_some, Option.isSome_some, Bool.cond_true, normGoto,
    norm_set_scratch, norm_set_width]

private theorem norm_restore_width_end (w n o : Word) (cache : Option Bool) :
    normalizeReportTM.step (normAt .restoreWidth cache w [] n [] o) = some (normAt .nextRow none w [] n [] o) := by
  change some (TM2.stepAux (normalizeReportProgram .restoreWidth) _ _) = _
  simp only [normalizeReportProgram, normTransfer, normPop, TM2.stepAux, normRegisters,
    List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, normGoto, norm_set_scratch]

private theorem norm_restore_width_runs (width : ℕ) (w n o : Word) (cache : Option Bool) :
    normRun^[width + 1] (some (normAt .restoreWidth cache w [] n (List.replicate width true) o)) =
      some (normAt .nextRow none w [] (List.replicate width true ++ n) [] o) := by
  induction width generalizing n cache with
  | zero => exact norm_restore_width_end w n o cache
  | succ width ih =>
    apply norm_run_after (norm_restore_width_bit w n _ o cache)
    simpa only [List.replicate_succ', List.append_assoc, List.singleton_append] using
      ih (true :: n) (some true)

private def normRowsCost (rows : List Word) : ℕ := (rows.map fun row => 2 * row.length + 3).sum

private theorem norm_rows_runs (rows : List Word) (width : ℕ) (o : Word) (cache : Option Bool)
    (valid : ∀ row ∈ rows, row.length = width ∧ row ≠ []) :
    normRun^[normRowsCost rows + 1]
      (some (normAt .nextRow cache rows.flatten [] (List.replicate width true) [] o)) =
      some (normAt .clearWidth none [] [] (List.replicate width true) [] ((maskMatrixWord rows).reverse ++ o)) := by
  induction rows generalizing o cache with
  | nil => exact norm_next_row_end _ o cache
  | cons row rows ih =>
    obtain ⟨hw, hn⟩ := valid row List.mem_cons_self
    obtain ⟨b, bits, he⟩ := List.exists_cons_of_ne_nil hn
    have hs : normRowsCost (row :: rows) + 1 =
        normRowsCost rows + 1 + (row.length + 1) + (row.length + 1) + 1 := by
      change 2 * row.length + 3 + normRowsCost rows + 1 = _
      omega
    have hStart : normalizeReportTM.step (normAt .nextRow cache (row ++ rows.flatten) []
        (List.replicate width true) [] o) =
        some (normAt .row (some b) (row ++ rows.flatten) [] (List.replicate width true) [] o) := by
      rw [he]
      exact norm_next_row_bit b (bits ++ rows.flatten) (List.replicate width true) o cache
    rw [hs]
    apply norm_run_after hStart
    have hRow := norm_row_runs row rows.flatten [] o (some b)
    rw [← hw]
    rw [List.append_nil] at hRow
    have hRestore := norm_restore_width_runs row.length rows.flatten [] ((maskRowWord row).reverse ++ o) none
    rw [List.append_nil] at hRestore
    rw [Function.iterate_add_apply, hRow, Function.iterate_add_apply, hRestore, hw,
      ih ((maskRowWord row).reverse ++ o) none (fun r hr => valid r (List.mem_cons_of_mem _ hr))]
    simp only [maskMatrixWord, List.flatMap_cons, List.reverse_append, List.append_assoc]

private theorem norm_clear_width_runs (n o : Word) (cache : Option Bool) :
    normRun^[n.length + 1] (some (normAt .clearWidth cache [] [] n [] o)) =
      some (normAt .print none [] [] [] [] o) := by
  induction n generalizing cache with
  | nil =>
    change some (TM2.stepAux (normalizeReportProgram .clearWidth) cache (normRegisters [] [] [] [] o)) = _
    simp only [normalizeReportProgram, normPop, TM2.stepAux, normRegisters, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false, normGoto, norm_set_width]
  | cons b n ih =>
    have h : normalizeReportTM.step (normAt .clearWidth cache [] [] (b :: n) [] o) =
        some (normAt .clearWidth (some b) [] [] n [] o) := by
      change some (TM2.stepAux (normalizeReportProgram .clearWidth) _ _) = _
      simp only [normalizeReportProgram, normPop, TM2.stepAux, normRegisters, List.head?_cons, List.tail_cons,
        Option.isSome_some, Bool.cond_true, normGoto, norm_set_width]
    exact norm_run_after h (ih (some b))

private theorem norm_print_runs (w o : Word) (cache : Option Bool) :
    normRun^[o.length + 1] (some (normAt .print cache w [] [] [] o)) =
      some (haltList normalizeReportTM (o.reverse ++ w)) := by
  induction o generalizing w cache with
  | nil =>
    change some (TM2.stepAux (normalizeReportProgram .print) cache (normRegisters w [] [] [] [])) = _
    simp only [normalizeReportProgram, normTransfer, normPop, TM2.stepAux, normRegisters, List.head?_nil, List.tail_nil,
      Option.isSome_none, Bool.cond_false, norm_set_output, List.reverse_nil, List.nil_append]
    have hs : (haltList normalizeReportTM w).stk = normRegisters w [] [] [] [] := by funext k; cases k <;> rfl
    exact congrArg (fun S => some (⟨none, none, S⟩ : NormalizeReportCfg)) hs.symm
  | cons b o ih =>
    have h : normalizeReportTM.step (normAt .print cache w [] [] [] (b :: o)) =
        some (normAt .print (some b) (b :: w) [] [] [] o) := by
      change some (TM2.stepAux (normalizeReportProgram .print) _ _) = _
      simp only [normalizeReportProgram, normTransfer, normPop, normPush, TM2.stepAux, normRegisters,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true, normGoto,
        norm_set_output, norm_set_wire]
    apply norm_run_after h
    exact (ih (b :: w) (some b)).trans (by
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      rfl)

private theorem norm_prepare (target potential body : Word) :
    let header := slackContextWord target potential
    normRun^[potential.length + 1 + (potential.length + 1) + (target.length + 1) +
      (target.length + 1) + (header.length + 1)]
      (some (initList normalizeReportTM (slackContextWord header body))) =
      some (normAt .nextRow none body [] (List.replicate target.length true) []
        ((batchEntryWord target ++ batchEntryWord potential).reverse)) := by
  intro header
  let w := slackContextWord header body
  let potTicks := List.replicate potential.length true
  let targetTicks := List.replicate target.length true
  let headerRest := targetTicks ++ potTicks
  have hi : initList normalizeReportTM w = normAt .readHeader none w [] [] [] [] := by
    have hs : (initList normalizeReportTM w).stk = normRegisters w [] [] [] [] := by funext k; cases k <;> rfl
    exact congrArg (fun S => (⟨some .readHeader, none, S⟩ : NormalizeReportCfg)) hs
  have hHeaderTicks : List.replicate header.length true =
      List.replicate (target.length + 1) true ++ headerRest := by
    rw [show header.length = 2 * target.length + 1 + potential.length from slack_context_word_length target potential]
    simp only [headerRest, targetTicks, potTicks, ← List.replicate_add]
    congr 1
    omega
  have h₁ := norm_read_header_runs header.length (header ++ body) [] none
  rw [List.append_nil, hHeaderTicks] at h₁
  have hBody : header ++ body = List.replicate target.length true ++ false :: (target ++ (potential ++ body)) := by
    simp only [header, slackContextWord, List.append_assoc, List.cons_append]
  rw [hBody] at h₁
  have h₂ := norm_read_width_runs target.length (target ++ (potential ++ body)) headerRest [] [] [] (some false)
  simp only [List.append_nil] at h₂
  have h₃ := norm_take_target_runs target (potential ++ body) potTicks targetTicks
    (false :: targetTicks) (some false)
  have he : target.reverse ++ false :: targetTicks = (batchEntryWord target).reverse := by
    simp only [batchEntryWord, targetTicks, List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.append_assoc, List.singleton_append]
  rw [he] at h₃
  have h₄ := norm_length_potential_runs potential.length (potential ++ body) targetTicks []
    (batchEntryWord target).reverse none
  rw [List.append_nil] at h₄
  have h₅ := norm_take_potential_runs potential body targetTicks
    (false :: (potTicks ++ (batchEntryWord target).reverse)) none
  have hp : potential.reverse ++ false :: (potTicks ++ (batchEntryWord target).reverse) =
      (batchEntryWord target ++ batchEntryWord potential).reverse := by
    simp only [batchEntryWord, potTicks, List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.append_assoc, List.cons_append, List.nil_append]
  rw [hp] at h₅
  rw [hi, Function.iterate_add_apply]
  change normRun^[potential.length + 1 + (potential.length + 1) + (target.length + 1) + (target.length + 1)]
    (normRun^[header.length + 1] (some (normAt .readHeader none
      (List.replicate header.length true ++ false :: (header ++ body)) [] [] [] []))) = _
  rw [hHeaderTicks, hBody, h₁, Function.iterate_add_apply, h₂, Function.iterate_add_apply, h₃, Function.iterate_add_apply, h₄]
  exact h₅

private theorem norm_rows_cost_bound (rows : List Word) (h : ∀ row ∈ rows, row ≠ []) :
    normRowsCost rows ≤ 5 * rows.flatten.length ∧ (maskMatrixWord rows).length ≤ 3 * rows.flatten.length := by
  induction rows with
  | nil => decide
  | cons row rows ih =>
    have hr : 1 ≤ row.length := by
      have hh := h row List.mem_cons_self
      cases row with
      | nil => contradiction
      | cons b row => simp
    obtain ⟨hc, hm⟩ := ih (fun row hrow => h row (List.mem_cons_of_mem _ hrow))
    constructor
    · change 2 * row.length + 3 + normRowsCost rows ≤ 5 * (row ++ rows.flatten).length
      rw [List.length_append]
      omega
    · change (maskRowWord row ++ maskMatrixWord rows).length ≤ 3 * (row ++ rows.flatten).length
      rw [List.length_append, List.length_append, mask_row_word_length]
      omega

private noncomputable def normalizeShoreReportMachine : PolyMachine where
  tm := normalizeReportTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  timeBound := Polynomial.C 12 * Polynomial.X + Polynomial.C 11

/-- The machine preserves the raw target mask and potential and prints the
flat, fixed-width table using explicit row delimiters. An empty table
needs no row width and is handled even when the target is empty. -/
private theorem normalize_shore_report_machine_computes (target potential : Word) (rows : List Word)
    (h : ∀ row ∈ rows, row.length = target.length ∧ row ≠ []) :
    normalizeShoreReportMachine.computes (flatShoreReportWord target potential rows)
      (normalizedShoreReportWord target potential rows) := by
  let header := slackContextWord target potential
  let w := flatShoreReportWord target potential rows
  let out := normalizedShoreReportWord target potential rows
  let prep := potential.length + 1 + (potential.length + 1) + (target.length + 1) +
    (target.length + 1) + (header.length + 1)
  let steps := out.length + 1 + (target.length + 1) + (normRowsCost rows + 1) + prep
  refine ⟨⟨⟨steps, ?_⟩, ?_⟩⟩
  · have h₁ : normRun^[prep] (some (initList normalizeReportTM w)) =
        some (normAt .nextRow none rows.flatten [] (List.replicate target.length true) []
          (batchEntryWord target ++ batchEntryWord potential).reverse) :=
      norm_prepare target potential rows.flatten
    have h₂ := norm_rows_runs rows target.length (batchEntryWord target ++ batchEntryWord potential).reverse none h
    have he : (maskMatrixWord rows).reverse ++ (batchEntryWord target ++ batchEntryWord potential).reverse =
        out.reverse := by simp only [out, normalizedShoreReportWord, List.reverse_append]
    rw [he] at h₂
    have h₃ := norm_clear_width_runs (List.replicate target.length true) out.reverse none
    rw [List.length_replicate] at h₃
    have h₄ := norm_print_runs [] out.reverse none
    rw [List.length_reverse, List.reverse_reverse, List.append_nil] at h₄
    change normRun^[steps] (some (initList normalizeReportTM (w.map (Equiv.refl Bool).symm))) =
      some (haltList normalizeReportTM (out.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, steps]
    rw [Function.iterate_add_apply, h₁, Function.iterate_add_apply, h₂, Function.iterate_add_apply, h₃]
    exact h₄
  · obtain ⟨hWork, hMatrix⟩ := norm_rows_cost_bound rows (fun r hr => (h r hr).2)
    have hIn : w.length = 2 * header.length + 1 + rows.flatten.length := slack_context_word_length _ _
    have hHeader : header.length = 2 * target.length + 1 + potential.length := slack_context_word_length _ _
    have hOut : out.length = 2 * target.length + 1 + (2 * potential.length + 1) + (maskMatrixWord rows).length := by
      simp only [out, normalizedShoreReportWord, List.length_append, batch_entry_word_length]
    simp only [normalizeShoreReportMachine, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    change steps ≤ 12 * w.length + 11
    dsimp only [steps, prep]
    omega

private theorem vertex_mask_of_shore_from_bits (n : ℕ) (bits : Word) (hl : bits.length = n) :
    vertexMask (shoreFromMask n bits) = bits := by
  apply List.ext_getElem
  · simp only [vertexMask, List.length_ofFn, hl]
  · intro i hi h'i
    simp only [vertexMask, List.getElem_ofFn, shoreFromMask, mem_filter, mem_univ, true_and,
      List.getElem?_eq_getElem h'i, Option.getD_some]
    cases bits[i]'h'i <;> rfl

private theorem read_shore_mask_sound (n : ℕ) (w : Word) (Z : Finset (Fin n)) (rest : Word)
    (h : readShoreMask n w = some (Z, rest)) : w = vertexMask Z ++ rest := by
  unfold readShoreMask at h
  cases hRead : readFixedBits n w with
  | none => simp [hRead] at h
  | some body =>
    obtain ⟨bits, tail⟩ := body
    simp only [hRead, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    obtain ⟨hl, he⟩ := read_fixed_bits_sound n w bits tail hRead
    rw [vertex_mask_of_shore_from_bits n bits hl]
    exact he

private theorem read_slack_report_header_sound {n : ℕ} (w : Word) (Z : Finset (Fin n)) (potential : Word)
    (h : readSlackReportHeader w = some ⟨n, Z, potential⟩) :
    w = slackContextWord (vertexMask Z) potential := by
  unfold readSlackReportHeader at h
  cases hLen : readUnaryLength w with
  | none => simp [hLen] at h
  | some decoded =>
    obtain ⟨length, body⟩ := decoded
    cases hMask : readShoreMask length body with
    | none => simp [hLen, hMask] at h
    | some fields =>
      obtain ⟨shore, tail⟩ := fields
      simp only [hLen, Option.bind_some, hMask, Option.map_some, Option.some.injEq] at h
      cases h
      rw [read_unary_length_sound w n body hLen, read_shore_mask_sound n body Z potential hMask]
      simp only [slackContextWord, vertexMask, List.length_ofFn]

private theorem read_expanded_report_sound (w : Word) {n : ℕ} (Z : Finset (Fin n))
    (potential : Word) (rows : List (Finset (Fin n))) (h : readExpandedSlackReport w = some ⟨n, Z, potential, rows⟩) :
    rows.length = (slackFlowShorePairs Z).length ∧
      w = slackContextWord (slackContextWord (vertexMask Z) potential) (rows.flatMap vertexMask) := by
  unfold readExpandedSlackReport at h
  cases hc : readSlackContext w with
  | none => simp [hc] at h
  | some framed =>
    obtain ⟨context, raw⟩ := framed
    cases hh : readSlackReportHeader context with
    | none => simp [hc, hh] at h
    | some metadata =>
      obtain ⟨n', Z', p⟩ := metadata
      cases ht : readWordList (readShoreMask n') (slackFlowShorePairs Z').length raw with
      | none => simp [hc, hh, ht] at h
      | some table =>
        obtain ⟨masks, tail⟩ := table
        by_cases he : tail = []
        · subst tail
          simp only [hc, Option.bind_some, hh, ht, ite_true, Option.some.injEq] at h
          cases h
          obtain ⟨hl, hm⟩ := read_word_list_sound (readShoreMask n) vertexMask (read_shore_mask_sound n)
            (slackFlowShorePairs Z).length raw rows [] ht
          refine ⟨hl, ?_⟩
          rw [read_slack_context_sound w context raw hc, read_slack_report_header_sound context Z potential hh, hm, List.append_nil]
        · simp [hc, hh, ht, he] at h

private def readTaggedMaskBits : ℕ → Word → Option (Word × Word)
  | 0, false :: rest => some ([], rest)
  | n + 1, true :: b :: rest => (readTaggedMaskBits n rest).map fun (bits, tail) => (b :: bits, tail)
  | _, _ => none

private theorem read_tagged_mask_bits_prefix (bits rest : Word) :
    readTaggedMaskBits bits.length (maskRowWord bits ++ rest) = some (bits, rest) := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    change (readTaggedMaskBits bits.length (maskRowWord bits ++ rest)).map (fun (bs, tail) => (b :: bs, tail)) = _
    rw [ih]
    rfl

private def readTaggedShoreMask (n : ℕ) (w : Word) : Option (Finset (Fin n) × Word) :=
  (readTaggedMaskBits n w).map fun (bits, rest) => (shoreFromMask n bits, rest)

private theorem read_tagged_shore_mask_prefix {n : ℕ} (U : Finset (Fin n)) (rest : Word) :
    readTaggedShoreMask n (maskRowWord (vertexMask U) ++ rest) = some (U, rest) := by
  have h := read_tagged_mask_bits_prefix (vertexMask U) rest
  rw [show (vertexMask U).length = n from List.length_ofFn] at h
  simp only [readTaggedShoreMask, h, Option.map_some, shore_mask_round_trip]

private def readNormalizedShoreReport (w : Word) : Option ExpandedReportRows :=
  (readSlackReportHeader w).bind fun ⟨n, target, remainder⟩ =>
    (readSlackContext remainder).bind fun (potential, matrix) =>
      (readWordList (readTaggedShoreMask n) (slackFlowShorePairs target).length matrix).bind fun (rows, tail) =>
        if tail = [] then some ⟨n, target, potential, rows⟩ else none

private theorem read_slack_report_header_prefix {n : ℕ} (Z : Finset (Fin n)) (tail : Word) :
    readSlackReportHeader (slackContextWord (vertexMask Z) tail) = some ⟨n, Z, tail⟩ := by
  have hn : (vertexMask Z).length = n := List.length_ofFn
  simp only [readSlackReportHeader, slackContextWord, read_unary_length_prefix, Option.bind_some, hn,
    read_shore_mask_prefix, Option.map_some]

private theorem normalized_shore_report_decodes {n : ℕ} (Z : Finset (Fin n)) (potential : Word)
    (rows : List (Finset (Fin n))) (h : rows.length = (slackFlowShorePairs Z).length) :
    readNormalizedShoreReport (normalizedShoreReportWord (vertexMask Z) potential (rows.map vertexMask)) =
      some ⟨n, Z, potential, rows⟩ := by
  let matrix := maskMatrixWord (rows.map vertexMask)
  have wEq : normalizedShoreReportWord (vertexMask Z) potential (rows.map vertexMask) =
      slackContextWord (vertexMask Z) (slackContextWord potential matrix) := by
    simp only [normalizedShoreReportWord, slackContextWord, batchEntryWord, matrix, List.append_assoc, List.cons_append]
  have hTable := read_word_list_prefix (readTaggedShoreMask n) (fun U => maskRowWord (vertexMask U))
    read_tagged_shore_mask_prefix rows []
  rw [h, List.append_nil] at hTable
  have hMatrix : rows.flatMap (fun U => maskRowWord (vertexMask U)) = matrix := by
    simp only [matrix, maskMatrixWord, List.flatMap_map]
  rw [hMatrix] at hTable
  simp only [wEq, readNormalizedShoreReport, read_slack_report_header_prefix, Option.bind_some,
    read_slack_context_word, hTable, ite_true]

private theorem normalize_read_expanded_report (w : Word) (decoded : ExpandedReportRows)
    (h : readExpandedSlackReport w = some decoded) :
    ∃ normalized : Word, normalizeShoreReportMachine.computes w normalized ∧
      readNormalizedShoreReport normalized = some decoded := by
  obtain ⟨n, Z, potential, rows⟩ := decoded
  obtain ⟨hlen, hw⟩ := read_expanded_report_sound w Z potential rows h
  let bits := rows.map vertexMask
  let target := vertexMask Z
  have hflat : bits.flatten = rows.flatMap vertexMask := by
    simp only [bits, List.flatten_eq_flatMap, List.flatMap_map, id_eq]
  have hvalid : ∀ mask ∈ bits, mask.length = target.length ∧ mask ≠ [] := by
    intro mask hm
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hm
    have hUWidth : (vertexMask U).length = n := List.length_ofFn
    refine ⟨hUWidth.trans (List.length_ofFn).symm, ?_⟩
    intro he
    have hn : n = 0 := hUWidth.symm.trans (congrArg List.length he)
    have hl : rows.length = 0 := by
      subst n
      simpa only [slackFlowShorePairs, List.finRange_zero, List.filter_nil, listCartesian, List.flatMap_nil,
        List.length_nil] using hlen
    exact List.not_mem_nil ((List.length_eq_zero_iff.mp hl) ▸ hU)
  have hIn : w = flatShoreReportWord target potential bits := by
    rw [flatShoreReportWord, hflat, hw]
  refine ⟨normalizedShoreReportWord target potential bits, ?_, normalized_shore_report_decodes Z potential rows hlen⟩
  rw [hIn]
  exact normalize_shore_report_machine_computes target potential bits hvalid

/-- The same verified parser can feed any task generator that consumes
a normalized shore table. -/
private theorem shore_preparer_from_normalized (f : ExpandedReportRows → Word) (prepare : PolyMachine)
    (hPrepare : ∀ w packed : Word, (readNormalizedShoreReport w).map f = some packed → prepare.computes w packed) :
    ∀ w packed : Word, (readExpandedSlackReport w).map f = some packed →
      (composePolyMachines normalizeShoreReportMachine prepare).computes w packed := by
  intro w packed h
  cases hRead : readExpandedSlackReport w with
  | none => simp [hRead] at h
  | some decoded =>
    obtain ⟨normalized, hn, he⟩ := normalize_read_expanded_report w decoded hRead
    have ht : (readNormalizedShoreReport normalized).map f = some packed := by simpa only [he, hRead] using h
    exact compose_poly_machines_computes _ _ _ _ _ hn (hPrepare normalized packed ht)

private def normalizedPruningTasks (w : Word) : Option Word :=
  (readNormalizedShoreReport w).map expandedPruningData

end BoundedWeights.ExactLP
