module

public import Solution.Optimization.ExactLP.Slack.ReportFormat
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Slack.ReportFormat

/-! # Column and shore selectors for pruning -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset
open Function Turing

private def columnPairTest (test : Bool → Bool → Bool) (reversed : Bool) (first second : Bool) : Bool :=
  if reversed then test second first else test first second

/-- The selectors count the cells before the earlier column and between
the two columns. The order bit specifies the order of the two arguments. -/
private def columnPairWord (reversed : Bool) (before between : ℕ) (rows : List Word) : Word :=
  reversed :: (List.replicate before true ++ false ::
    (List.replicate between true ++ false :: maskMatrixWord rows))

private inductive ColumnPairRegister
  | wire | before | between | savedBefore | savedBetween | output
  deriving DecidableEq

private instance : Fintype ColumnPairRegister where
  elems := {.wire, .before, .between, .savedBefore, .savedBetween, .output}
  complete k := by cases k <;> simp

private inductive ColumnPairPhase
  | readOrder | readBefore | readBetween | nextRow | skipBefore | skipBetween | skipTail
  | restoreBefore | restoreBetween | clearBefore | clearBetween | print
  deriving DecidableEq

private instance : Fintype ColumnPairPhase where
  elems := {.readOrder, .readBefore, .readBetween, .nextRow, .skipBefore, .skipBetween, .skipTail,
    .restoreBefore, .restoreBetween, .clearBefore, .clearBetween, .print}
  complete p := by cases p <;> simp

private abbrev ColumnPairMemory := Option Bool × Bool × Bool
private abbrev ColumnPairStmt :=
  TM2.Stmt (fun _ : ColumnPairRegister => Bool) ColumnPairPhase ColumnPairMemory
private abbrev ColumnPairCfg :=
  TM2.Cfg (fun _ : ColumnPairRegister => Bool) ColumnPairPhase ColumnPairMemory

private def colGoto (p : ColumnPairPhase) : ColumnPairStmt := .goto fun _ => p

private def colPop (k : ColumnPairRegister) (q : ColumnPairStmt) : ColumnPairStmt :=
  .pop k (fun v bit => (bit, v.2)) q

private def colHasBit (v : ColumnPairMemory) : Bool := v.1.isSome

private def colBit (v : ColumnPairMemory) : Bool := v.1.getD false

private def colReadLength (dst : ColumnPairRegister) (again next : ColumnPairPhase) : ColumnPairStmt :=
  colPop .wire (.branch colHasBit
    (.branch colBit (.push dst (fun _ => true) (colGoto again)) (colGoto next)) .halt)

private def colReadCell (q : ColumnPairStmt) : ColumnPairStmt :=
  colPop .wire (.branch colHasBit
    (.branch colBit (colPop .wire (.branch colHasBit q .halt)) .halt) .halt)

private def colSkipCells (src saved : ColumnPairRegister) (again : ColumnPairPhase) (done : ColumnPairStmt) :
    ColumnPairStmt :=
  colPop src (.branch colHasBit (colReadCell (.push saved (fun _ => true) (colGoto again))) (colReadCell done))

private def colTransfer (src dst : ColumnPairRegister) (again : ColumnPairPhase) (done : ColumnPairStmt) :
    ColumnPairStmt :=
  colPop src (.branch colHasBit (.push dst colBit (colGoto again)) done)

private def colClear (k : ColumnPairRegister) (again : ColumnPairPhase) (done : ColumnPairStmt) :
    ColumnPairStmt :=
  colPop k (.branch colHasBit (colGoto again) done)

private def columnPairProgram (test : Bool → Bool → Bool) : ColumnPairPhase → ColumnPairStmt
  | .readOrder => .pop .wire (fun _ b => (b, b.getD false, false))
    (.branch colHasBit (colGoto .readBefore) .halt)
  | .readBefore => colReadLength .before .readBefore .readBetween
  | .readBetween => colReadLength .between .readBetween .nextRow
  | .nextRow => .peek .wire (fun v b => (b, v.2))
    (.branch colHasBit (colGoto .skipBefore) (colGoto .clearBefore))
  | .skipBefore => colSkipCells .before .savedBefore .skipBefore
    (.load (fun v => (v.1, v.2.1, colBit v)) (colGoto .skipBetween))
  | .skipBetween => colSkipCells .between .savedBetween .skipBetween
    (.push .output (fun _ => true)
      (.push .output (fun v => columnPairTest test v.2.1 v.2.2 (colBit v)) (colGoto .skipTail)))
  | .skipTail => colPop .wire (.branch colHasBit
      (.branch colBit (colPop .wire (.branch colHasBit (colGoto .skipTail) .halt)) (colGoto .restoreBefore)) .halt)
  | .restoreBefore => colTransfer .savedBefore .before .restoreBefore (colGoto .restoreBetween)
  | .restoreBetween => colTransfer .savedBetween .between .restoreBetween (colGoto .nextRow)
  | .clearBefore => colClear .before .clearBefore (colGoto .clearBetween)
  | .clearBetween => colClear .between .clearBetween (.push .output (fun _ => false) (colGoto .print))
  | .print => colTransfer .output .wire .print (.load (fun _ => (none, false, false)) .halt)

private abbrev columnPairTM (test : Bool → Bool → Bool) : FinTM2 where
  K := ColumnPairRegister
  k₀ := .wire
  k₁ := .wire
  Γ := fun _ => Bool
  Λ := ColumnPairPhase
  main := .readOrder
  σ := ColumnPairMemory
  initialState := (none, false, false)
  m := columnPairProgram test

private def colRegisters (wire before between savedBefore savedBetween output : Word) : ColumnPairRegister → Word
  | .wire => wire
  | .before => before
  | .between => between
  | .savedBefore => savedBefore
  | .savedBetween => savedBetween
  | .output => output

private theorem col_set_wire (w a b sa sb o v : Word) :
    update (colRegisters w a b sa sb o) .wire v = colRegisters v a b sa sb o := by funext k; cases k <;> rfl
private theorem col_set_before (w a b sa sb o v : Word) :
    update (colRegisters w a b sa sb o) .before v = colRegisters w v b sa sb o := by funext k; cases k <;> rfl
private theorem col_set_between (w a b sa sb o v : Word) :
    update (colRegisters w a b sa sb o) .between v = colRegisters w a v sa sb o := by funext k; cases k <;> rfl
private theorem col_set_saved_before (w a b sa sb o v : Word) :
    update (colRegisters w a b sa sb o) .savedBefore v = colRegisters w a b v sb o := by funext k; cases k <;> rfl
private theorem col_set_saved_between (w a b sa sb o v : Word) :
    update (colRegisters w a b sa sb o) .savedBetween v = colRegisters w a b sa v o := by funext k; cases k <;> rfl
private theorem col_set_output (w a b sa sb o v : Word) :
    update (colRegisters w a b sa sb o) .output v = colRegisters w a b sa sb v := by funext k; cases k <;> rfl

private abbrev colAt (phase : ColumnPairPhase) (cache : Option Bool) (order first : Bool)
    (w a b sa sb o : Word) : ColumnPairCfg :=
  ⟨some phase, (cache, order, first), colRegisters w a b sa sb o⟩

private abbrev colRun (test : Bool → Bool → Bool) : Option ColumnPairCfg → Option ColumnPairCfg :=
  fun c => c.bind (columnPairTM test).step

private theorem col_run_after {test : Bool → Bool → Bool} {a b c : ColumnPairCfg} {n : ℕ}
    (hab : (columnPairTM test).step a = some b) (hbc : (colRun test)^[n] (some b) = some c) :
    (colRun test)^[n + 1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change (colRun test)^[n] ((columnPairTM test).step a) = some c
  rwa [hab]

private theorem col_read_order (test : Bool → Bool → Bool) (order : Bool) (w : Word) :
    (columnPairTM test).step (colAt .readOrder none false false (order :: w) [] [] [] [] []) =
      some (colAt .readBefore (some order) order false w [] [] [] [] []) := by
  change some (TM2.stepAux (columnPairProgram test .readOrder) _ _) = _
  simp only [columnPairProgram, TM2.stepAux, colRegisters, List.head?_cons, List.tail_cons, colHasBit,
    Option.isSome_some, Bool.cond_true, Option.getD_some, colGoto, col_set_wire]

private theorem col_read_before_bit (test : Bool → Bool → Bool) (bit order : Bool) (w a : Word)
    (cache : Option Bool) :
    (columnPairTM test).step (colAt .readBefore cache order false (bit :: w) a [] [] [] []) =
      some (if bit then colAt .readBefore (some true) order false w (true :: a) [] [] [] []
        else colAt .readBetween (some false) order false w a [] [] [] []) := by
  cases bit <;> change some (TM2.stepAux (columnPairProgram test .readBefore) _ _) = _
  all_goals simp only [columnPairProgram, colReadLength, colPop, TM2.stepAux, colRegisters, List.head?_cons,
    List.tail_cons, colHasBit, Option.isSome_some, Bool.cond_true, Bool.cond_false, colBit, Option.getD_some,
    colGoto, col_set_wire, col_set_before, ite_true, Bool.false_eq_true, ite_false]

private theorem col_read_between_bit (test : Bool → Bool → Bool) (bit order : Bool) (w a b : Word)
    (cache : Option Bool) :
    (columnPairTM test).step (colAt .readBetween cache order false (bit :: w) a b [] [] []) =
      some (if bit then colAt .readBetween (some true) order false w a (true :: b) [] [] []
        else colAt .nextRow (some false) order false w a b [] [] []) := by
  cases bit <;> change some (TM2.stepAux (columnPairProgram test .readBetween) _ _) = _
  all_goals simp only [columnPairProgram, colReadLength, colPop, TM2.stepAux, colRegisters, List.head?_cons,
    List.tail_cons, colHasBit, Option.isSome_some, Bool.cond_true, Bool.cond_false, colBit, Option.getD_some,
    colGoto, col_set_wire, col_set_between, ite_true, Bool.false_eq_true, ite_false]

private theorem col_read_before_runs (test : Bool → Bool → Bool) (first : ℕ) (w a : Word)
    (order : Bool) (cache : Option Bool) :
    (colRun test)^[first + 1]
      (some (colAt .readBefore cache order false (List.replicate first true ++ false :: w) a [] [] [] [])) =
      some (colAt .readBetween (some false) order false w (List.replicate first true ++ a) [] [] [] []) := by
  induction first generalizing a cache with
  | zero => exact col_read_before_bit test false order w a cache
  | succ k ih =>
    apply col_run_after (col_read_before_bit test true order (List.replicate k true ++ false :: w) a cache)
    simpa only [ite_true, List.replicate_succ', List.append_assoc, List.singleton_append] using ih (true :: a) (some true)

private theorem col_read_between_runs (test : Bool → Bool → Bool) (gap : ℕ) (w a b : Word)
    (order : Bool) (cache : Option Bool) :
    (colRun test)^[gap + 1]
      (some (colAt .readBetween cache order false (List.replicate gap true ++ false :: w) a b [] [] [])) =
      some (colAt .nextRow (some false) order false w a (List.replicate gap true ++ b) [] [] []) := by
  induction gap generalizing b cache with
  | zero => exact col_read_between_bit test false order w a b cache
  | succ k ih =>
    apply col_run_after (col_read_between_bit test true order (List.replicate k true ++ false :: w) a b cache)
    simpa only [ite_true, List.replicate_succ', List.append_assoc, List.singleton_append] using ih (true :: b) (some true)

private theorem col_prepare (test : Bool → Bool → Bool) (order : Bool) (before between : ℕ) (rows : List Word) :
    (colRun test)^[between + 1 + (before + 1) + 1]
      (some (initList (columnPairTM test) (columnPairWord order before between rows))) =
      some (colAt .nextRow (some false) order false (maskMatrixWord rows)
        (List.replicate before true) (List.replicate between true) [] [] []) := by
  let w := columnPairWord order before between rows
  have hi : initList (columnPairTM test) w = colAt .readOrder none false false w [] [] [] [] [] := by
    have hs : (initList (columnPairTM test) w).stk = colRegisters w [] [] [] [] [] := by funext k; cases k <;> rfl
    exact congrArg (fun S => (⟨some .readOrder, (none, false, false), S⟩ : ColumnPairCfg)) hs
  rw [hi]
  apply col_run_after (col_read_order test order _)
  have h₁ := col_read_before_runs test before (List.replicate between true ++ false :: maskMatrixWord rows) [] order (some order)
  have h₂ := col_read_between_runs test between (maskMatrixWord rows) (List.replicate before true) [] order (some false)
  rw [List.append_nil] at h₁ h₂
  rw [Function.iterate_add_apply, h₁]
  exact h₂

private def colCells (bits : Word) : Word :=
  bits.flatMap fun b => [true, b]

private theorem col_cells_cons (b : Bool) (bits : Word) :
    colCells (b :: bits) = true :: b :: colCells bits := rfl

private theorem col_mask_split (pre : Word) (first : Bool) (gap : Word) (second : Bool) (tail : Word) :
    maskRowWord (pre ++ first :: (gap ++ second :: tail)) =
      colCells pre ++ true :: first :: (colCells gap ++ true :: second :: maskRowWord tail) := by
  simp only [maskRowWord, colCells, List.flatMap_append, List.flatMap_cons, List.append_assoc,
    List.cons_append, List.nil_append]

private theorem col_next_row_bit (test : Bool → Bool → Bool) (bit order first : Bool)
    (w a b o : Word) (cache : Option Bool) :
    (columnPairTM test).step (colAt .nextRow cache order first (bit :: w) a b [] [] o) =
      some (colAt .skipBefore (some bit) order first (bit :: w) a b [] [] o) := by
  change some (TM2.stepAux (columnPairProgram test .nextRow) _ _) = _
  rfl

private theorem col_next_row_end (test : Bool → Bool → Bool) (order first : Bool)
    (a b o : Word) (cache : Option Bool) :
    (columnPairTM test).step (colAt .nextRow cache order first [] a b [] [] o) =
      some (colAt .clearBefore none order first [] a b [] [] o) := by
  change some (TM2.stepAux (columnPairProgram test .nextRow) _ _) = _
  rfl

private theorem col_skip_before_bit (test : Bool → Bool → Bool) (bit order first : Bool)
    (w a b sa o : Word) (cache : Option Bool) :
    (columnPairTM test).step (colAt .skipBefore cache order first (true :: bit :: w) (true :: a) b sa [] o) =
      some (colAt .skipBefore (some bit) order first w a b (true :: sa) [] o) := by
  change some (TM2.stepAux (columnPairProgram test .skipBefore) _ _) = _
  simp only [columnPairProgram, colSkipCells, colReadCell, colPop, TM2.stepAux, colRegisters,
    List.head?_cons, List.tail_cons, colHasBit, Option.isSome_some, Bool.cond_true, colBit,
    Option.getD_some, colGoto, col_set_wire, col_set_before, col_set_saved_before]

private theorem col_take_first (test : Bool → Bool → Bool) (bit order first : Bool)
    (w b sa o : Word) (cache : Option Bool) :
    (columnPairTM test).step (colAt .skipBefore cache order first (true :: bit :: w) [] b sa [] o) =
      some (colAt .skipBetween (some bit) order bit w [] b sa [] o) := by
  change some (TM2.stepAux (columnPairProgram test .skipBefore) _ _) = _
  simp only [columnPairProgram, colSkipCells, colReadCell, colPop, TM2.stepAux, colRegisters, List.head?_nil,
    List.tail_nil, List.head?_cons, List.tail_cons, colHasBit, Option.isSome_none, Option.isSome_some,
    Bool.cond_false, Bool.cond_true, colBit, Option.getD_some, colGoto, col_set_wire, col_set_before]

private theorem col_skip_before_runs (test : Bool → Bool → Bool) (pre : Word) (first : Bool)
    (w b sa o : Word) (order oldFirst : Bool) (cache : Option Bool) :
    (colRun test)^[pre.length + 1]
      (some (colAt .skipBefore cache order oldFirst (colCells pre ++ true :: first :: w)
        (List.replicate pre.length true) b sa [] o)) =
      some (colAt .skipBetween (some first) order first w [] b (List.replicate pre.length true ++ sa) [] o) := by
  induction pre generalizing sa cache with
  | nil => exact col_take_first test first order oldFirst w b sa o cache
  | cons bit pre ih =>
    simp only [col_cells_cons, List.cons_append]
    apply col_run_after (col_skip_before_bit test bit order oldFirst _ _ b sa o cache)
    simpa only [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
      using ih (true :: sa) (some bit)

private theorem col_skip_between_bit (test : Bool → Bool → Bool) (bit order first : Bool)
    (w b sa sb o : Word) (cache : Option Bool) :
    (columnPairTM test).step (colAt .skipBetween cache order first (true :: bit :: w) [] (true :: b) sa sb o) =
      some (colAt .skipBetween (some bit) order first w [] b sa (true :: sb) o) := by
  change some (TM2.stepAux (columnPairProgram test .skipBetween) _ _) = _
  simp only [columnPairProgram, colSkipCells, colReadCell, colPop, TM2.stepAux, colRegisters,
    List.head?_cons, List.tail_cons, colHasBit, Option.isSome_some, Bool.cond_true, colBit,
    Option.getD_some, colGoto, col_set_wire, col_set_between, col_set_saved_between]

private theorem col_take_second (test : Bool → Bool → Bool) (bit order first : Bool)
    (w sa sb o : Word) (cache : Option Bool) :
    (columnPairTM test).step (colAt .skipBetween cache order first (true :: bit :: w) [] [] sa sb o) =
      some (colAt .skipTail (some bit) order first w [] [] sa sb (columnPairTest test order first bit :: true :: o)) := by
  change some (TM2.stepAux (columnPairProgram test .skipBetween) _ _) = _
  simp only [columnPairProgram, colSkipCells, colReadCell, colPop, TM2.stepAux, colRegisters, List.head?_nil,
    List.tail_nil, List.head?_cons, List.tail_cons, colHasBit, Option.isSome_none, Option.isSome_some,
    Bool.cond_false, Bool.cond_true, colBit, Option.getD_some, colGoto, col_set_wire, col_set_between, col_set_output]

private theorem col_skip_between_runs (test : Bool → Bool → Bool) (gap : Word) (second : Bool)
    (w sa sb o : Word) (order first : Bool) (cache : Option Bool) :
    (colRun test)^[gap.length + 1]
      (some (colAt .skipBetween cache order first (colCells gap ++ true :: second :: w)
        [] (List.replicate gap.length true) sa sb o)) =
      some (colAt .skipTail (some second) order first w [] [] sa (List.replicate gap.length true ++ sb)
        (columnPairTest test order first second :: true :: o)) := by
  induction gap generalizing sb cache with
  | nil => exact col_take_second test second order first w sa sb o cache
  | cons bit gap ih =>
    simp only [col_cells_cons, List.cons_append]
    apply col_run_after (col_skip_between_bit test bit order first _ _ sa sb o cache)
    simpa only [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
      using ih (true :: sb) (some bit)

private theorem col_skip_tail_bit (test : Bool → Bool → Bool) (bit order first : Bool)
    (w sa sb o : Word) (cache : Option Bool) :
    (columnPairTM test).step (colAt .skipTail cache order first (true :: bit :: w) [] [] sa sb o) =
      some (colAt .skipTail (some bit) order first w [] [] sa sb o) := by
  change some (TM2.stepAux (columnPairProgram test .skipTail) _ _) = _
  simp only [columnPairProgram, colPop, TM2.stepAux, colRegisters, List.head?_cons, List.tail_cons, colHasBit,
    Option.isSome_some, Bool.cond_true, colBit, Option.getD_some, colGoto, col_set_wire]

private theorem col_skip_tail_end (test : Bool → Bool → Bool) (order first : Bool)
    (w sa sb o : Word) (cache : Option Bool) :
    (columnPairTM test).step (colAt .skipTail cache order first (false :: w) [] [] sa sb o) =
      some (colAt .restoreBefore (some false) order first w [] [] sa sb o) := by
  change some (TM2.stepAux (columnPairProgram test .skipTail) _ _) = _
  simp only [columnPairProgram, colPop, TM2.stepAux, colRegisters, List.head?_cons, List.tail_cons, colHasBit,
    Option.isSome_some, Bool.cond_true, Bool.cond_false, colBit, Option.getD_some, colGoto, col_set_wire]

private theorem col_skip_tail_runs (test : Bool → Bool → Bool) (tail w sa sb o : Word) (order first : Bool)
    (cache : Option Bool) :
    (colRun test)^[tail.length + 1] (some (colAt .skipTail cache order first (maskRowWord tail ++ w) [] [] sa sb o)) =
      some (colAt .restoreBefore (some false) order first w [] [] sa sb o) := by
  induction tail generalizing cache with
  | nil => exact col_skip_tail_end test order first w sa sb o cache
  | cons bit tail ih =>
    change (colRun test)^[tail.length + 1 + 1] (some (colAt .skipTail cache order first
      (true :: bit :: (maskRowWord tail ++ w)) [] [] sa sb o)) = _
    exact col_run_after (col_skip_tail_bit test bit order first _ sa sb o cache) (ih (some bit))

private theorem col_restore_before_bit (test : Bool → Bool → Bool) (order first : Bool)
    (w a sa sb o : Word) (cache : Option Bool) :
    (columnPairTM test).step (colAt .restoreBefore cache order first w a [] (true :: sa) sb o) =
      some (colAt .restoreBefore (some true) order first w (true :: a) [] sa sb o) := by
  change some (TM2.stepAux (columnPairProgram test .restoreBefore) _ _) = _
  simp only [columnPairProgram, colTransfer, colPop, TM2.stepAux, colRegisters, List.head?_cons, List.tail_cons,
    colHasBit, Option.isSome_some, Bool.cond_true, colBit, Option.getD_some, colGoto, col_set_saved_before, col_set_before]

private theorem col_restore_before_end (test : Bool → Bool → Bool) (order first : Bool)
    (w a sb o : Word) (cache : Option Bool) :
    (columnPairTM test).step (colAt .restoreBefore cache order first w a [] [] sb o) =
      some (colAt .restoreBetween none order first w a [] [] sb o) := by
  change some (TM2.stepAux (columnPairProgram test .restoreBefore) _ _) = _
  simp only [columnPairProgram, colTransfer, colPop, TM2.stepAux, colRegisters, List.head?_nil, List.tail_nil,
    colHasBit, Option.isSome_none, Bool.cond_false, colGoto, col_set_saved_before]

private theorem col_restore_before_runs (test : Bool → Bool → Bool) (width : ℕ) (w a sb o : Word)
    (order first : Bool) (cache : Option Bool) :
    (colRun test)^[width + 1] (some (colAt .restoreBefore cache order first w a [] (List.replicate width true) sb o)) =
      some (colAt .restoreBetween none order first w (List.replicate width true ++ a) [] [] sb o) := by
  induction width generalizing a cache with
  | zero => exact col_restore_before_end test order first w a sb o cache
  | succ k ih =>
    apply col_run_after (col_restore_before_bit test order first w a _ sb o cache)
    simpa only [List.replicate_succ', List.append_assoc, List.singleton_append] using ih (true :: a) (some true)

private theorem col_restore_between_bit (test : Bool → Bool → Bool) (order first : Bool)
    (w a b sb o : Word) (cache : Option Bool) :
    (columnPairTM test).step (colAt .restoreBetween cache order first w a b [] (true :: sb) o) =
      some (colAt .restoreBetween (some true) order first w a (true :: b) [] sb o) := by
  change some (TM2.stepAux (columnPairProgram test .restoreBetween) _ _) = _
  simp only [columnPairProgram, colTransfer, colPop, TM2.stepAux, colRegisters, List.head?_cons, List.tail_cons,
    colHasBit, Option.isSome_some, Bool.cond_true, colBit, Option.getD_some, colGoto, col_set_saved_between, col_set_between]

private theorem col_restore_between_end (test : Bool → Bool → Bool) (order first : Bool)
    (w a b o : Word) (cache : Option Bool) :
    (columnPairTM test).step (colAt .restoreBetween cache order first w a b [] [] o) =
      some (colAt .nextRow none order first w a b [] [] o) := by
  change some (TM2.stepAux (columnPairProgram test .restoreBetween) _ _) = _
  simp only [columnPairProgram, colTransfer, colPop, TM2.stepAux, colRegisters, List.head?_nil, List.tail_nil,
    colHasBit, Option.isSome_none, Bool.cond_false, colGoto, col_set_saved_between]

private theorem col_restore_between_runs (test : Bool → Bool → Bool) (width : ℕ) (w a b o : Word)
    (order first : Bool) (cache : Option Bool) :
    (colRun test)^[width + 1] (some (colAt .restoreBetween cache order first w a b [] (List.replicate width true) o)) =
      some (colAt .nextRow none order first w a (List.replicate width true ++ b) [] [] o) := by
  induction width generalizing b cache with
  | zero => exact col_restore_between_end test order first w a b o cache
  | succ k ih =>
    apply col_run_after (col_restore_between_bit test order first w a b _ o cache)
    simpa only [List.replicate_succ', List.append_assoc, List.singleton_append] using ih (true :: b) (some true)

private def columnPairValue (test : Bool → Bool → Bool) (order : Bool) (before between : ℕ)
    (row : Word) : Bool :=
  columnPairTest test order (row[before]?.getD false) (row[before + between + 1]?.getD false)

private theorem col_split_row (row : Word) (before between : ℕ) (h : before + between + 1 < row.length) :
    ∃ (pre : Word) (first : Bool) (gap : Word) (second : Bool) (tail : Word),
      row = pre ++ first :: (gap ++ second :: tail) ∧ pre.length = before ∧ gap.length = between := by
  have hBefore : before < row.length := by omega
  have hBetween : between < (row.drop (before + 1)).length := by rw [List.length_drop]; omega
  refine ⟨row.take before, row[before], (row.drop (before + 1)).take between, (row.drop (before + 1))[between],
    (row.drop (before + 1)).drop (between + 1), ?_, List.length_take_of_le hBefore.le,
    List.length_take_of_le hBetween.le⟩
  calc
    row = row.take before ++ row.drop before := (List.take_append_drop before row).symm
    _ = row.take before ++ row[before] :: row.drop (before + 1) := by
      rw [List.drop_eq_getElem_cons hBefore]
    _ = _ := by
      conv_lhs => rw [← List.take_append_drop between (row.drop (before + 1))]
      rw [List.drop_eq_getElem_cons hBetween]

private theorem col_pair_value_split (test : Bool → Bool → Bool) (order first second : Bool)
    (pre gap tail : Word) :
    columnPairValue test order pre.length gap.length (pre ++ first :: (gap ++ second :: tail)) =
      columnPairTest test order first second := by
  unfold columnPairValue
  rw [List.getElem?_append_right le_rfl,
    List.getElem?_append_right (show pre.length ≤ pre.length + gap.length + 1 by omega)]
  rw [Nat.sub_self, show pre.length + gap.length + 1 - pre.length = gap.length + 1 by omega]
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private def colRowCost (before between : ℕ) (row : Word) : ℕ :=
  row.length + before + between + 4

private theorem col_row_runs (test : Bool → Bool → Bool) (pre gap tail w o : Word)
    (order oldFirst first second : Bool) (cache : Option Bool) :
    (colRun test)^[colRowCost pre.length gap.length (pre ++ first :: (gap ++ second :: tail))]
      (some (colAt .nextRow cache order oldFirst (maskRowWord (pre ++ first :: (gap ++ second :: tail)) ++ w)
        (List.replicate pre.length true) (List.replicate gap.length true) [] [] o)) =
    some (colAt .nextRow none order first w (List.replicate pre.length true) (List.replicate gap.length true)
      [] [] (columnPairTest test order first second :: true :: o)) := by
  let a := List.replicate pre.length true
  let b := List.replicate gap.length true
  let rest := colCells gap ++ true :: second :: maskRowWord tail
  let out := columnPairTest test order first second :: true :: o
  have h₁ := col_skip_before_runs test pre first (rest ++ w) b [] o order oldFirst
  have h₂ := col_skip_between_runs test gap second (maskRowWord tail ++ w) a [] o order first (some first)
  have h₃ := col_skip_tail_runs test tail w a b out order first (some second)
  have h₄ := col_restore_before_runs test pre.length w [] b out order first (some false)
  have h₅ := col_restore_between_runs test gap.length w a [] out order first none
  simp only [List.append_nil] at h₁ h₂ h₄ h₅
  rw [show colRowCost pre.length gap.length (pre ++ first :: (gap ++ second :: tail)) =
    gap.length + 1 + (pre.length + 1) + (tail.length + 1) + (gap.length + 1) + (pre.length + 1) + 1 by
    simp only [colRowCost, List.length_append, List.length_cons]
    omega]
  rw [col_mask_split, List.append_assoc]
  change (colRun test)^[gap.length + 1 + (pre.length + 1) + (tail.length + 1) + (gap.length + 1) +
      (pre.length + 1) + 1]
      (some (colAt .nextRow cache order oldFirst (colCells pre ++ true :: first :: (rest ++ w)) a b [] [] o)) = _
  have hn : ∃ suffix, colCells pre ++ true :: first :: (rest ++ w) = true :: suffix := by
    cases pre with
    | nil => exact ⟨_, rfl⟩
    | cons bit pre => exact ⟨_, by rw [col_cells_cons, List.cons_append]⟩
  obtain ⟨suffix, hs⟩ := hn
  have hNext := col_next_row_bit test true order oldFirst suffix a b o cache
  rw [← hs] at hNext
  apply col_run_after hNext
  rw [Function.iterate_add_apply, h₁ (some true), Function.iterate_add_apply,
    show rest ++ w = colCells gap ++ true :: second :: (maskRowWord tail ++ w) by
      simp only [rest, List.append_assoc, List.cons_append],
    h₂, Function.iterate_add_apply, h₃, Function.iterate_add_apply, h₄]
  exact h₅

private def colRowsCost (before between : ℕ) (rows : List Word) : ℕ :=
  (rows.map (colRowCost before between)).sum

private theorem col_rows_runs (test : Bool → Bool → Bool) (rows : List Word) (before between : ℕ)
    (order oldFirst : Bool) (cache : Option Bool) (o : Word)
    (h : ∀ row ∈ rows, before + between + 1 < row.length) :
    ∃ first : Bool,
      (colRun test)^[colRowsCost before between rows + 1]
        (some (colAt .nextRow cache order oldFirst (maskMatrixWord rows)
          (List.replicate before true) (List.replicate between true) [] [] o)) =
        some (colAt .clearBefore none order first [] (List.replicate before true) (List.replicate between true)
          [] [] ((colCells (rows.map (columnPairValue test order before between))).reverse ++ o)) := by
  induction rows generalizing oldFirst cache o with
  | nil => exact ⟨oldFirst, col_next_row_end test order oldFirst _ _ o cache⟩
  | cons row rows ih =>
    have hr := h row List.mem_cons_self
    have ht (r : Word) (hm : r ∈ rows) := h r (List.mem_cons_of_mem row hm)
    obtain ⟨pre, first, gap, second, tail, rfl, rfl, rfl⟩ := col_split_row row before between hr
    let value := columnPairTest test order first second
    have hRow := col_row_runs test pre gap tail (maskMatrixWord rows) o order oldFirst first second cache
    obtain ⟨final, hTail⟩ := ih first none (value :: true :: o) ht
    refine ⟨final, ?_⟩
    rw [show colRowsCost pre.length gap.length ((pre ++ first :: (gap ++ second :: tail)) :: rows) + 1 =
      colRowsCost pre.length gap.length rows + 1 +
        colRowCost pre.length gap.length (pre ++ first :: (gap ++ second :: tail)) by
      simp only [colRowsCost, List.map_cons, List.sum_cons]
      omega]
    simp only [maskMatrixWord, List.flatMap_cons, List.map_cons, col_pair_value_split, colCells,
      List.cons_append, List.nil_append, List.reverse_cons, List.append_assoc]
    rw [Function.iterate_add_apply]
    exact (congrArg ((colRun test)^[colRowsCost pre.length gap.length rows + 1]) hRow).trans hTail

private theorem col_clear_before_runs (test : Bool → Bool → Bool) (a b o : Word)
    (order first : Bool) (cache : Option Bool) :
    (colRun test)^[a.length + 1] (some (colAt .clearBefore cache order first [] a b [] [] o)) =
      some (colAt .clearBetween none order first [] [] b [] [] o) := by
  induction a generalizing cache with
  | nil =>
    change some (TM2.stepAux (columnPairProgram test .clearBefore) _ _) = _
    simp only [columnPairProgram, colClear, colPop, TM2.stepAux, colRegisters, List.head?_nil, List.tail_nil,
      colHasBit, Option.isSome_none, Bool.cond_false, colGoto, col_set_before]
  | cons bit a ih =>
    have h : (columnPairTM test).step (colAt .clearBefore cache order first [] (bit :: a) b [] [] o) =
        some (colAt .clearBefore (some bit) order first [] a b [] [] o) := by
      change some (TM2.stepAux (columnPairProgram test .clearBefore) _ _) = _
      simp only [columnPairProgram, colClear, colPop, TM2.stepAux, colRegisters, List.head?_cons,
        List.tail_cons, colHasBit, Option.isSome_some, Bool.cond_true, colGoto, col_set_before]
    exact col_run_after h (ih (some bit))

private theorem col_clear_between_runs (test : Bool → Bool → Bool) (b o : Word)
    (order first : Bool) (cache : Option Bool) :
    (colRun test)^[b.length + 1] (some (colAt .clearBetween cache order first [] [] b [] [] o)) =
      some (colAt .print none order first [] [] [] [] [] (false :: o)) := by
  induction b generalizing cache with
  | nil =>
    change some (TM2.stepAux (columnPairProgram test .clearBetween) _ _) = _
    simp only [columnPairProgram, colClear, colPop, TM2.stepAux, colRegisters, List.head?_nil, List.tail_nil,
      colHasBit, Option.isSome_none, Bool.cond_false, colGoto, col_set_between, col_set_output]
  | cons bit b ih =>
    have h : (columnPairTM test).step (colAt .clearBetween cache order first [] [] (bit :: b) [] [] o) =
        some (colAt .clearBetween (some bit) order first [] [] b [] [] o) := by
      change some (TM2.stepAux (columnPairProgram test .clearBetween) _ _) = _
      simp only [columnPairProgram, colClear, colPop, TM2.stepAux, colRegisters, List.head?_cons,
        List.tail_cons, colHasBit, Option.isSome_some, Bool.cond_true, colGoto, col_set_between]
    exact col_run_after h (ih (some bit))

private theorem col_print_runs (test : Bool → Bool → Bool) (w o : Word) (order first : Bool)
    (cache : Option Bool) :
    (colRun test)^[o.length + 1] (some (colAt .print cache order first w [] [] [] [] o)) =
      some (haltList (columnPairTM test) (o.reverse ++ w)) := by
  induction o generalizing w cache with
  | nil =>
    change some (TM2.stepAux (columnPairProgram test .print) _ _) = _
    simp only [columnPairProgram, colTransfer, colPop, TM2.stepAux, colRegisters, List.head?_nil, List.tail_nil,
      colHasBit, Option.isSome_none, Bool.cond_false, col_set_output, List.reverse_nil, List.nil_append]
    have hs : (haltList (columnPairTM test) w).stk = colRegisters w [] [] [] [] [] := by
      funext k
      cases k <;> rfl
    exact congrArg (fun S => some (⟨none, (none, false, false), S⟩ : ColumnPairCfg)) hs.symm
  | cons bit o ih =>
    have h : (columnPairTM test).step (colAt .print cache order first w [] [] [] [] (bit :: o)) =
        some (colAt .print (some bit) order first (bit :: w) [] [] [] [] o) := by
      change some (TM2.stepAux (columnPairProgram test .print) _ _) = _
      simp only [columnPairProgram, colTransfer, colPop, TM2.stepAux, colRegisters, List.head?_cons,
        List.tail_cons, colHasBit, Option.isSome_some, Bool.cond_true, colBit, Option.getD_some, colGoto,
        col_set_wire, col_set_output]
    apply col_run_after h
    exact (ih (bit :: w) (some bit)).trans (by
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      rfl)

private theorem col_rows_cost_bound (rows : List Word) (before between : ℕ)
    (h : ∀ row ∈ rows, before + between + 1 < row.length) :
    colRowsCost before between rows ≤ 2 * (maskMatrixWord rows).length ∧
      rows.length ≤ (maskMatrixWord rows).length := by
  induction rows with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons row rows ih =>
    obtain ⟨hSteps, hCount⟩ := ih fun r hr => h r (List.mem_cons_of_mem row hr)
    have hRow := h row List.mem_cons_self
    change colRowCost before between row + colRowsCost before between rows ≤
      2 * (maskRowWord row ++ maskMatrixWord rows).length ∧
      (row :: rows).length ≤ (maskRowWord row ++ maskMatrixWord rows).length
    simp only [colRowCost, List.length_append, List.length_cons, mask_row_word_length]
    omega

private noncomputable def columnPairMachine (test : Bool → Bool → Bool) : PolyMachine where
  tm := columnPairTM test
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  timeBound := Polynomial.C 4 * Polynomial.X

/-- Run the test on the selected columns of every row, emitting one tagged row of
results. The time bound is linear in the encoded selectors and matrix. -/
private theorem column_pair_machine_computes (test : Bool → Bool → Bool) (order : Bool)
    (before between : ℕ) (rows : List Word) (h : ∀ row ∈ rows, before + between + 1 < row.length) :
    (columnPairMachine test).computes (columnPairWord order before between rows)
      (maskRowWord (rows.map (columnPairValue test order before between))) := by
  let w := columnPairWord order before between rows
  let a := List.replicate before true
  let b := List.replicate between true
  let results := rows.map (columnPairValue test order before between)
  let out := maskRowWord results
  let reverse := (colCells results).reverse
  let prep := between + 1 + (before + 1) + 1
  let steps := out.length + 1 + (between + 1) + (before + 1) + (colRowsCost before between rows + 1) + prep
  refine ⟨⟨⟨steps, ?_⟩, ?_⟩⟩
  · have h₁ := col_prepare test order before between rows
    obtain ⟨first, h₂⟩ := col_rows_runs test rows before between order false (some false) [] h
    rw [List.append_nil] at h₂
    have h₃ := col_clear_before_runs test a b reverse order first none
    have h₄ := col_clear_between_runs test b reverse order first none
    have h₅ := col_print_runs test [] (false :: reverse) order first none
    have ho : false :: reverse = out.reverse := by simp only [out, maskRowWord, List.reverse_append, reverse, colCells,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
    rw [show a.length = before from List.length_replicate] at h₃
    rw [show b.length = between from List.length_replicate] at h₄
    rw [ho, List.length_reverse, List.reverse_reverse, List.append_nil] at h₅
    change (colRun test)^[steps] (some (initList (columnPairTM test) (w.map (Equiv.refl Bool).symm))) =
      some (haltList (columnPairTM test) (out.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, steps]
    rw [Function.iterate_add_apply, h₁, Function.iterate_add_apply, h₂, Function.iterate_add_apply,
      h₃, Function.iterate_add_apply, h₄, ho]
    exact h₅
  · obtain ⟨hSteps, hCount⟩ := col_rows_cost_bound rows before between h
    have hIn : w.length = (maskMatrixWord rows).length + before + between + 3 := by
      simp only [w, columnPairWord, List.length_cons, List.length_append, List.length_replicate]
      omega
    have hOut : out.length = 2 * rows.length + 1 := by simp only [out, mask_row_word_length, results, List.length_map]
    simp only [columnPairMachine, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change steps ≤ 4 * w.length
    dsimp only [steps, prep]
    omega

private def shoreCoverageTest (inside outside : Bool) : Bool :=
  inside && !outside

private def shoreCoverageWord {n : ℕ} (z s : Fin n) (rows : List (Finset (Fin n))) : Word :=
  if z.val < s.val then
    columnPairWord false z.val (s.val - z.val - 1) (rows.map vertexMask)
  else
    columnPairWord true s.val (z.val - s.val - 1) (rows.map vertexMask)

private theorem vertex_mask_get {n : ℕ} (A : Finset (Fin n)) (v : Fin n) :
    (vertexMask A)[v.val]?.getD false = decide (v ∈ A) := by
  simp only [vertexMask, List.getElem?_ofFn, dite_eq_left v.isLt, Option.getD_some, Fin.eta]

private theorem shore_coverage_word_computes {n : ℕ} (z s : Fin n) (hzs : z ≠ s)
    (rows : List (Finset (Fin n))) :
    (columnPairMachine shoreCoverageTest).computes (shoreCoverageWord z s rows)
      (maskRowWord (rows.map fun A => decide (z ∈ A ∧ s ∉ A))) := by
  have run (first second : Fin n) (order : Bool) (hlt : first.val < second.val)
      (hTest : ∀ A : Finset (Fin n), columnPairTest shoreCoverageTest order
        (decide (first ∈ A)) (decide (second ∈ A)) = decide (z ∈ A ∧ s ∉ A)) :
      (columnPairMachine shoreCoverageTest).computes
        (columnPairWord order first.val (second.val - first.val - 1) (rows.map vertexMask))
        (maskRowWord (rows.map fun A => decide (z ∈ A ∧ s ∉ A))) := by
    have hIndex : first.val + (second.val - first.val - 1) + 1 = second.val := by omega
    have hBounds (row : Word) (hr : row ∈ rows.map vertexMask) :
        first.val + (second.val - first.val - 1) + 1 < row.length := by
      obtain ⟨A, _, rfl⟩ := List.mem_map.mp hr
      rw [hIndex, show (vertexMask A).length = n from List.length_ofFn]
      exact second.isLt
    have hOutput :
        (rows.map vertexMask).map (columnPairValue shoreCoverageTest order first.val (second.val - first.val - 1)) =
          rows.map (fun A => decide (z ∈ A ∧ s ∉ A)) := by
      simp only [List.map_map, Function.comp_def, columnPairValue, hIndex, vertex_mask_get, hTest]
    rw [← hOutput]
    exact column_pair_machine_computes shoreCoverageTest order first.val (second.val - first.val - 1)
      (rows.map vertexMask) hBounds
  have hTruth (A : Finset (Fin n)) :
      shoreCoverageTest (decide (z ∈ A)) (decide (s ∈ A)) = decide (z ∈ A ∧ s ∉ A) := by
    by_cases hz : z ∈ A <;> by_cases hs : s ∈ A <;> simp [shoreCoverageTest, hz, hs]
  unfold shoreCoverageWord
  split
  · rename_i hlt
    exact run z s false hlt hTruth
  · rename_i hle
    have hne : z.val ≠ s.val := fun he => hzs (Fin.ext he)
    exact run s z true (by omega) hTruth

private def pruningCoverageBatchWord {n : ℕ} (Z : Finset (Fin n)) (rows : List (Finset (Fin n))) : Word :=
  wordBatch ((slackFlowShorePairs Z).map fun p => shoreCoverageWord p.1 p.2 rows)

/-- Each row of the output records which candidate shores separate one
ordered pair crossing the target shore. -/
private theorem pruning_coverage_batch_computes {n : ℕ} (Z : Finset (Fin n)) (rows : List (Finset (Fin n))) :
    (batchMachine (columnPairMachine shoreCoverageTest)).computes (pruningCoverageBatchWord Z rows)
      (maskMatrixWord (pairCoverageRows Z rows)) := by
  let input (p : Fin n × Fin n) := shoreCoverageWord p.1 p.2 rows
  let output (p : Fin n × Fin n) := maskRowWord (rows.map fun A => decide (p.1 ∈ A ∧ p.2 ∉ A))
  let m := columnPairMachine shoreCoverageTest
  have h (ps : List (Fin n × Fin n)) (hp : ∀ p ∈ ps, p ∈ slackFlowShorePairs Z) :
      List.Forall₂ m.computes (ps.map input) (ps.map output) := by
    induction ps with
    | nil => exact .nil
    | cons p ps ih =>
      have hCross := (mem_slack_flow_shore_pairs Z (z := p.1) (s := p.2)).mp (hp p List.mem_cons_self)
      have hNe : p.1 ≠ p.2 := fun he => hCross.2 (he ▸ hCross.1)
      exact .cons (shore_coverage_word_computes p.1 p.2 hNe rows)
        (ih fun q hq => hp q (List.mem_cons_of_mem _ hq))
  simpa only [pruningCoverageBatchWord, input, output, maskMatrixWord, pairCoverageRows,
    List.flatten_eq_flatMap, List.flatMap_map, id_eq] using
    batch_machine_computes m ((slackFlowShorePairs Z).map input) ((slackFlowShorePairs Z).map output)
      (h (slackFlowShorePairs Z) fun _ hp => hp)

private def formatPruningBatch (potential : Word) (rows : List Word) (tasks : Word) : Word :=
  slackContextWord (retainedReportMetadata potential rows) (slackContextWord (List.replicate rows.length true) tasks)

private def formatPruningTasks (potential : Word) (rows : List Word) (coverage : Word)
    (allowed : List Word) (last : Word) : Word :=
  formatPruningBatch potential rows (wordBatch (pruneFoldTasksFromMasks coverage allowed last))

/-- The mode bit selects either a tagged row of inequalities or one bit
indicating that the reference differs from every row. -/
private def shoreCompareWord (reduce : Bool) (reference : Word) (rows : List Word) : Word :=
  reduce :: (maskRowWord reference ++ maskMatrixWord rows)

private inductive ShoreCompareRegister
  | wire | reference | saved | output
  deriving DecidableEq

private instance : Fintype ShoreCompareRegister where
  elems := {.wire, .reference, .saved, .output}
  complete k := by cases k <;> simp

private inductive ShoreComparePhase
  | readMode | readReference | restore | nextRow | compare | clearReference | print
  deriving DecidableEq

private instance : Fintype ShoreComparePhase where
  elems := {.readMode, .readReference, .restore, .nextRow, .compare, .clearReference, .print}
  complete p := by cases p <;> simp

-- The boolean pair tracks a mismatch in the current row and whether every
-- completed row differed. The last field holds the mode bit.
private abbrev ShoreCompareState := Option Bool × (Bool × Bool) × Bool
private abbrev ShoreCompareStmt :=
  TM2.Stmt (fun _ : ShoreCompareRegister => Bool) ShoreComparePhase ShoreCompareState
private abbrev ShoreCompareCfg :=
  TM2.Cfg (fun _ : ShoreCompareRegister => Bool) ShoreComparePhase ShoreCompareState

private def scGoto (p : ShoreComparePhase) : ShoreCompareStmt := .goto fun _ => p

private def scPop (k : ShoreCompareRegister) (q : ShoreCompareStmt) : ShoreCompareStmt :=
  .pop k (fun v bit => (bit, v.2)) q

private def scHasBit (v : ShoreCompareState) : Bool := v.1.isSome
private def scBit (v : ShoreCompareState) : Bool := v.1.getD false
private def scMismatch (v : ShoreCompareState) : Bool := v.2.1.1
private def scAllDistinct (v : ShoreCompareState) : Bool := v.2.1.2
private def scReduce (v : ShoreCompareState) : Bool := v.2.2

private def scReadRow (cell delimiter : ShoreCompareStmt) : ShoreCompareStmt :=
  scPop .wire (.branch scHasBit (.branch scBit (scPop .wire (.branch scHasBit cell .halt)) delimiter) .halt)

private def scSave : ShoreCompareStmt :=
  .pop .reference (fun v b => (b, (scMismatch v || (scBit v != b.getD false), scAllDistinct v), scReduce v))
    (.branch scHasBit (.push .saved scBit (scGoto .compare)) .halt)

private def scFinishRow : ShoreCompareStmt :=
  .load (fun v => (v.1, (scMismatch v, scAllDistinct v && scMismatch v), scReduce v))
    (.branch scReduce (scGoto .restore)
      (.push .output (fun _ => true) (.push .output scMismatch (scGoto .restore))))

private def shoreCompareProgram : ShoreComparePhase → ShoreCompareStmt
  | .readMode => .pop .wire (fun _ b => (b, (false, true), b.getD false))
    (.branch scHasBit (scGoto .readReference) .halt)
  | .readReference => scReadRow (.push .saved scBit (scGoto .readReference)) (scGoto .restore)
  | .restore => scPop .saved
    (.branch scHasBit (.push .reference scBit (scGoto .restore)) (scGoto .nextRow))
  | .nextRow => .peek .wire (fun v b => (b, (false, scAllDistinct v), scReduce v))
    (.branch scHasBit (scGoto .compare) (scGoto .clearReference))
  | .compare => scReadRow scSave scFinishRow
  | .clearReference => scPop .reference (.branch scHasBit (scGoto .clearReference)
    (.push .output (fun v => if scReduce v then scAllDistinct v else false) (scGoto .print)))
  | .print => scPop .output (.branch scHasBit (.push .wire scBit (scGoto .print))
    (.load (fun _ => (none, (false, true), false)) .halt))

private abbrev shoreCompareTM : FinTM2 where
  K := ShoreCompareRegister
  k₀ := .wire
  k₁ := .wire
  Γ := fun _ => Bool
  Λ := ShoreComparePhase
  main := .readMode
  σ := ShoreCompareState
  initialState := (none, (false, true), false)
  m := shoreCompareProgram

private def scRegisters (wire reference saved output : Word) : ShoreCompareRegister → Word
  | .wire => wire
  | .reference => reference
  | .saved => saved
  | .output => output

private theorem sc_set_wire (w r s o v : Word) :
    update (scRegisters w r s o) .wire v = scRegisters v r s o := by funext k; cases k <;> rfl
private theorem sc_set_reference (w r s o v : Word) :
    update (scRegisters w r s o) .reference v = scRegisters w v s o := by funext k; cases k <;> rfl
private theorem sc_set_saved (w r s o v : Word) :
    update (scRegisters w r s o) .saved v = scRegisters w r v o := by funext k; cases k <;> rfl
private theorem sc_set_output (w r s o v : Word) :
    update (scRegisters w r s o) .output v = scRegisters w r s v := by funext k; cases k <;> rfl

private abbrev scAt (p : ShoreComparePhase) (cache : Option Bool) (reduce mismatch distinct : Bool)
    (w r s o : Word) : ShoreCompareCfg :=
  ⟨some p, (cache, (mismatch, distinct), reduce), scRegisters w r s o⟩

private abbrev scRun : Option ShoreCompareCfg → Option ShoreCompareCfg :=
  fun c => c.bind shoreCompareTM.step

private theorem sc_run_after {a b c : ShoreCompareCfg} {n : ℕ}
    (hab : shoreCompareTM.step a = some b) (hbc : scRun^[n] (some b) = some c) :
    scRun^[n + 1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change scRun^[n] (shoreCompareTM.step a) = some c
  rwa [hab]

private theorem sc_read_mode (reduce : Bool) (w : Word) :
    shoreCompareTM.step (scAt .readMode none false false true (reduce :: w) [] [] []) =
      some (scAt .readReference (some reduce) reduce false true w [] [] []) := by
  change some (TM2.stepAux (shoreCompareProgram .readMode) _ _) = _
  simp only [shoreCompareProgram, TM2.stepAux, scRegisters, List.head?_cons, List.tail_cons, scHasBit,
    Option.isSome_some, Bool.cond_true, Option.getD_some, scGoto, sc_set_wire]

private theorem sc_read_reference_bit (bit reduce : Bool) (w s : Word) (cache : Option Bool) :
    shoreCompareTM.step (scAt .readReference cache reduce false true (true :: bit :: w) [] s []) =
      some (scAt .readReference (some bit) reduce false true w [] (bit :: s) []) := by
  change some (TM2.stepAux (shoreCompareProgram .readReference) _ _) = _
  simp only [shoreCompareProgram, scReadRow, scPop, TM2.stepAux, scRegisters, List.head?_cons,
    List.tail_cons, scHasBit, Option.isSome_some, Bool.cond_true, scBit, Option.getD_some, scGoto,
    sc_set_wire, sc_set_saved]

private theorem sc_read_reference_end (reduce : Bool) (w s : Word) (cache : Option Bool) :
    shoreCompareTM.step (scAt .readReference cache reduce false true (false :: w) [] s []) =
      some (scAt .restore (some false) reduce false true w [] s []) := by
  change some (TM2.stepAux (shoreCompareProgram .readReference) _ _) = _
  simp only [shoreCompareProgram, scReadRow, scPop, TM2.stepAux, scRegisters, List.head?_cons,
    List.tail_cons, scHasBit, Option.isSome_some, Bool.cond_true, Bool.cond_false, scBit,
    Option.getD_some, scGoto, sc_set_wire]

private theorem sc_read_reference_runs (reference w s : Word) (reduce : Bool) (cache : Option Bool) :
    scRun^[reference.length + 1] (some (scAt .readReference cache reduce false true
      (maskRowWord reference ++ w) [] s [])) =
      some (scAt .restore (some false) reduce false true w [] (reference.reverse ++ s) []) := by
  induction reference generalizing s cache with
  | nil => exact sc_read_reference_end reduce w s cache
  | cons bit reference ih =>
    change scRun^[reference.length + 1 + 1] (some (scAt .readReference cache reduce false true
      (true :: bit :: (maskRowWord reference ++ w)) [] s [])) = _
    apply sc_run_after (sc_read_reference_bit bit reduce _ s cache)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (bit :: s) (some bit)

private theorem sc_restore_bit (bit reduce mismatch distinct : Bool) (w r s o : Word) (cache : Option Bool) :
    shoreCompareTM.step (scAt .restore cache reduce mismatch distinct w r (bit :: s) o) =
      some (scAt .restore (some bit) reduce mismatch distinct w (bit :: r) s o) := by
  change some (TM2.stepAux (shoreCompareProgram .restore) _ _) = _
  simp only [shoreCompareProgram, scPop, TM2.stepAux, scRegisters, List.head?_cons, List.tail_cons,
    scHasBit, Option.isSome_some, Bool.cond_true, scBit, Option.getD_some, scGoto, sc_set_saved, sc_set_reference]

private theorem sc_restore_end (reduce mismatch distinct : Bool) (w r o : Word) (cache : Option Bool) :
    shoreCompareTM.step (scAt .restore cache reduce mismatch distinct w r [] o) =
      some (scAt .nextRow none reduce mismatch distinct w r [] o) := by
  change some (TM2.stepAux (shoreCompareProgram .restore) _ _) = _
  simp only [shoreCompareProgram, scPop, TM2.stepAux, scRegisters, List.head?_nil, List.tail_nil,
    scHasBit, Option.isSome_none, Bool.cond_false, scGoto, sc_set_saved]

private theorem sc_restore_runs (w r s o : Word) (reduce mismatch distinct : Bool) (cache : Option Bool) :
    scRun^[s.length + 1] (some (scAt .restore cache reduce mismatch distinct w r s o)) =
      some (scAt .nextRow none reduce mismatch distinct w (s.reverse ++ r) [] o) := by
  induction s generalizing r cache with
  | nil => exact sc_restore_end reduce mismatch distinct w r o cache
  | cons bit s ih =>
    change scRun^[s.length + 1 + 1] (some (scAt .restore cache reduce mismatch distinct w r (bit :: s) o)) = _
    apply sc_run_after (sc_restore_bit bit reduce mismatch distinct w r s o cache)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (bit :: r) (some bit)

private theorem sc_prepare (reduce : Bool) (reference : Word) (rows : List Word) :
    scRun^[reference.length + 1 + (reference.length + 1) + 1]
      (some (initList shoreCompareTM (shoreCompareWord reduce reference rows))) =
      some (scAt .nextRow none reduce false true (maskMatrixWord rows) reference [] []) := by
  let w := shoreCompareWord reduce reference rows
  have hi : initList shoreCompareTM w = scAt .readMode none false false true w [] [] [] := by
    have hs : (initList shoreCompareTM w).stk = scRegisters w [] [] [] := by funext k; cases k <;> rfl
    exact congrArg (fun S => (⟨some .readMode, (none, (false, true), false), S⟩ : ShoreCompareCfg)) hs
  rw [hi]
  apply sc_run_after (sc_read_mode reduce _)
  have h₁ := sc_read_reference_runs reference (maskMatrixWord rows) [] reduce (some reduce)
  have h₂ := sc_restore_runs (maskMatrixWord rows) [] reference.reverse [] reduce false true (some false)
  rw [List.append_nil] at h₁ h₂
  rw [List.length_reverse, List.reverse_reverse] at h₂
  rw [Function.iterate_add_apply, h₁]
  exact h₂

private def scAddFlag (reduce flag : Bool) (output : Word) : Word :=
  if reduce then output else flag :: true :: output

private theorem sc_compare_bit (bit key reduce mismatch distinct : Bool) (w r s o : Word) (cache : Option Bool) :
    shoreCompareTM.step (scAt .compare cache reduce mismatch distinct (true :: bit :: w) (key :: r) s o) =
      some (scAt .compare (some key) reduce (mismatch || (bit != key)) distinct w r (key :: s) o) := by
  change some (TM2.stepAux (shoreCompareProgram .compare) _ _) = _
  simp only [shoreCompareProgram, scReadRow, scSave, scPop, TM2.stepAux, scRegisters, List.head?_cons,
    List.tail_cons, scHasBit, Option.isSome_some, Bool.cond_true, scBit, Option.getD_some, scMismatch,
    scAllDistinct, scReduce, scGoto, sc_set_wire, sc_set_reference, sc_set_saved]

private theorem sc_compare_end (reduce mismatch distinct : Bool) (w s o : Word) (cache : Option Bool) :
    shoreCompareTM.step (scAt .compare cache reduce mismatch distinct (false :: w) [] s o) =
      some (scAt .restore (some false) reduce mismatch (distinct && mismatch) w [] s (scAddFlag reduce mismatch o)) := by
  cases reduce <;> change some (TM2.stepAux (shoreCompareProgram .compare) _ _) = _
  all_goals simp only [shoreCompareProgram, scReadRow, scFinishRow, scPop, TM2.stepAux, scRegisters,
    List.head?_cons, List.tail_cons, scHasBit, Option.isSome_some, Bool.cond_true, Bool.cond_false,
    scBit, Option.getD_some, scMismatch, scAllDistinct, scReduce, scGoto, sc_set_wire, sc_set_output,
    scAddFlag, Bool.false_eq_true, ite_true, ite_false]

private theorem sc_mismatch_cons (bit key mismatch : Bool) (row reference : Word) :
    ((mismatch || (bit != key)) || decide (row ≠ reference)) =
      (mismatch || decide (bit :: row ≠ key :: reference)) := by
  cases bit <;> cases key <;> cases mismatch <;> simp

private theorem sc_compare_runs (row reference w s o : Word) (reduce mismatch distinct : Bool) (cache : Option Bool)
    (h : row.length = reference.length) :
    let flag := mismatch || decide (row ≠ reference)
    scRun^[row.length + 1] (some (scAt .compare cache reduce mismatch distinct (maskRowWord row ++ w) reference s o)) =
      some (scAt .restore (some false) reduce flag (distinct && flag) w [] (reference.reverse ++ s)
        (scAddFlag reduce flag o)) := by
  induction row generalizing reference mismatch s cache with
  | nil =>
    have hr : reference = [] := List.length_eq_zero_iff.mp h.symm
    subst reference
    dsimp only
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.or_false, List.reverse_nil, List.nil_append]
    exact sc_compare_end reduce mismatch distinct w s o cache
  | cons bit row ih =>
    cases reference with
    | nil => simp at h
    | cons key reference =>
      intro flag
      change scRun^[row.length + 1 + 1] (some (scAt .compare cache reduce mismatch distinct
        (true :: bit :: (maskRowWord row ++ w)) (key :: reference) s o)) = _
      apply sc_run_after (sc_compare_bit bit key reduce mismatch distinct _ reference s o cache)
      have ht := ih reference (key :: s) (mismatch || (bit != key)) (some key) (by simpa only [List.length_cons, Nat.add_right_cancel_iff] using h)
      dsimp only at ht
      rw [sc_mismatch_cons bit key mismatch] at ht
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ht

private theorem sc_next_row_bit (bit reduce mismatch distinct : Bool) (w r o : Word) (cache : Option Bool) :
    shoreCompareTM.step (scAt .nextRow cache reduce mismatch distinct (bit :: w) r [] o) =
      some (scAt .compare (some bit) reduce false distinct (bit :: w) r [] o) := by
  change some (TM2.stepAux (shoreCompareProgram .nextRow) _ _) = _
  rfl

private theorem sc_next_row_end (reduce mismatch distinct : Bool) (r o : Word) (cache : Option Bool) :
    shoreCompareTM.step (scAt .nextRow cache reduce mismatch distinct [] r [] o) =
      some (scAt .clearReference none reduce false distinct [] r [] o) := by
  change some (TM2.stepAux (shoreCompareProgram .nextRow) _ _) = _
  rfl

private theorem sc_row_runs (row reference w o : Word) (reduce mismatch distinct : Bool) (cache : Option Bool)
    (h : row.length = reference.length) :
    let flag := decide (row ≠ reference)
    scRun^[2 * reference.length + 3] (some (scAt .nextRow cache reduce mismatch distinct
      (maskRowWord row ++ w) reference [] o)) =
      some (scAt .nextRow none reduce flag (distinct && flag) w reference [] (scAddFlag reduce flag o)) := by
  intro flag
  have hn : ∃ (marker : Bool) (suffix : Word), maskRowWord row ++ w = marker :: suffix := by
    cases row with
    | nil => exact ⟨false, w, rfl⟩
    | cons bit row => exact ⟨true, bit :: (maskRowWord row ++ w), rfl⟩
  obtain ⟨marker, suffix, he⟩ := hn
  have hNext := sc_next_row_bit marker reduce mismatch distinct suffix reference o cache
  rw [← he] at hNext
  rw [show 2 * reference.length + 3 = reference.length + 1 + (row.length + 1) + 1 by omega]
  apply sc_run_after hNext
  have hCompare := sc_compare_runs row reference w [] o reduce false distinct (some marker) h
  have hRestore := sc_restore_runs w [] reference.reverse (scAddFlag reduce flag o)
    reduce flag (distinct && flag) (some false)
  simp only [Bool.false_or, List.append_nil] at hCompare
  simp only [List.reverse_reverse, List.length_reverse, List.append_nil] at hRestore
  rw [Function.iterate_add_apply, hCompare]
  exact hRestore

private def scFlags (reference : Word) (rows : List Word) : Word :=
  rows.map fun row => decide (row ≠ reference)

private def scRowsOutput (reduce : Bool) (flags output : Word) : Word :=
  if reduce then output else (colCells flags).reverse ++ output

private theorem sc_rows_output_cons (reduce flag : Bool) (flags output : Word) :
    scRowsOutput reduce (flag :: flags) output = scRowsOutput reduce flags (scAddFlag reduce flag output) := by
  cases reduce <;> simp only [scRowsOutput, scAddFlag, Bool.false_eq_true, ite_false, ite_true,
    col_cells_cons, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

private theorem sc_rows_runs (rows : List Word) (reference output : Word) (reduce mismatch distinct : Bool)
    (cache : Option Bool) (h : ∀ row ∈ rows, row.length = reference.length) :
    let flags := scFlags reference rows
    scRun^[rows.length * (2 * reference.length + 3) + 1]
      (some (scAt .nextRow cache reduce mismatch distinct (maskMatrixWord rows) reference [] output)) =
      some (scAt .clearReference none reduce false (distinct && flags.all id) [] reference []
        (scRowsOutput reduce flags output)) := by
  induction rows generalizing cache mismatch distinct output with
  | nil =>
    have ho : scRowsOutput reduce [] output = output := by cases reduce <;> rfl
    dsimp only [scFlags]
    rw [List.map_nil, ho]
    simp only [List.length_nil, Nat.zero_mul, Nat.zero_add, List.all_nil, Bool.and_true]
    exact sc_next_row_end reduce mismatch distinct reference output cache
  | cons row rows ih =>
    have hr := h row List.mem_cons_self
    let flag := decide (row ≠ reference)
    have hRow := sc_row_runs row reference (maskMatrixWord rows) output reduce mismatch distinct cache hr
    have hRows := ih (scAddFlag reduce flag output) flag (distinct && flag) none
      (fun r hm => h r (List.mem_cons_of_mem row hm))
    have hCost : (row :: rows).length * (2 * reference.length + 3) + 1 =
        rows.length * (2 * reference.length + 3) + 1 + (2 * reference.length + 3) := by
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    change scRun^[(row :: rows).length * (2 * reference.length + 3) + 1]
      (some (scAt .nextRow cache reduce mismatch distinct (maskRowWord row ++ maskMatrixWord rows)
        reference [] output)) = _
    rw [hCost, Function.iterate_add_apply, hRow]
    simp only [scFlags, List.map_cons, List.all_cons, id_eq, sc_rows_output_cons]
    simpa only [Bool.and_assoc, flag, scFlags] using hRows

private theorem sc_clear_runs (r o : Word) (reduce distinct : Bool) (cache : Option Bool) :
    scRun^[r.length + 1] (some (scAt .clearReference cache reduce false distinct [] r [] o)) =
      some (scAt .print none reduce false distinct [] [] [] ((if reduce then distinct else false) :: o)) := by
  induction r generalizing cache with
  | nil =>
    change some (TM2.stepAux (shoreCompareProgram .clearReference) _ _) = _
    simp only [shoreCompareProgram, scPop, TM2.stepAux, scRegisters, List.head?_nil, List.tail_nil,
      scHasBit, Option.isSome_none, Bool.cond_false, scReduce, scAllDistinct, scGoto, sc_set_reference, sc_set_output]
    rfl
  | cons bit r ih =>
    have h : shoreCompareTM.step (scAt .clearReference cache reduce false distinct [] (bit :: r) [] o) =
        some (scAt .clearReference (some bit) reduce false distinct [] r [] o) := by
      change some (TM2.stepAux (shoreCompareProgram .clearReference) _ _) = _
      simp only [shoreCompareProgram, scPop, TM2.stepAux, scRegisters, List.head?_cons, List.tail_cons,
        scHasBit, Option.isSome_some, Bool.cond_true, scGoto, sc_set_reference]
    exact sc_run_after h (ih (some bit))

private theorem sc_print_runs (w o : Word) (reduce distinct : Bool) (cache : Option Bool) :
    scRun^[o.length + 1] (some (scAt .print cache reduce false distinct w [] [] o)) =
      some (haltList shoreCompareTM (o.reverse ++ w)) := by
  induction o generalizing w cache with
  | nil =>
    change some (TM2.stepAux (shoreCompareProgram .print) _ _) = _
    simp only [shoreCompareProgram, scPop, TM2.stepAux, scRegisters, List.head?_nil, List.tail_nil,
      scHasBit, Option.isSome_none, Bool.cond_false, sc_set_output, List.reverse_nil, List.nil_append]
    have hs : (haltList shoreCompareTM w).stk = scRegisters w [] [] [] := by
      funext k
      cases k <;> rfl
    exact congrArg (fun S => some (⟨none, (none, (false, true), false), S⟩ : ShoreCompareCfg)) hs.symm
  | cons bit o ih =>
    have h : shoreCompareTM.step (scAt .print cache reduce false distinct w [] [] (bit :: o)) =
        some (scAt .print (some bit) reduce false distinct (bit :: w) [] [] o) := by
      change some (TM2.stepAux (shoreCompareProgram .print) _ _) = _
      simp only [shoreCompareProgram, scPop, TM2.stepAux, scRegisters, List.head?_cons, List.tail_cons,
        scHasBit, Option.isSome_some, Bool.cond_true, scBit, Option.getD_some, scGoto, sc_set_output, sc_set_wire]
    apply sc_run_after h
    exact (ih (bit :: w) (some bit)).trans (by rw [List.reverse_cons, List.append_assoc, List.singleton_append]; rfl)

private def shoreCompareOutput (reduce : Bool) (flags : Word) : Word :=
  if reduce then [flags.all id] else maskRowWord flags

private noncomputable def shoreCompareMachine : PolyMachine where
  tm := shoreCompareTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  timeBound := Polynomial.C 5 * Polynomial.X

/-- Compare a reference mask against a table of the same width in linear
time. The reducing mode tests that the reference is absent from the table. -/
private theorem shore_compare_machine_computes (reduce : Bool) (reference : Word) (rows : List Word)
    (h : ∀ row ∈ rows, row.length = reference.length) :
    shoreCompareMachine.computes (shoreCompareWord reduce reference rows)
      (shoreCompareOutput reduce (scFlags reference rows)) := by
  let w := shoreCompareWord reduce reference rows
  let width := reference.length
  let flags := scFlags reference rows
  let out := shoreCompareOutput reduce flags
  let saved := scRowsOutput reduce flags []
  let prep := width + 1 + (width + 1) + 1
  let scan := rows.length * (2 * width + 3) + 1
  let steps := out.length + 1 + (width + 1) + scan + prep
  refine ⟨⟨⟨steps, ?_⟩, ?_⟩⟩
  · have h₁ := sc_prepare reduce reference rows
    have h₂ := sc_rows_runs rows reference [] reduce false true none h
    simp only [Bool.true_and] at h₂
    have h₃ := sc_clear_runs reference saved reduce (flags.all id) none
    have ho : (if reduce then flags.all id else false) :: saved = out.reverse := by
      cases reduce <;> simp only [saved, out, scRowsOutput, shoreCompareOutput, Bool.false_eq_true, ite_false, ite_true,
        maskRowWord, colCells, List.append_nil, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append]
    have h₄ := sc_print_runs [] out.reverse reduce (flags.all id) none
    rw [List.length_reverse, List.reverse_reverse, List.append_nil] at h₄
    change scRun^[steps] (some (initList shoreCompareTM (w.map (Equiv.refl Bool).symm))) =
      some (haltList shoreCompareTM (out.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, steps]
    rw [Function.iterate_add_apply, h₁, Function.iterate_add_apply, h₂, Function.iterate_add_apply, h₃, ho]
    exact h₄
  · have hMatrix : (maskMatrixWord rows).length = rows.length * (2 * width + 1) :=
      reach_matrix_word_length rows width h
    have hCount : rows.length ≤ (maskMatrixWord rows).length := by
      rw [hMatrix]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have hWork : rows.length * (2 * width + 3) ≤ 3 * (maskMatrixWord rows).length := by
      rw [hMatrix]
      calc
        _ ≤ rows.length * (3 * (2 * width + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have hOut : out.length ≤ 2 * rows.length + 1 := by
      cases reduce <;> simp only [out, shoreCompareOutput, Bool.false_eq_true, ite_false, ite_true,
        mask_row_word_length, flags, scFlags, List.length_map, List.length_cons, List.length_nil] <;> omega
    have hIn : w.length = 2 * width + 2 + (maskMatrixWord rows).length := by
      simp only [w, shoreCompareWord, List.length_cons, List.length_append, mask_row_word_length, width]
      omega
    simp only [shoreCompareMachine, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    change steps ≤ 5 * w.length
    dsimp only [steps, prep, scan]
    omega

private theorem vertex_mask_eq_iff {n : ℕ} (A B : Finset (Fin n)) : vertexMask A = vertexMask B ↔ A = B := by
  constructor
  · intro h
    simpa only [shore_mask_round_trip] using congrArg (shoreFromMask n) h
  · exact congrArg vertexMask

private theorem sc_flags_vertex_masks {n : ℕ} (A : Finset (Fin n)) (rows : List (Finset (Fin n))) :
    scFlags (vertexMask A) (rows.map vertexMask) = exceptShoreMask rows A := by
  simp only [scFlags, exceptShoreMask, List.map_map, Function.comp_def, ne_eq, vertex_mask_eq_iff]

private theorem all_except_shore_mask {n : ℕ} (A : Finset (Fin n)) (rows : List (Finset (Fin n))) :
    (exceptShoreMask rows A).all id = decide (A ∉ rows) := by
  apply Bool.eq_iff_iff.mpr
  simp only [exceptShoreMask, List.all_map, Function.comp_def, id_eq, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h hMem
    exact h A hMem rfl
  · intro h B hMem he
    subst B
    exact h hMem

private theorem shore_compare_masks_computes {n : ℕ} (reduce : Bool) (A : Finset (Fin n))
    (rows : List (Finset (Fin n))) :
    shoreCompareMachine.computes (shoreCompareWord reduce (vertexMask A) (rows.map vertexMask))
      (shoreCompareOutput reduce (exceptShoreMask rows A)) := by
  have h (row : Word) (hr : row ∈ rows.map vertexMask) : row.length = (vertexMask A).length := by
    obtain ⟨B, _, rfl⟩ := List.mem_map.mp hr
    exact (List.length_ofFn (f := fun v => decide (v ∈ B))).trans
      (List.length_ofFn (f := fun v => decide (v ∈ A))).symm
  simpa only [sc_flags_vertex_masks] using shore_compare_machine_computes reduce (vertexMask A) (rows.map vertexMask) h

private theorem shore_compare_absent_computes {n : ℕ} (A : Finset (Fin n)) (rows : List (Finset (Fin n))) :
    shoreCompareMachine.computes (shoreCompareWord true (vertexMask A) (rows.map vertexMask)) [decide (A ∉ rows)] := by
  simpa only [shoreCompareOutput, ite_true, all_except_shore_mask] using shore_compare_masks_computes true A rows

private def laterShoreJobs {n : ℕ} : List (Finset (Fin n)) → List Word
  | [] => []
  | A :: rest => shoreCompareWord true (vertexMask A) (rest.map vertexMask) :: laterShoreJobs rest

private def columnPairSelector (order : Bool) (before between : ℕ) : Word :=
  order :: (List.replicate before true ++ false :: (List.replicate between true ++ [false]))

private theorem column_pair_selector_append (order : Bool) (before between : ℕ) (rows : List Word) :
    columnPairSelector order before between ++ maskMatrixWord rows = columnPairWord order before between rows := by
  simp only [columnPairSelector, columnPairWord, List.cons_append, List.append_assoc, List.nil_append]

private def shoreCoverageSelector {n : ℕ} (z s : Fin n) : Word :=
  if z.val < s.val then columnPairSelector false z.val (s.val - z.val - 1)
  else columnPairSelector true s.val (z.val - s.val - 1)

private theorem shore_coverage_selector_append {n : ℕ} (z s : Fin n) (rows : List (Finset (Fin n))) :
    shoreCoverageSelector z s ++ maskMatrixWord (rows.map vertexMask) = shoreCoverageWord z s rows := by
  unfold shoreCoverageSelector shoreCoverageWord
  split <;> simp only [column_pair_selector_append, *]

private def pruningCoverageBroadcastInput {n : ℕ} (Z : Finset (Fin n)) (rows : List (Finset (Fin n))) : Word :=
  slackContextWord (maskMatrixWord (rows.map vertexMask))
    (wordBatch ((slackFlowShorePairs Z).map fun p => shoreCoverageSelector p.1 p.2))

/-- The pair selectors and the tagged table are sufficient input for the
coverage batch. The machine copies the table into every job. -/
private theorem pruning_coverage_broadcast_computes {n : ℕ} (Z : Finset (Fin n)) (rows : List (Finset (Fin n))) :
    sharedBatchMachine.computes (pruningCoverageBroadcastInput Z rows) (pruningCoverageBatchWord Z rows) := by
  simpa only [pruningCoverageBroadcastInput, sharedBatchWord, List.map_map, Function.comp_def,
    shore_coverage_selector_append, pruningCoverageBatchWord] using
    shared_batch_machine_computes (maskMatrixWord (rows.map vertexMask))
      ((slackFlowShorePairs Z).map fun p => shoreCoverageSelector p.1 p.2)

private def formatPruningTasksWithBatch (potential : Word) (rows : List Word) (trialBatch last : Word) : Word :=
  formatPruningBatch potential rows (trialBatch ++ batchEntryWord (pruneTrialTask [] last))

private theorem format_pruning_tasks_with_broadcast (potential : Word) (rows : List Word) (coverage : Word)
    (allowed : List Word) (last : Word) :
    formatPruningTasksWithBatch potential rows (sharedBatchWord coverage (allowed.map maskRowWord)) last =
      formatPruningTasks potential rows coverage allowed last := by
  simp only [formatPruningTasksWithBatch, sharedBatchWord, formatPruningTasks, pruneFoldTasksFromMasks,
    List.map_map, Function.comp_def, wordBatch, List.flatMap_append, List.flatMap_singleton]

end BoundedWeights.ExactLP
