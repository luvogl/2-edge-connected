module

public import Solution.Optimization.ExactLP.Slack.ShoreSelectors
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Slack.ShoreSelectors

/-! # Ordered pruning queries and their machine encoding -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset
open Function Turing

/-- The unary index locates the vertex on the inside of the shore. -/
private def selectorScanWord (source : ℕ) (target : Word) : Word :=
  List.replicate source true ++ false :: target

private def selectorsBefore (start : ℕ) : Word → List Word
  | [] => []
  | inside :: bits =>
    let later := selectorsBefore (start + 1) bits
    if inside then later else columnPairSelector true start bits.length :: later

private def selectorsAfter (source offset : ℕ) : Word → List Word
  | [] => []
  | inside :: bits =>
    let later := selectorsAfter source (offset + 1) bits
    if inside then later else columnPairSelector false source offset :: later

private inductive SelectorRegister
  | wire | earlier | distance | savedEarlier | savedDistance | output
  deriving DecidableEq

private instance : Fintype SelectorRegister where
  elems := {.wire, .earlier, .distance, .savedEarlier, .savedDistance, .output}
  complete k := by cases k <;> simp

private inductive SelectorControl
  | readSource | scanBefore | scanAfter | scanIndices | clearEarlier | clearDistance | print
  deriving DecidableEq

private instance : Fintype SelectorControl where
  elems := {.readSource, .scanBefore, .scanAfter, .scanIndices, .clearEarlier, .clearDistance, .print}
  complete p := by cases p <;> simp

private inductive SelectorMove
  | headerEarlier | headerDistance | bodyEarlier | bodyDistance | indexHeader | indexBody
  deriving DecidableEq

private instance : Fintype SelectorMove where
  elems := {.headerEarlier, .headerDistance, .bodyEarlier, .bodyDistance, .indexHeader, .indexBody}
  complete m := by cases m <;> simp

private abbrev SelectorPhase := SelectorControl ⊕ SelectorMove
private abbrev SelectorState := Option Bool × Bool
private abbrev SelectorStmt := TM2.Stmt (fun _ : SelectorRegister => Bool) SelectorPhase SelectorState
private abbrev SelectorCfg := TM2.Cfg (fun _ : SelectorRegister => Bool) SelectorPhase SelectorState

private def selGoto (p : SelectorPhase) : SelectorStmt := .goto fun _ => p
private def selPop (k : SelectorRegister) (q : SelectorStmt) : SelectorStmt := .pop k (fun v b => (b, v.2)) q
private def selHasBit (v : SelectorState) : Bool := v.1.isSome
private def selBit (v : SelectorState) : Bool := v.1.getD false
private def selOrder (v : SelectorState) : Bool := v.2
private def selPush (k : SelectorRegister) (bit : Bool) (q : SelectorStmt) : SelectorStmt :=
  .push k (fun _ => bit) q

private def selClear (k : SelectorRegister) (again next : SelectorControl) : SelectorStmt :=
  selPop k (.branch selHasBit (selGoto (.inl again)) (selGoto (.inl next)))

private def selectorControlProgram : SelectorControl → SelectorStmt
  | .readSource => selPop .wire (.branch selHasBit
      (.branch selBit (selPush .distance true (selGoto (.inl .readSource))) (selGoto (.inl .scanBefore))) .halt)
  | .scanBefore => selPop .distance (.branch selHasBit
      (.pop .wire (fun _ b => (b, true)) (.branch selHasBit
        (.branch selBit (selPush .earlier true (selGoto (.inl .scanBefore))) (selGoto (.inr .headerEarlier))) .halt))
      (.pop .wire (fun _ b => (b, false))
        (.branch selHasBit (.branch selBit (selGoto (.inl .scanAfter)) .halt) .halt)))
  | .scanAfter => .pop .wire (fun _ b => (b, false)) (.branch selHasBit
      (.branch selBit (selPush .distance true (selGoto (.inl .scanAfter))) (selGoto (.inr .headerEarlier)))
      (selGoto (.inl .clearEarlier)))
  | .scanIndices => selPop .wire (.branch selHasBit
      (.branch selBit (selGoto (.inr .indexHeader)) (selPush .earlier true (selGoto (.inl .scanIndices))))
      (selGoto (.inl .clearEarlier)))
  | .clearEarlier => selClear .earlier .clearEarlier .clearDistance
  | .clearDistance => selClear .distance .clearDistance .print
  | .print => selPop .output (.branch selHasBit (.push .wire selBit (selGoto (.inl .print))) .halt)

private def selMoveSource : SelectorMove → SelectorRegister
  | .headerEarlier | .indexHeader => .earlier
  | .headerDistance => .distance
  | .bodyEarlier | .indexBody => .savedEarlier
  | .bodyDistance => .savedDistance

private def selMoveDest : SelectorMove → SelectorRegister
  | .headerEarlier | .indexHeader => .savedEarlier
  | .headerDistance => .savedDistance
  | .bodyEarlier | .indexBody => .earlier
  | .bodyDistance => .distance

private def selMoveDone : SelectorMove → SelectorStmt
  | .headerEarlier => selGoto (.inr .headerDistance)
  | .headerDistance =>
    selPush .output true (selPush .output true (selPush .output true (selPush .output false
      (.push .output selOrder (selGoto (.inr .bodyEarlier))))))
  | .bodyEarlier => selPush .output false (selGoto (.inr .bodyDistance))
  | .bodyDistance => selPush .output false (.branch selOrder
      (selPush .earlier true (selGoto (.inl .scanBefore))) (selPush .distance true (selGoto (.inl .scanAfter))))
  | .indexHeader => selPush .output true (selPush .output false (selGoto (.inr .indexBody)))
  | .indexBody => selPush .output false (selPush .earlier true (selGoto (.inl .scanIndices)))

private def selectorMoveProgram (m : SelectorMove) : SelectorStmt :=
  selPop (selMoveSource m) (.branch selHasBit
    (selPush (selMoveDest m) true (selPush .output true (selGoto (.inr m)))) (selMoveDone m))

private def selectorProgram : SelectorPhase → SelectorStmt
  | .inl p => selectorControlProgram p
  | .inr m => selectorMoveProgram m

private abbrev selectorTMWithStart (start : SelectorControl) : FinTM2 where
  K := SelectorRegister
  k₀ := .wire
  k₁ := .wire
  Γ := fun _ => Bool
  Λ := SelectorPhase
  main := .inl start
  σ := SelectorState
  initialState := (none, false)
  m := selectorProgram

private abbrev selectorTM : FinTM2 :=
  selectorTMWithStart .readSource

private def selRegisters (wire earlier distance savedEarlier savedDistance output : Word) : SelectorRegister → Word
  | .wire => wire
  | .earlier => earlier
  | .distance => distance
  | .savedEarlier => savedEarlier
  | .savedDistance => savedDistance
  | .output => output

private theorem sel_set_wire (w a g sa sg o v : Word) :
    update (selRegisters w a g sa sg o) .wire v = selRegisters v a g sa sg o := by funext k; cases k <;> rfl
private theorem sel_set_earlier (w a g sa sg o v : Word) :
    update (selRegisters w a g sa sg o) .earlier v = selRegisters w v g sa sg o := by funext k; cases k <;> rfl
private theorem sel_set_distance (w a g sa sg o v : Word) :
    update (selRegisters w a g sa sg o) .distance v = selRegisters w a v sa sg o := by funext k; cases k <;> rfl
private theorem sel_set_saved_earlier (w a g sa sg o v : Word) :
    update (selRegisters w a g sa sg o) .savedEarlier v = selRegisters w a g v sg o := by funext k; cases k <;> rfl
private theorem sel_set_saved_distance (w a g sa sg o v : Word) :
    update (selRegisters w a g sa sg o) .savedDistance v = selRegisters w a g sa v o := by funext k; cases k <;> rfl
private theorem sel_set_output (w a g sa sg o v : Word) :
    update (selRegisters w a g sa sg o) .output v = selRegisters w a g sa sg v := by funext k; cases k <;> rfl

private abbrev selAt (phase : SelectorPhase) (cache : Option Bool) (order : Bool) (w a g sa sg o : Word) : SelectorCfg :=
  ⟨some phase, (cache, order), selRegisters w a g sa sg o⟩

private abbrev selRun : Option SelectorCfg → Option SelectorCfg := fun cfg => cfg.bind selectorTM.step

private theorem sel_run_after {a b c : SelectorCfg} {n : ℕ}
    (hab : selectorTM.step a = some b) (hbc : selRun^[n] (some b) = some c) :
    selRun^[n + 1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change selRun^[n] (selectorTM.step a) = some c
  rwa [hab]

private def selMoveAt (m : SelectorMove) (cache : Option Bool) (order : Bool) (w other src dst o : Word) : SelectorCfg :=
  match m with
  | .headerEarlier => selAt (.inr m) cache order w src other dst [] o
  | .headerDistance => selAt (.inr m) cache order w [] src other dst o
  | .bodyEarlier => selAt (.inr m) cache order w dst [] src other o
  | .bodyDistance => selAt (.inr m) cache order w other dst [] src o
  | .indexHeader => selAt (.inr m) cache order w src [] dst [] o
  | .indexBody => selAt (.inr m) cache order w dst [] src [] o

private theorem sel_move_bit (m : SelectorMove) (cache : Option Bool) (order : Bool) (w other src dst o : Word) :
    selectorTM.step (selMoveAt m cache order w other (true :: src) dst o) =
      some (selMoveAt m (some true) order w other src (true :: dst) (true :: o)) := by
  cases m
  all_goals
    change some (TM2.stepAux (selectorMoveProgram _) _ _) = _
    simp [selectorMoveProgram, selMoveAt, selMoveSource, selMoveDest, selPop, TM2.stepAux, selRegisters,
      selHasBit, selPush, selGoto, sel_set_earlier, sel_set_distance, sel_set_saved_earlier,
      sel_set_saved_distance, sel_set_output]

private theorem sel_move_runs (m : SelectorMove) (width : ℕ) (order : Bool) (w other dst o : Word) (cache : Option Bool) :
    selRun^[width] (some (selMoveAt m cache order w other (List.replicate width true) dst o)) =
      some (selMoveAt m (if width = 0 then cache else some true) order w other []
        (List.replicate width true ++ dst) (List.replicate width true ++ o)) := by
  induction width generalizing cache dst o with
  | zero => rfl
  | succ k ih =>
    apply sel_run_after (sel_move_bit m cache order w other _ dst o)
    rw [ite_eq_right (Nat.succ_ne_zero k)]
    simpa only [ite_self, List.replicate_succ', List.append_assoc, List.singleton_append] using
      ih (true :: dst) (true :: o) (some true)

private theorem sel_read_source_bit (bit : Bool) (w g : Word) (cache : Option Bool) :
    selectorTM.step (selAt (.inl .readSource) cache false (bit :: w) [] g [] [] []) =
      some (if bit then selAt (.inl .readSource) (some true) false w [] (true :: g) [] [] []
        else selAt (.inl .scanBefore) (some false) false w [] g [] [] []) := by
  cases bit <;> change some (TM2.stepAux (selectorControlProgram .readSource) _ _) = _
  all_goals
    simp only [selectorControlProgram, selPop, TM2.stepAux, selRegisters, List.head?_cons, List.tail_cons,
      selHasBit, Option.isSome_some, Bool.cond_true, Bool.cond_false, selBit, Option.getD_some, selPush, selGoto,
      sel_set_wire, sel_set_distance, Bool.false_eq_true, ite_true, ite_false]

private theorem sel_read_source_runs (width : ℕ) (w g : Word) (cache : Option Bool) :
    selRun^[width + 1] (some (selAt (.inl .readSource) cache false (selectorScanWord width w) [] g [] [] [])) =
      some (selAt (.inl .scanBefore) (some false) false w [] (List.replicate width true ++ g) [] [] []) := by
  induction width generalizing cache g with
  | zero => exact sel_read_source_bit false w g cache
  | succ k ih =>
    apply sel_run_after (sel_read_source_bit true (selectorScanWord k w) g cache)
    simpa only [ite_true, List.replicate_succ', List.append_assoc, List.singleton_append] using ih (true :: g) (some true)

private theorem sel_move_then (m : SelectorMove) (width : ℕ) (order : Bool) (w other dst o : Word)
    (cache : Option Bool) (final : SelectorCfg)
    (h : ∀ c, selectorTM.step (selMoveAt m c order w other [] (List.replicate width true ++ dst)
      (List.replicate width true ++ o)) = some final) :
    selRun^[width + 1] (some (selMoveAt m cache order w other (List.replicate width true) dst o)) = some final := by
  rw [Function.iterate_succ_apply', sel_move_runs]
  exact h _

private theorem sel_header_earlier_done (w a g o : Word) (order : Bool) (cache : Option Bool) :
    selectorTM.step (selAt (.inr .headerEarlier) cache order w [] g a [] o) =
      some (selAt (.inr .headerDistance) none order w [] g a [] o) := by
  change some (TM2.stepAux (selectorMoveProgram .headerEarlier) _ _) = _
  simp [selectorMoveProgram, selMoveSource, selMoveDone, selPop, TM2.stepAux, selRegisters,
    selHasBit, selGoto, sel_set_earlier]

private theorem sel_header_distance_done (w a g o : Word) (order : Bool) (cache : Option Bool) :
    selectorTM.step (selAt (.inr .headerDistance) cache order w [] [] a g o) =
      some (selAt (.inr .bodyEarlier) none order w [] [] a g (order :: false :: true :: true :: true :: o)) := by
  change some (TM2.stepAux (selectorMoveProgram .headerDistance) _ _) = _
  simp [selectorMoveProgram, selMoveSource, selMoveDone, selPop, TM2.stepAux, selRegisters,
    selHasBit, selPush, selOrder, selGoto, sel_set_distance, sel_set_output]

private theorem sel_body_earlier_done (w a g o : Word) (order : Bool) (cache : Option Bool) :
    selectorTM.step (selAt (.inr .bodyEarlier) cache order w a [] [] g o) =
      some (selAt (.inr .bodyDistance) none order w a [] [] g (false :: o)) := by
  change some (TM2.stepAux (selectorMoveProgram .bodyEarlier) _ _) = _
  simp [selectorMoveProgram, selMoveSource, selMoveDone, selPop, TM2.stepAux, selRegisters,
    selHasBit, selPush, selGoto, sel_set_saved_earlier, sel_set_output]

private theorem sel_body_distance_done (w a g o : Word) (order : Bool) (cache : Option Bool) :
    selectorTM.step (selAt (.inr .bodyDistance) cache order w a g [] [] o) =
      some (if order then selAt (.inl .scanBefore) none true w (true :: a) g [] [] (false :: o)
        else selAt (.inl .scanAfter) none false w a (true :: g) [] [] (false :: o)) := by
  cases order
  all_goals
    change some (TM2.stepAux (selectorMoveProgram .bodyDistance) _ _) = _
    simp [selectorMoveProgram, selMoveSource, selMoveDone, selPop, TM2.stepAux, selRegisters,
      selHasBit, selPush, selOrder, selGoto, sel_set_saved_distance, sel_set_output, sel_set_earlier, sel_set_distance]

private theorem batch_column_selector_reverse (order : Bool) (earlier distance : ℕ) (o : Word) :
    (batchEntryWord (columnPairSelector order earlier distance)).reverse ++ o =
      false :: (List.replicate distance true ++
        false :: (List.replicate earlier true ++ order :: false :: true :: true :: true ::
          (List.replicate distance true ++ (List.replicate earlier true ++ o)))) := by
  have hLength : (columnPairSelector order earlier distance).length = earlier + distance + 3 := by
    simp only [columnPairSelector, List.length_cons, List.length_append, List.length_replicate, List.length_nil]
    omega
  rw [show batchEntryWord (columnPairSelector order earlier distance) =
    List.replicate (earlier + distance + 3) true ++ false :: columnPairSelector order earlier distance by
    simp only [batchEntryWord, hLength]]
  simp only [columnPairSelector, List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_replicate,
    List.nil_append, List.append_assoc, List.cons_append, List.replicate_add]
  rfl

private def selEmitCost (earlier distance : ℕ) : ℕ := 2 * (earlier + distance) + 4

private theorem sel_emit_runs (order : Bool) (earlier distance : ℕ) (w o : Word) (cache : Option Bool) :
    let next := (batchEntryWord (columnPairSelector order earlier distance)).reverse ++ o
    selRun^[selEmitCost earlier distance]
      (some (selAt (.inr .headerEarlier) cache order w (List.replicate earlier true)
        (List.replicate distance true) [] [] o)) =
      some (if order then selAt (.inl .scanBefore) none true w (List.replicate (earlier + 1) true)
        (List.replicate distance true) [] [] next
      else selAt (.inl .scanAfter) none false w (List.replicate earlier true)
        (List.replicate (distance + 1) true) [] [] next) := by
  intro next
  let a := List.replicate earlier true
  let g := List.replicate distance true
  let header := order :: false :: true :: true :: true :: (g ++ (a ++ o))
  have h₁ := sel_move_then .headerEarlier earlier order w g [] o cache
    (selAt (.inr .headerDistance) none order w [] g a [] (a ++ o)) (fun c => by
      simpa only [selMoveAt, List.append_nil] using sel_header_earlier_done w a g (a ++ o) order c)
  have h₂ := sel_move_then .headerDistance distance order w a [] (a ++ o) none
    (selAt (.inr .bodyEarlier) none order w [] [] a g header) (fun c => by
      simpa only [selMoveAt, List.append_nil] using sel_header_distance_done w a g (g ++ (a ++ o)) order c)
  have h₃ := sel_move_then .bodyEarlier earlier order w g [] header none
    (selAt (.inr .bodyDistance) none order w a [] [] g (false :: (a ++ header))) (fun c => by
      simpa only [selMoveAt, List.append_nil] using sel_body_earlier_done w a g (a ++ header) order c)
  have h₄ := sel_move_then .bodyDistance distance order w a [] (false :: (a ++ header)) none
    (if order then selAt (.inl .scanBefore) none true w (true :: a) g [] []
      (false :: (g ++ false :: (a ++ header)))
    else selAt (.inl .scanAfter) none false w a (true :: g) [] []
      (false :: (g ++ false :: (a ++ header)))) (fun c => by
      simpa only [selMoveAt, List.append_nil] using sel_body_distance_done w a g (g ++ false :: (a ++ header)) order c)
  have ho : next = false :: (g ++ false :: (a ++ header)) := batch_column_selector_reverse order earlier distance o
  rw [show selEmitCost earlier distance = distance + 1 + (earlier + 1) + (distance + 1) + (earlier + 1) by
    unfold selEmitCost
    omega]
  simp only [selMoveAt] at h₁ h₂ h₃ h₄
  change selRun^[_] (some (selAt (.inr .headerEarlier) cache order w a g [] [] o)) = _
  rw [Function.iterate_add_apply, h₁, Function.iterate_add_apply, h₂, Function.iterate_add_apply, h₃, ho]
  exact h₄

private theorem sel_scan_before_bit (bit order : Bool) (w a g o : Word) (cache : Option Bool) :
    selectorTM.step (selAt (.inl .scanBefore) cache order (bit :: w) a (true :: g) [] [] o) =
      some (if bit then selAt (.inl .scanBefore) (some true) true w (true :: a) g [] [] o
        else selAt (.inr .headerEarlier) (some false) true w a g [] [] o) := by
  cases bit
  all_goals
    change some (TM2.stepAux (selectorControlProgram .scanBefore) _ _) = _
    simp [selectorControlProgram, selPop, selHasBit, selBit, selPush, selGoto, TM2.stepAux, selRegisters,
      sel_set_distance, sel_set_wire, sel_set_earlier]

private theorem sel_scan_source (order : Bool) (w a o : Word) (cache : Option Bool) :
    selectorTM.step (selAt (.inl .scanBefore) cache order (true :: w) a [] [] [] o) =
      some (selAt (.inl .scanAfter) (some true) false w a [] [] [] o) := by
  change some (TM2.stepAux (selectorControlProgram .scanBefore) _ _) = _
  simp [selectorControlProgram, selPop, selHasBit, selBit, selGoto, TM2.stepAux, selRegisters,
    sel_set_distance, sel_set_wire]

private theorem sel_scan_after_bit (bit order : Bool) (w a g o : Word) (cache : Option Bool) :
    selectorTM.step (selAt (.inl .scanAfter) cache order (bit :: w) a g [] [] o) =
      some (if bit then selAt (.inl .scanAfter) (some true) false w a (true :: g) [] [] o
        else selAt (.inr .headerEarlier) (some false) false w a g [] [] o) := by
  cases bit
  all_goals
    change some (TM2.stepAux (selectorControlProgram .scanAfter) _ _) = _
    simp [selectorControlProgram, selHasBit, selBit, selPush, selGoto, TM2.stepAux, selRegisters,
      sel_set_distance, sel_set_wire]

private theorem sel_scan_after_end (order : Bool) (a g o : Word) (cache : Option Bool) :
    selectorTM.step (selAt (.inl .scanAfter) cache order [] a g [] [] o) =
      some (selAt (.inl .clearEarlier) none false [] a g [] [] o) := by
  change some (TM2.stepAux (selectorControlProgram .scanAfter) _ _) = _
  simp [selectorControlProgram, selHasBit, selGoto, TM2.stepAux, selRegisters, sel_set_wire]

private def selBeforeCost (start : ℕ) : Word → ℕ
  | [] => 1
  | bit :: bits =>
    selBeforeCost (start + 1) bits + if bit then 1 else selEmitCost start bits.length + 1

private def selAfterCost (source gap : ℕ) : Word → ℕ
  | [] => 1
  | bit :: bits =>
    selAfterCost source (gap + 1) bits + if bit then 1 else selEmitCost source gap + 1

private theorem sel_scan_before_runs (bits post : Word) (start : ℕ) (o : Word) (order : Bool) (cache : Option Bool) :
    selRun^[selBeforeCost start bits] (some (selAt (.inl .scanBefore) cache order (bits ++ true :: post)
      (List.replicate start true) (List.replicate bits.length true) [] [] o)) =
      some (selAt (.inl .scanAfter) (some true) false post (List.replicate (start + bits.length) true)
        [] [] [] ((wordBatch (selectorsBefore start bits)).reverse ++ o)) := by
  induction bits generalizing start o order cache with
  | nil => exact sel_scan_source order post (List.replicate start true) o cache
  | cons bit bits ih =>
    let a := List.replicate start true
    let g := List.replicate bits.length true
    let rest := bits ++ true :: post
    have hSize : start + (bit :: bits).length = start + 1 + bits.length := by
      simp only [List.length_cons]
      omega
    have hStep := sel_scan_before_bit bit order rest a g o cache
    rw [hSize]
    cases bit
    · let entry := batchEntryWord (columnPairSelector true start bits.length)
      have hEmit := sel_emit_runs true start bits.length rest o (some false)
      simp only [Bool.false_eq_true, ite_false] at hStep
      simp only [ite_true] at hEmit
      simp only [selBeforeCost, selectorsBefore, Bool.false_eq_true, ite_false, List.cons_append,
        List.length_cons, List.replicate_succ]
      rw [Function.iterate_add_apply, sel_run_after hStep hEmit]
      change _ = some (selAt (.inl .scanAfter) (some true) false post
        (List.replicate (start + 1 + bits.length) true) [] [] []
        ((entry ++ wordBatch (selectorsBefore (start + 1) bits)).reverse ++ o))
      rw [List.reverse_append, List.append_assoc]
      exact ih (start + 1) (entry.reverse ++ o) true none
    · simp only [ite_true] at hStep
      simp only [selBeforeCost, selectorsBefore, ite_true, List.cons_append, List.length_cons, List.replicate_succ]
      exact sel_run_after hStep (ih (start + 1) o true (some true))

private theorem sel_scan_after_runs (bits : Word) (source gap : ℕ) (o : Word) (order : Bool) (cache : Option Bool) :
    selRun^[selAfterCost source gap bits] (some (selAt (.inl .scanAfter) cache order bits
      (List.replicate source true) (List.replicate gap true) [] [] o)) =
      some (selAt (.inl .clearEarlier) none false [] (List.replicate source true)
        (List.replicate (gap + bits.length) true) [] [] ((wordBatch (selectorsAfter source gap bits)).reverse ++ o)) := by
  induction bits generalizing gap o order cache with
  | nil => exact sel_scan_after_end order (List.replicate source true) (List.replicate gap true) o cache
  | cons bit bits ih =>
    let a := List.replicate source true
    let g := List.replicate gap true
    have hSize : gap + (bit :: bits).length = gap + 1 + bits.length := by
      simp only [List.length_cons]
      omega
    have hStep := sel_scan_after_bit bit order bits a g o cache
    rw [hSize]
    cases bit
    · let entry := batchEntryWord (columnPairSelector false source gap)
      have hEmit := sel_emit_runs false source gap bits o (some false)
      simp only [Bool.false_eq_true, ite_false] at hStep hEmit
      simp only [selAfterCost, selectorsAfter, Bool.false_eq_true, ite_false]
      rw [Function.iterate_add_apply, sel_run_after hStep hEmit]
      change _ = some (selAt (.inl .clearEarlier) none false [] (List.replicate source true)
        (List.replicate (gap + 1 + bits.length) true) [] []
        ((entry ++ wordBatch (selectorsAfter source (gap + 1) bits)).reverse ++ o))
      rw [List.reverse_append, List.append_assoc]
      exact ih (gap + 1) (entry.reverse ++ o) false none
    · simp only [ite_true] at hStep
      simp only [selAfterCost, selectorsAfter, ite_true]
      exact sel_run_after hStep (ih (gap + 1) o false (some true))

private theorem sel_clear_earlier_runs (a g o : Word) (cache : Option Bool) :
    selRun^[a.length + 1] (some (selAt (.inl .clearEarlier) cache false [] a g [] [] o)) =
      some (selAt (.inl .clearDistance) none false [] [] g [] [] o) := by
  induction a generalizing cache with
  | nil =>
    change some (TM2.stepAux (selectorControlProgram .clearEarlier) _ _) = _
    simp [selectorControlProgram, selClear, selPop, selHasBit, selGoto, TM2.stepAux, selRegisters, sel_set_earlier]
  | cons bit a ih =>
    have h : selectorTM.step (selAt (.inl .clearEarlier) cache false [] (bit :: a) g [] [] o) =
        some (selAt (.inl .clearEarlier) (some bit) false [] a g [] [] o) := by
      change some (TM2.stepAux (selectorControlProgram .clearEarlier) _ _) = _
      simp [selectorControlProgram, selClear, selPop, selHasBit, selGoto, TM2.stepAux, selRegisters, sel_set_earlier]
    exact sel_run_after h (ih (some bit))

private theorem sel_clear_distance_runs (g o : Word) (cache : Option Bool) :
    selRun^[g.length + 1] (some (selAt (.inl .clearDistance) cache false [] [] g [] [] o)) =
      some (selAt (.inl .print) none false [] [] [] [] [] o) := by
  induction g generalizing cache with
  | nil =>
    change some (TM2.stepAux (selectorControlProgram .clearDistance) _ _) = _
    simp [selectorControlProgram, selClear, selPop, selHasBit, selGoto, TM2.stepAux, selRegisters, sel_set_distance]
  | cons bit g ih =>
    have h : selectorTM.step (selAt (.inl .clearDistance) cache false [] [] (bit :: g) [] [] o) =
        some (selAt (.inl .clearDistance) (some bit) false [] [] g [] [] o) := by
      change some (TM2.stepAux (selectorControlProgram .clearDistance) _ _) = _
      simp [selectorControlProgram, selClear, selPop, selHasBit, selGoto, TM2.stepAux, selRegisters, sel_set_distance]
    exact sel_run_after h (ih (some bit))

private theorem sel_print_runs (w o : Word) (cache : Option Bool) :
    selRun^[o.length + 1] (some (selAt (.inl .print) cache false w [] [] [] [] o)) =
      some (haltList selectorTM (o.reverse ++ w)) := by
  induction o generalizing w cache with
  | nil =>
    change some (TM2.stepAux (selectorControlProgram .print) _ _) = _
    simp only [selectorControlProgram, selPop, TM2.stepAux, selRegisters, List.head?_nil, List.tail_nil,
      selHasBit, Option.isSome_none, Bool.cond_false, sel_set_output, List.reverse_nil, List.nil_append]
    have hs : (haltList selectorTM w).stk = selRegisters w [] [] [] [] [] := by
      funext k
      cases k <;> rfl
    exact congrArg (fun S => some (⟨none, (none, false), S⟩ : SelectorCfg)) hs.symm
  | cons bit o ih =>
    have h : selectorTM.step (selAt (.inl .print) cache false w [] [] [] [] (bit :: o)) =
        some (selAt (.inl .print) (some bit) false (bit :: w) [] [] [] [] o) := by
      change some (TM2.stepAux (selectorControlProgram .print) _ _) = _
      simp [selectorControlProgram, selPop, TM2.stepAux, selRegisters, selHasBit, selBit, selGoto,
        sel_set_wire, sel_set_output]
    apply sel_run_after h
    exact (ih (bit :: w) (some bit)).trans (by rw [List.reverse_cons, List.append_assoc, List.singleton_append]; rfl)

private theorem batch_column_selector_length (order : Bool) (earlier distance : ℕ) :
    (batchEntryWord (columnPairSelector order earlier distance)).length = 2 * (earlier + distance) + 7 := by
  simp only [batch_entry_word_length, columnPairSelector, List.length_cons, List.length_append,
    List.length_replicate, List.length_nil]
  omega

private theorem sel_before_bounds (bits : Word) (start : ℕ) :
    let span := 2 * (start + bits.length) + 7
    selBeforeCost start bits ≤ bits.length * span + 1 ∧
      (wordBatch (selectorsBefore start bits)).length ≤ bits.length * span := by
  induction bits generalizing start with
  | nil => simp [selBeforeCost, selectorsBefore, wordBatch]
  | cons bit bits ih =>
    have he : start + (bit :: bits).length = start + 1 + bits.length := by simp only [List.length_cons]; omega
    obtain ⟨hTime, hLength⟩ := ih (start + 1)
    dsimp only
    rw [he]
    cases bit
    · simp only [selBeforeCost, selectorsBefore, Bool.false_eq_true, ite_false, selEmitCost,
        List.length_cons, Nat.add_mul, Nat.one_mul]
      rw [show wordBatch (columnPairSelector true start bits.length :: selectorsBefore (start + 1) bits) =
        batchEntryWord (columnPairSelector true start bits.length) ++
          wordBatch (selectorsBefore (start + 1) bits) from rfl, List.length_append, batch_column_selector_length]
      omega
    · simp only [selBeforeCost, selectorsBefore, ite_true, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private theorem sel_after_bounds (bits : Word) (source gap : ℕ) :
    let span := 2 * (source + gap + bits.length) + 7
    selAfterCost source gap bits ≤ bits.length * span + 1 ∧
      (wordBatch (selectorsAfter source gap bits)).length ≤ bits.length * span := by
  induction bits generalizing gap with
  | nil => simp [selAfterCost, selectorsAfter, wordBatch]
  | cons bit bits ih =>
    have he : source + gap + (bit :: bits).length = source + (gap + 1) + bits.length := by
      simp only [List.length_cons]
      omega
    obtain ⟨hTime, hLength⟩ := ih (gap + 1)
    dsimp only
    rw [he]
    cases bit
    · simp only [selAfterCost, selectorsAfter, Bool.false_eq_true, ite_false, selEmitCost,
        List.length_cons, Nat.add_mul, Nat.one_mul]
      rw [show wordBatch (columnPairSelector false source gap :: selectorsAfter source (gap + 1) bits) =
        batchEntryWord (columnPairSelector false source gap) ++
          wordBatch (selectorsAfter source (gap + 1) bits) from rfl, List.length_append, batch_column_selector_length]
      omega
    · simp only [selAfterCost, selectorsAfter, ite_true, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private noncomputable def selectorScanMachine : PolyMachine where
  tm := selectorTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  timeBound := Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 17 * Polynomial.X + Polynomial.C 6

/-- For one marked inside vertex, emit the selector for each outside
vertex in increasing index order. -/
private theorem selector_scan_machine_computes (before after : Word) :
    selectorScanMachine.computes (selectorScanWord before.length (before ++ true :: after))
      (wordBatch (selectorsBefore 0 before ++ selectorsAfter before.length 0 after)) := by
  let w := selectorScanWord before.length (before ++ true :: after)
  let pre := wordBatch (selectorsBefore 0 before)
  let post := wordBatch (selectorsAfter before.length 0 after)
  let out := wordBatch (selectorsBefore 0 before ++ selectorsAfter before.length 0 after)
  let steps := out.length + 1 + (after.length + 1) + (before.length + 1) + selAfterCost before.length 0 after +
    selBeforeCost 0 before + (before.length + 1)
  have hout : out = pre ++ post := List.flatMap_append
  refine ⟨⟨⟨steps, ?_⟩, ?_⟩⟩
  · have hi : initList selectorTM w = selAt (.inl .readSource) none false w [] [] [] [] [] := by
      have hs : (initList selectorTM w).stk = selRegisters w [] [] [] [] [] := by funext k; cases k <;> rfl
      exact congrArg (fun S => (⟨some (.inl .readSource), (none, false), S⟩ : SelectorCfg)) hs
    have h₁ := sel_read_source_runs before.length (before ++ true :: after) [] none
    have h₂ := sel_scan_before_runs before after 0 [] false (some false)
    have h₃ := sel_scan_after_runs after before.length 0 pre.reverse false (some true)
    have h₄ := sel_clear_earlier_runs (List.replicate before.length true) (List.replicate after.length true) out.reverse none
    have h₅ := sel_clear_distance_runs (List.replicate after.length true) out.reverse none
    have h₆ := sel_print_runs [] out.reverse none
    have ho : post.reverse ++ pre.reverse = out.reverse := by rw [hout, List.reverse_append]
    simp only [List.append_nil] at h₁ h₂
    simp only [Nat.zero_add, List.replicate_zero] at h₂ h₃
    simp only [pre, post] at ho h₃
    rw [ho] at h₃
    simp only [List.length_replicate] at h₄ h₅
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h₆
    change selRun^[steps] (some (initList selectorTM (w.map (Equiv.refl Bool).symm))) =
      some (haltList selectorTM (out.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, steps, hi]
    rw [Function.iterate_add_apply, h₁, Function.iterate_add_apply, h₂, Function.iterate_add_apply, h₃,
      Function.iterate_add_apply, h₄, Function.iterate_add_apply, h₅]
    exact h₆
  · have hIn : w.length = 2 * before.length + after.length + 2 := by
      simp only [w, selectorScanWord, List.length_append, List.length_cons, List.length_replicate]
      omega
    let span := 2 * w.length + 7
    obtain ⟨hp, hpLen⟩ := sel_before_bounds before 0
    obtain ⟨hq, hqLen⟩ := sel_after_bounds after before.length 0
    change pre.length ≤ before.length * (2 * (0 + before.length) + 7) at hpLen
    change post.length ≤ after.length * (2 * (before.length + 0 + after.length) + 7) at hqLen
    have hpBound : before.length * (2 * (0 + before.length) + 7) ≤ before.length * span :=
      Nat.mul_le_mul_left _ (by dsimp only [span]; omega)
    have hqBound : after.length * (2 * (before.length + 0 + after.length) + 7) ≤ after.length * span :=
      Nat.mul_le_mul_left _ (by dsimp only [span]; omega)
    have hWidth : (before.length + after.length) * span ≤ w.length * span :=
      Nat.mul_le_mul_right _ (by omega)
    have hPoly : w.length * span = 2 * w.length ^ 2 + 7 * w.length := by dsimp only [span]; ring
    rw [Nat.add_mul, hPoly] at hWidth
    have hOut : out.length = pre.length + post.length := by rw [hout, List.length_append]
    simp only [selectorScanMachine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    change steps ≤ 4 * w.length ^ 2 + 17 * w.length + 6
    dsimp only [steps]
    omega

private def insideIndexWords (start : ℕ) : Word → List Word
  | [] => []
  | bit :: bits =>
    let later := insideIndexWords (start + 1) bits
    if bit then shoreSelectorIndex start :: later else later

private theorem sel_index_header_done (w ticks out : Word) (cache : Option Bool) :
    selectorTM.step (selAt (.inr .indexHeader) cache false w [] [] ticks [] out) =
      some (selAt (.inr .indexBody) none false w [] [] ticks [] (false :: true :: out)) := by
  change some (TM2.stepAux (selectorMoveProgram .indexHeader) _ _) = _
  simp [selectorMoveProgram, selMoveSource, selMoveDone, selPop, selHasBit, selPush, selGoto,
    TM2.stepAux, selRegisters, sel_set_earlier, sel_set_output]

private theorem sel_index_body_done (w ticks out : Word) (cache : Option Bool) :
    selectorTM.step (selAt (.inr .indexBody) cache false w ticks [] [] [] out) =
      some (selAt (.inl .scanIndices) none false w (true :: ticks) [] [] [] (false :: out)) := by
  change some (TM2.stepAux (selectorMoveProgram .indexBody) _ _) = _
  simp [selectorMoveProgram, selMoveSource, selMoveDone, selPop, selHasBit, selPush, selGoto,
    TM2.stepAux, selRegisters, sel_set_saved_earlier, sel_set_output, sel_set_earlier]

private theorem batch_shore_index_length (i : ℕ) : (batchEntryWord (shoreSelectorIndex i)).length = 2 * i + 3 := by
  simp only [batch_entry_word_length, shoreSelectorIndex, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]
  omega

private theorem sel_index_emit_runs (i : ℕ) (w out : Word) (cache : Option Bool) :
    selRun^[i + 1 + (i + 1)]
      (some (selAt (.inr .indexHeader) cache false w (List.replicate i true) [] [] [] out)) =
      some (selAt (.inl .scanIndices) none false w (List.replicate (i + 1) true) [] [] []
        ((batchEntryWord (shoreSelectorIndex i)).reverse ++ out)) := by
  let ticks := List.replicate i true
  let header := false :: true :: (ticks ++ out)
  have h₁ := sel_move_then .indexHeader i false w [] [] out cache
    (selAt (.inr .indexBody) none false w [] [] ticks [] header)
    (fun c => by simpa only [selMoveAt, List.append_nil, header] using sel_index_header_done w ticks (ticks ++ out) c)
  have h₂ := sel_move_then .indexBody i false w [] [] header none
    (selAt (.inl .scanIndices) none false w (true :: ticks) [] [] [] (false :: (ticks ++ header)))
    (fun c => by simpa only [selMoveAt, List.append_nil] using sel_index_body_done w ticks (ticks ++ header) c)
  have hOut : (batchEntryWord (shoreSelectorIndex i)).reverse ++ out = false :: (ticks ++ header) := by
    have hLength : (shoreSelectorIndex i).length = i + 1 := by simp [shoreSelectorIndex]
    rw [show batchEntryWord (shoreSelectorIndex i) =
      List.replicate (i + 1) true ++ false :: shoreSelectorIndex i by simp only [batchEntryWord, hLength]]
    simp only [shoreSelectorIndex, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.reverse_replicate, List.nil_append, List.replicate_add, List.append_assoc, List.cons_append, header, ticks]
    rfl
  simp only [selMoveAt] at h₁ h₂
  rw [Function.iterate_add_apply, h₁, hOut]
  exact h₂

private theorem sel_step_index_bit (bit : Bool) (w ticks out : Word) (cache : Option Bool) :
    selectorTM.step (selAt (.inl .scanIndices) cache false (bit :: w) ticks [] [] [] out) =
      some (if bit then selAt (.inr .indexHeader) (some true) false w ticks [] [] [] out
        else selAt (.inl .scanIndices) (some false) false w (true :: ticks) [] [] [] out) := by
  cases bit
  all_goals
    change some (TM2.stepAux (selectorControlProgram .scanIndices) _ _) = _
    simp [selectorControlProgram, selPop, selHasBit, selBit, selPush, selGoto, TM2.stepAux,
      selRegisters, sel_set_earlier, sel_set_wire]

private theorem sel_step_index_end (ticks out : Word) (cache : Option Bool) :
    selectorTM.step (selAt (.inl .scanIndices) cache false [] ticks [] [] [] out) =
      some (selAt (.inl .clearEarlier) none false [] ticks [] [] [] out) := by
  change some (TM2.stepAux (selectorControlProgram .scanIndices) _ _) = _
  simp [selectorControlProgram, selPop, selHasBit, selGoto, TM2.stepAux, selRegisters, sel_set_wire]

private def selIndexCost (start : ℕ) : Word → ℕ
  | [] => 1
  | bit :: bits => selIndexCost (start + 1) bits + if bit then start + 1 + (start + 1) + 1 else 1

private theorem sel_scan_indices_runs (bits : Word) (start : ℕ) (out : Word) (cache : Option Bool) :
    selRun^[selIndexCost start bits]
      (some (selAt (.inl .scanIndices) cache false bits (List.replicate start true) [] [] [] out)) =
      some (selAt (.inl .clearEarlier) none false [] (List.replicate (start + bits.length) true) [] [] []
        ((wordBatch (insideIndexWords start bits)).reverse ++ out)) := by
  induction bits generalizing start out cache with
  | nil => exact sel_step_index_end _ out cache
  | cons bit bits ih =>
    have hSize : start + (bit :: bits).length = start + 1 + bits.length := by
      simp only [List.length_cons]
      omega
    have hs := sel_step_index_bit bit bits (List.replicate start true) out cache
    rw [hSize]
    cases bit
    · simp only [Bool.false_eq_true, ite_false] at hs
      simp only [selIndexCost, insideIndexWords, Bool.false_eq_true, ite_false]
      exact sel_run_after hs (ih (start + 1) out (some false))
    · simp only [ite_true] at hs
      simp only [selIndexCost, insideIndexWords, ite_true]
      rw [Function.iterate_add_apply, sel_run_after hs (sel_index_emit_runs start bits out (some true))]
      let entry := batchEntryWord (shoreSelectorIndex start)
      change _ = some (selAt (.inl .clearEarlier) none false [] (List.replicate (start + 1 + bits.length) true)
        [] [] [] ((entry ++ wordBatch (insideIndexWords (start + 1) bits)).reverse ++ out))
      rw [List.reverse_append, List.append_assoc]
      exact ih (start + 1) (entry.reverse ++ out) none

private theorem sel_index_bounds (bits : Word) (start : ℕ) :
    let span := 2 * (start + bits.length) + 3
    selIndexCost start bits ≤ bits.length * span + 1 ∧
      (wordBatch (insideIndexWords start bits)).length ≤ bits.length * span := by
  induction bits generalizing start with
  | nil => simp [selIndexCost, insideIndexWords, wordBatch]
  | cons bit bits ih =>
    have he : start + (bit :: bits).length = start + 1 + bits.length := by simp only [List.length_cons]; omega
    obtain ⟨hTime, hLength⟩ := ih (start + 1)
    dsimp only
    rw [he]
    cases bit
    · simp only [selIndexCost, insideIndexWords, Bool.false_eq_true, ite_false, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · simp only [selIndexCost, insideIndexWords, ite_true, List.length_cons, Nat.add_mul, Nat.one_mul]
      rw [show wordBatch (shoreSelectorIndex start :: insideIndexWords (start + 1) bits) =
        batchEntryWord (shoreSelectorIndex start) ++ wordBatch (insideIndexWords (start + 1) bits) from rfl,
        List.length_append, batch_shore_index_length]
      omega

private abbrev insideIndexTM : FinTM2 :=
  selectorTMWithStart .scanIndices

private noncomputable def insideIndexMachine : PolyMachine where
  tm := insideIndexTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  timeBound := Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 7 * Polynomial.X + Polynomial.C 4

/-- Read a shore mask and emit the unary indices of its true bits in order. -/
private theorem inside_index_machine_computes (target : Word) :
    insideIndexMachine.computes target (wordBatch (insideIndexWords 0 target)) := by
  let out := wordBatch (insideIndexWords 0 target)
  let steps := out.length + 1 + 1 + (target.length + 1) + selIndexCost 0 target
  refine ⟨⟨⟨steps, ?_⟩, ?_⟩⟩
  · have hi : initList insideIndexTM target = selAt (.inl .scanIndices) none false target [] [] [] [] [] := by
      have hs : (initList insideIndexTM target).stk = selRegisters target [] [] [] [] [] := by funext k; cases k <;> rfl
      exact congrArg (fun S => (⟨some (.inl .scanIndices), (none, false), S⟩ : SelectorCfg)) hs
    have h₁ := sel_scan_indices_runs target 0 [] none
    have h₂ := sel_clear_earlier_runs (List.replicate target.length true) [] out.reverse none
    have h₃ := sel_clear_distance_runs [] out.reverse none
    have h₄ := sel_print_runs [] out.reverse none
    simp only [List.replicate_zero, Nat.zero_add, List.append_nil] at h₁
    simp only [List.length_replicate] at h₂
    simp only [List.length_nil] at h₃
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h₄
    change selRun^[steps] (some (initList insideIndexTM (target.map (Equiv.refl Bool).symm))) =
      some (haltList insideIndexTM (out.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, steps, hi]
    rw [Function.iterate_add_apply, h₁, Function.iterate_add_apply, h₂, Function.iterate_add_apply, h₃]
    exact h₄
  · obtain ⟨hTime, hLength⟩ := sel_index_bounds target 0
    have hPoly : target.length * (2 * (0 + target.length) + 3) = 2 * target.length ^ 2 + 3 * target.length := by ring
    rw [hPoly] at hTime hLength
    change out.length ≤ _ at hLength
    simp only [insideIndexMachine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    change steps ≤ 4 * target.length ^ 2 + 7 * target.length + 4
    dsimp only [steps]
    omega

private def selectorFromIndices (source sink : ℕ) : Word :=
  if source < sink then columnPairSelector false source (sink - source - 1)
  else columnPairSelector true sink (source - sink - 1)

private def indexedOutsideSelector (source : ℕ) (position : Bool × ℕ) : Option Word :=
  if position.1 then none else some (selectorFromIndices source position.2)

private theorem selectors_before_zip_idx (bits : Word) (start : ℕ) :
    selectorsBefore start bits = (bits.zipIdx start).filterMap (indexedOutsideSelector (start + bits.length)) := by
  induction bits generalizing start with
  | nil => rfl
  | cons inside bits ih =>
    have hSource : start + (inside :: bits).length = start + 1 + bits.length := by
      simp only [List.length_cons]
      omega
    rw [hSource, List.zipIdx_cons]
    have hOrder : ¬start + 1 + bits.length < start := by omega
    have hGap : start + 1 + bits.length - start - 1 = bits.length := by omega
    cases inside <;>
      simp only [selectorsBefore, ih (start + 1), indexedOutsideSelector, selectorFromIndices, List.filterMap_cons,
        Bool.false_eq_true, ite_false, ite_true, hOrder, hGap]

private theorem selectors_after_zip_idx (bits : Word) (source offset : ℕ) :
    selectorsAfter source offset bits =
      (bits.zipIdx (source + offset + 1)).filterMap (indexedOutsideSelector source) := by
  induction bits generalizing offset with
  | nil => rfl
  | cons inside bits ih =>
    rw [List.zipIdx_cons, show source + offset + 1 + 1 = source + (offset + 1) + 1 by omega]
    have hOrder : source < source + offset + 1 := by omega
    have hGap : source + offset + 1 - source - 1 = offset := by omega
    cases inside <;>
      simp only [selectorsAfter, ih (offset + 1), indexedOutsideSelector, selectorFromIndices, List.filterMap_cons,
        Bool.false_eq_true, ite_false, ite_true, hOrder, hGap]

private theorem selectors_on_both_sides (before after : Word) :
    selectorsBefore 0 before ++ selectorsAfter before.length 0 after =
      ((before ++ true :: after).zipIdx 0).filterMap (indexedOutsideSelector before.length) := by
  rw [selectors_before_zip_idx before 0, selectors_after_zip_idx after before.length 0]
  simp only [List.zipIdx_append, Nat.zero_add, Nat.add_zero, List.zipIdx_cons, List.filterMap_append,
    List.filterMap_cons, indexedOutsideSelector, ite_true]

private theorem vertex_mask_zip_idx {n : ℕ} (Z : Finset (Fin n)) :
    (vertexMask Z).zipIdx 0 = (List.finRange n).map fun s => (decide (s ∈ Z), s.val) := by
  apply List.ext_getElem
  · simp only [List.length_zipIdx, List.length_map, List.length_finRange, vertexMask, List.length_ofFn]
  · intro i hi hj
    simp only [List.getElem_zipIdx, List.getElem_map, List.getElem_finRange, vertexMask, Nat.zero_add, List.getElem_ofFn]
    rfl

private def shoreOutsideSelectors {n : ℕ} (Z : Finset (Fin n)) (z : Fin n) : List Word :=
  ((List.finRange n).filter fun s => decide (s ∉ Z)).map (shoreCoverageSelector z)

private theorem vertex_mask_outside_selectors {n : ℕ} (Z : Finset (Fin n)) (z : Fin n) :
    ((vertexMask Z).zipIdx 0).filterMap (indexedOutsideSelector z.val) = shoreOutsideSelectors Z z := by
  rw [vertex_mask_zip_idx]
  unfold shoreOutsideSelectors
  induction List.finRange n with
  | nil => rfl
  | cons s rest ih =>
    by_cases hs : s ∈ Z <;>
      simp [indexedOutsideSelector, selectorFromIndices, shoreCoverageSelector, hs, ih]

private theorem vertex_mask_split_at_inside {n : ℕ} (Z : Finset (Fin n)) (z : Fin n) (hZ : z ∈ Z) :
    ∃ before after : Word, vertexMask Z = before ++ true :: after ∧ before.length = z.val := by
  let w := vertexMask Z
  have hl : w.length = n := List.length_ofFn
  have hz : z.val < w.length := hl.symm ▸ z.isLt
  refine ⟨w.take z.val, w.drop (z.val + 1), ?_, List.length_take_of_le hz.le⟩
  have hBit : w[z.val] = true := by
    have he := vertex_mask_get Z z
    simpa only [w, List.getElem?_eq_getElem hz, Option.getD_some, hZ, decide_true] using he
  have ht := List.take_append_drop z.val w
  rw [List.drop_eq_getElem_cons hz, hBit] at ht
  exact ht.symm

private theorem shore_outside_selector_machine_computes {n : ℕ} (Z : Finset (Fin n)) (z : Fin n) (hZ : z ∈ Z) :
    selectorScanMachine.computes (selectorScanWord z.val (vertexMask Z)) (wordBatch (shoreOutsideSelectors Z z)) := by
  obtain ⟨before, after, hMask, hIndex⟩ := vertex_mask_split_at_inside Z z hZ
  have hSelectors := selectors_on_both_sides before after
  rw [hIndex, ← hMask, vertex_mask_outside_selectors] at hSelectors
  rw [hMask, ← hSelectors, ← hIndex]
  exact selector_scan_machine_computes before after

private def shoreInsidePositions {n : ℕ} (Z : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun z => decide (z ∈ Z)

private def shoreSelectorIndexBatch {n : ℕ} (Z : Finset (Fin n)) : Word :=
  wordBatch ((shoreInsidePositions Z).map fun z => shoreSelectorIndex z.val)

private def indexedInsidePosition (p : Bool × ℕ) : Option Word :=
  if p.1 then some (shoreSelectorIndex p.2) else none

private theorem inside_index_words_zip_idx (bits : Word) (start : ℕ) :
    insideIndexWords start bits = (bits.zipIdx start).filterMap indexedInsidePosition := by
  induction bits generalizing start with
  | nil => rfl
  | cons b bits ih =>
    cases b <;> simp only [insideIndexWords, List.zipIdx_cons, List.filterMap_cons, indexedInsidePosition,
      Bool.false_eq_true, ite_false, ite_true, ih (start + 1)]

private theorem inside_index_words_vertex_mask {n : ℕ} (Z : Finset (Fin n)) :
    insideIndexWords 0 (vertexMask Z) = (shoreInsidePositions Z).map (fun z => shoreSelectorIndex z.val) := by
  rw [inside_index_words_zip_idx, vertex_mask_zip_idx]
  unfold shoreInsidePositions
  induction List.finRange n with
  | nil => rfl
  | cons z zs ih => by_cases hz : z ∈ Z <;> simp [indexedInsidePosition, hz, ih]

private theorem shore_selector_queries_computes {n : ℕ} (Z : Finset (Fin n)) :
    sharedBatchMachine.computes (slackContextWord (vertexMask Z) (shoreSelectorIndexBatch Z))
      (wordBatch ((shoreInsidePositions Z).map fun z => selectorScanWord z.val (vertexMask Z))) := by
  simpa only [shoreSelectorIndexBatch, sharedBatchWord, List.map_map, Function.comp_def, shoreSelectorIndex,
    selectorScanWord, List.append_assoc, List.cons_append, List.nil_append] using
    shared_batch_machine_computes (vertexMask Z) ((shoreInsidePositions Z).map fun z => shoreSelectorIndex z.val)

private theorem shore_selector_batch_computes {n : ℕ} (Z : Finset (Fin n)) :
    (batchMachine selectorScanMachine).computes
      (wordBatch ((shoreInsidePositions Z).map fun z => selectorScanWord z.val (vertexMask Z)))
      (wordBatch ((slackFlowShorePairs Z).map fun p => shoreCoverageSelector p.1 p.2)) := by
  let sources := shoreInsidePositions Z
  let input (z : Fin n) := selectorScanWord z.val (vertexMask Z)
  let output (z : Fin n) := wordBatch (shoreOutsideSelectors Z z)
  have h (xs : List (Fin n)) (hZ : ∀ z ∈ xs, z ∈ Z) :
      List.Forall₂ selectorScanMachine.computes (xs.map input) (xs.map output) := by
    induction xs with
    | nil => exact .nil
    | cons z xs ih =>
      exact .cons (shore_outside_selector_machine_computes Z z (hZ z List.mem_cons_self))
        (ih fun v hv => hZ v (List.mem_cons_of_mem _ hv))
  have hSources (z : Fin n) (hz : z ∈ sources) : z ∈ Z :=
    of_decide_eq_true (List.mem_filter.mp hz).2
  have hout : (sources.map output).flatten =
      wordBatch ((slackFlowShorePairs Z).map fun p => shoreCoverageSelector p.1 p.2) := by
    simp only [List.flatten_eq_flatMap, List.flatMap_map, id_eq, sources, output, shoreInsidePositions,
      slackFlowShorePairs, listCartesian, wordBatch, List.map_flatMap, List.map_map, Function.comp_def,
      List.flatMap_assoc, shoreOutsideSelectors]
  rw [← hout]
  exact batch_machine_computes selectorScanMachine _ _ (h sources hSources)

private def pruningCoverageIndexData {n : ℕ} (Z : Finset (Fin n)) (rows : List (Finset (Fin n))) : Word :=
  slackContextWord (maskMatrixWord (rows.map vertexMask)) (slackContextWord (vertexMask Z) (shoreSelectorIndexBatch Z))

private noncomputable def coverageSelectorMachine : PolyMachine :=
  composePolyMachines (framePolyMachine sharedBatchMachine true) (framePolyMachine (batchMachine selectorScanMachine) true)

/-- Copy the shore mask into each inside-vertex query and enumerate the
outside vertices, retaining the matrix needed by the coverage test. -/
private theorem coverage_selector_machine_computes {n : ℕ} (Z : Finset (Fin n)) (rows : List (Finset (Fin n))) :
    coverageSelectorMachine.computes (pruningCoverageIndexData Z rows) (pruningCoverageBroadcastInput Z rows) := by
  let context := maskMatrixWord (rows.map vertexMask)
  let queries := wordBatch ((shoreInsidePositions Z).map fun z => selectorScanWord z.val (vertexMask Z))
  let selectors := wordBatch ((slackFlowShorePairs Z).map fun p => shoreCoverageSelector p.1 p.2)
  exact compose_poly_machines_computes _ _ _ (slackContextWord context queries) _
    (frame_machine_maps_payload _ context _ queries (shore_selector_queries_computes Z))
    (frame_machine_maps_payload _ context queries selectors (shore_selector_batch_computes Z))

private noncomputable def coverageIndexFrameMachine : PolyMachine :=
  framePolyMachine (framePolyMachine insideIndexMachine false) true

private theorem coverage_index_frame_machine_computes {n : ℕ} (Z : Finset (Fin n)) (rows : List (Finset (Fin n))) :
    coverageIndexFrameMachine.computes (slackContextWord (maskMatrixWord (rows.map vertexMask)) (vertexMask Z))
      (pruningCoverageIndexData Z rows) := by
  have h := inside_index_machine_computes (vertexMask Z)
  rw [inside_index_words_vertex_mask] at h
  exact frame_machine_maps_payload _ _ _ _
    (frame_machine_retains_input _ _ (shoreSelectorIndexBatch Z) h)

private theorem read_tagged_mask_bits_sound (n : ℕ) (wire bits rest : Word)
    (h : readTaggedMaskBits n wire = some (bits, rest)) :
    bits.length = n ∧ wire = maskRowWord bits ++ rest := by
  induction n generalizing wire bits rest with
  | zero =>
    cases wire with
    | nil => simp [readTaggedMaskBits] at h
    | cons mark wire =>
      cases mark
      · simp only [readTaggedMaskBits, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
      · simp [readTaggedMaskBits] at h
  | succ n ih =>
    cases wire with
    | nil => simp [readTaggedMaskBits] at h
    | cons mark wire =>
      cases mark
      · simp [readTaggedMaskBits] at h
      · cases wire with
        | nil => simp [readTaggedMaskBits] at h
        | cons bit wire =>
          cases hRead : readTaggedMaskBits n wire with
          | none => simp [readTaggedMaskBits, hRead] at h
          | some data =>
            obtain ⟨tail, extra⟩ := data
            simp only [readTaggedMaskBits, hRead, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            obtain ⟨hl, hw⟩ := ih wire tail extra hRead
            refine ⟨by simp only [List.length_cons, hl], ?_⟩
            change true :: bit :: wire = true :: bit :: (maskRowWord tail ++ extra)
            rw [hw]

private theorem read_tagged_shore_mask_sound (n : ℕ) (wire : Word) (U : Finset (Fin n)) (rest : Word)
    (h : readTaggedShoreMask n wire = some (U, rest)) :
    wire = maskRowWord (vertexMask U) ++ rest := by
  unfold readTaggedShoreMask at h
  cases hRead : readTaggedMaskBits n wire with
  | none => simp [hRead] at h
  | some fields =>
    obtain ⟨bits, tail⟩ := fields
    simp only [hRead, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    obtain ⟨hl, hw⟩ := read_tagged_mask_bits_sound n wire bits tail hRead
    rw [vertex_mask_of_shore_from_bits n bits hl]
    exact hw

/-- Successful decoding determines the whole normalized wire, including
the delimiters and the absence of any trailing data. -/
private theorem read_normalized_shore_report_sound (wire : Word) {n : ℕ} (Z : Finset (Fin n))
    (potential : Word) (rows : List (Finset (Fin n)))
    (h : readNormalizedShoreReport wire = some ⟨n, Z, potential, rows⟩) :
    rows.length = (slackFlowShorePairs Z).length ∧
      wire = slackContextWord (vertexMask Z) (slackContextWord potential (maskMatrixWord (rows.map vertexMask))) := by
  unfold readNormalizedShoreReport at h
  cases hHeader : readSlackReportHeader wire with
  | none => simp [hHeader] at h
  | some metadata =>
    obtain ⟨width, target, rest⟩ := metadata
    cases hContext : readSlackContext rest with
    | none => simp [hHeader, hContext] at h
    | some fields =>
      obtain ⟨dual, matrix⟩ := fields
      cases hRead : readWordList (readTaggedShoreMask width) (slackFlowShorePairs target).length matrix with
      | none => simp [hHeader, hContext, hRead] at h
      | some table =>
        obtain ⟨masks, tail⟩ := table
        by_cases hEnd : tail = []
        · subst tail
          simp only [hHeader, Option.bind_some, hContext, hRead, ite_true, Option.some.injEq] at h
          cases h
          obtain ⟨hl, hm⟩ := read_word_list_sound (readTaggedShoreMask n) (fun U => maskRowWord (vertexMask U))
            (read_tagged_shore_mask_sound n) (slackFlowShorePairs Z).length matrix rows [] hRead
          refine ⟨hl, ?_⟩
          rw [read_slack_report_header_sound wire Z rest hHeader, read_slack_context_sound rest potential matrix hContext,
            hm, List.append_nil]
          simp only [maskMatrixWord, List.flatMap_map]
        · simp [hHeader, hContext, hRead, hEnd] at h

private noncomputable def pruningCoverageIndexMachine : PolyMachine :=
  composePolyMachines coverageFrameMachine coverageIndexFrameMachine

private theorem pruning_coverage_index_machine_computes (wire : Word) {n : ℕ} (Z : Finset (Fin n))
    (potential : Word) (rows : List (Finset (Fin n)))
    (h : readNormalizedShoreReport wire = some ⟨n, Z, potential, rows⟩) :
    pruningCoverageIndexMachine.computes wire (pruningCoverageIndexData Z rows) := by
  rw [(read_normalized_shore_report_sound wire Z potential rows h).2]
  exact compose_poly_machines_computes _ _ _ _ _
    (coverage_frame_machine_computes (vertexMask Z) potential (maskMatrixWord (rows.map vertexMask)))
    (coverage_index_frame_machine_computes Z rows)

private noncomputable def pruningCoverageMachine : PolyMachine :=
  composePolyMachines (composePolyMachines pruningCoverageIndexMachine coverageSelectorMachine)
    (composePolyMachines sharedBatchMachine (batchMachine (columnPairMachine shoreCoverageTest)))

/-- Build and evaluate every coverage job directly from the normalized
shore report, with no machine assumptions for the coverage stage. -/
private theorem pruning_coverage_machine_computes (wire : Word) {n : ℕ} (Z : Finset (Fin n))
    (potential : Word) (rows : List (Finset (Fin n)))
    (h : readNormalizedShoreReport wire = some ⟨n, Z, potential, rows⟩) :
    pruningCoverageMachine.computes wire (maskMatrixWord (pairCoverageRows Z rows)) :=
  compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (pruning_coverage_index_machine_computes wire Z potential rows h)
      (coverage_selector_machine_computes Z rows))
    (compose_poly_machines_computes _ _ _ _ _ (pruning_coverage_broadcast_computes Z rows)
      (pruning_coverage_batch_computes Z rows))

private def comparisonJobBody (suffix : Bool) (row : Word) (rest : List Word) : Word :=
  if suffix then maskRowWord row ++ maskMatrixWord rest else maskRowWord row

private def comparisonJobWord (mode : Option Bool) (row : Word) (rest : List Word) : Word :=
  mode.toList ++ comparisonJobBody (mode.getD false) row rest

private def comparisonJobWords (mode : Option Bool) : List Word → List Word
  | [] => []
  | row :: rest => comparisonJobWord mode row rest :: comparisonJobWords mode rest

private inductive CompareJobRegister
  | wire | saved | copy | output
  deriving DecidableEq

private instance : Fintype CompareJobRegister where
  elems := {.wire, .saved, .copy, .output}
  complete k := by cases k <;> simp

private inductive CompareJobPhase
  | next | collectRow | collectSuffix | restore | emit | skipRow | print
  deriving DecidableEq

private instance : Fintype CompareJobPhase where
  elems := {.next, .collectRow, .collectSuffix, .restore, .emit, .skipRow, .print}
  complete p := by cases p <;> simp

private abbrev CompareJobStmt := TM2.Stmt (fun _ : CompareJobRegister => Bool) CompareJobPhase (Option Bool)
private abbrev CompareJobCfg := TM2.Cfg (fun _ : CompareJobRegister => Bool) CompareJobPhase (Option Bool)

private def cjGoto (p : CompareJobPhase) : CompareJobStmt := .goto fun _ => p
private def cjPop (k : CompareJobRegister) (q : CompareJobStmt) : CompareJobStmt := .pop k (fun _ b => b) q
private def cjBit (cache : Option Bool) : Bool := cache.getD false
private def cjPush (k : CompareJobRegister) (b : Bool) (q : CompareJobStmt) : CompareJobStmt :=
  .push k (fun _ => b) q

private def cjFinishCollect (mode : Option Bool) : CompareJobStmt :=
  cjPush .output false (match mode with
    | none => cjGoto .restore
    | some suffix => cjPush .output suffix (cjGoto .restore))

private def compareJobProgram (mode : Option Bool) : CompareJobPhase → CompareJobStmt
  | .next => .peek .wire (fun _ b => b) (.branch Option.isSome
      (match mode with
      | none => cjGoto .collectRow
      | some suffix => cjPush .output true (cjGoto (if suffix then .collectSuffix else .collectRow)))
      (cjGoto .print))
  | .collectRow => cjPop .wire (.branch Option.isSome
      (.branch cjBit
        (cjPush .saved true (cjPop .wire (.branch Option.isSome
          (.push .saved cjBit (cjPush .output true (cjPush .output true (cjGoto .collectRow)))) .halt)))
        (cjPush .saved false (cjPush .output true (cjFinishCollect mode)))) .halt)
  | .collectSuffix => cjPop .wire (.branch Option.isSome
      (.push .saved cjBit (cjPush .output true (cjGoto .collectSuffix))) (cjFinishCollect mode))
  | .restore => cjPop .saved (.branch Option.isSome
      (.push .copy cjBit (if mode.getD false then .push .wire cjBit (cjGoto .restore) else cjGoto .restore)) (cjGoto .emit))
  | .emit => cjPop .copy (.branch Option.isSome
      (.push .output cjBit (cjGoto .emit)) (cjGoto (if mode.getD false then .skipRow else .next)))
  | .skipRow => cjPop .wire (.branch Option.isSome
      (.branch cjBit (cjPop .wire (.branch Option.isSome (cjGoto .skipRow) .halt)) (cjGoto .next)) .halt)
  | .print => cjPop .output (.branch Option.isSome (.push .wire cjBit (cjGoto .print)) .halt)

private abbrev compareJobTM (mode : Option Bool) : FinTM2 where
  K := CompareJobRegister
  k₀ := .wire
  k₁ := .wire
  Γ := fun _ => Bool
  Λ := CompareJobPhase
  main := .next
  σ := Option Bool
  initialState := none
  m := compareJobProgram mode

private def cjRegisters (wire saved copy output : Word) : CompareJobRegister → Word
  | .wire => wire
  | .saved => saved
  | .copy => copy
  | .output => output

private theorem cj_set_wire (w s c o v : Word) :
    update (cjRegisters w s c o) .wire v = cjRegisters v s c o := by funext k; cases k <;> rfl
private theorem cj_set_saved (w s c o v : Word) :
    update (cjRegisters w s c o) .saved v = cjRegisters w v c o := by funext k; cases k <;> rfl
private theorem cj_set_copy (w s c o v : Word) :
    update (cjRegisters w s c o) .copy v = cjRegisters w s v o := by funext k; cases k <;> rfl
private theorem cj_set_output (w s c o v : Word) :
    update (cjRegisters w s c o) .output v = cjRegisters w s c v := by funext k; cases k <;> rfl

private abbrev cjAt (p : CompareJobPhase) (cache : Option Bool) (w s c o : Word) : CompareJobCfg :=
  ⟨some p, cache, cjRegisters w s c o⟩

private abbrev cjRun (mode : Option Bool) : Option CompareJobCfg → Option CompareJobCfg :=
  fun state => state.bind (compareJobTM mode).step

private theorem cj_run_after {mode : Option Bool} {a b c : CompareJobCfg} {n : ℕ}
    (hab : (compareJobTM mode).step a = some b) (hbc : (cjRun mode)^[n] (some b) = some c) :
    (cjRun mode)^[n + 1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change (cjRun mode)^[n] ((compareJobTM mode).step a) = some c
  rwa [hab]

private theorem cj_begin (mode : Option Bool) (bit : Bool) (w o : Word) (cache : Option Bool) :
    (compareJobTM mode).step (cjAt .next cache (bit :: w) [] [] o) =
      some (cjAt (if mode.getD false then .collectSuffix else .collectRow) (some bit) (bit :: w) [] [] (List.replicate mode.toList.length true ++ o)) := by
  change some (TM2.stepAux (compareJobProgram mode .next) _ _) = _
  cases mode with
  | none => rfl
  | some suffix =>
    simp [compareJobProgram, cjPush, cjGoto, TM2.stepAux, cjRegisters, cj_set_output]

private theorem cj_begin_end (mode : Option Bool) (o : Word) (cache : Option Bool) :
    (compareJobTM mode).step (cjAt .next cache [] [] [] o) =
      some (cjAt .print none [] [] [] o) := by
  change some (TM2.stepAux (compareJobProgram mode .next) _ _) = _
  rfl

private theorem cj_collect_row_bit (mode : Option Bool) (bit : Bool) (w s o : Word) (cache : Option Bool) :
    (compareJobTM mode).step (cjAt .collectRow cache (true :: bit :: w) s [] o) =
      some (cjAt .collectRow (some bit) w (bit :: true :: s) [] (true :: true :: o)) := by
  change some (TM2.stepAux (compareJobProgram mode .collectRow) _ _) = _
  simp [compareJobProgram, cjPop, cjBit, cjPush, cjGoto, TM2.stepAux, cjRegisters, cj_set_wire, cj_set_saved, cj_set_output]

private theorem cj_collect_row_end (mode : Option Bool) (w s o : Word) (cache : Option Bool) :
    (compareJobTM mode).step (cjAt .collectRow cache (false :: w) s [] o) =
      some (cjAt .restore (some false) w (false :: s) [] (mode.toList ++ false :: true :: o)) := by
  change some (TM2.stepAux (compareJobProgram mode .collectRow) _ _) = _
  cases mode <;> simp [compareJobProgram, cjFinishCollect, cjPop, cjBit, cjPush, cjGoto, TM2.stepAux, cjRegisters,
    cj_set_wire, cj_set_saved, cj_set_output]

private theorem cj_collect_row_runs (mode : Option Bool) (row w s o : Word) (cache : Option Bool) :
    (cjRun mode)^[row.length + 1] (some (cjAt .collectRow cache (maskRowWord row ++ w) s [] o)) =
      some (cjAt .restore (some false) w ((maskRowWord row).reverse ++ s) []
        (mode.toList ++ false :: (List.replicate (maskRowWord row).length true ++ o))) := by
  induction row generalizing s o cache with
  | nil => exact cj_collect_row_end mode w s o cache
  | cons bit row ih =>
    change (cjRun mode)^[row.length + 1 + 1] (some (cjAt .collectRow cache
      (true :: bit :: (maskRowWord row ++ w)) s [] o)) = _
    apply cj_run_after (cj_collect_row_bit mode bit _ s o cache)
    have hWord : maskRowWord (bit :: row) = true :: bit :: maskRowWord row := rfl
    rw [hWord]
    simp only [List.reverse_cons, List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
    exact ih (bit :: true :: s) (true :: true :: o) (some bit)

private theorem cj_collect_suffix_bit (bit : Bool) (w s o : Word) (cache : Option Bool) :
    (compareJobTM (some true)).step (cjAt .collectSuffix cache (bit :: w) s [] o) =
      some (cjAt .collectSuffix (some bit) w (bit :: s) [] (true :: o)) := by
  change some (TM2.stepAux (compareJobProgram (some true) .collectSuffix) _ _) = _
  simp [compareJobProgram, cjPop, cjBit, cjPush, cjGoto, TM2.stepAux, cjRegisters, cj_set_wire, cj_set_saved, cj_set_output]

private theorem cj_collect_suffix_end (s o : Word) (cache : Option Bool) :
    (compareJobTM (some true)).step (cjAt .collectSuffix cache [] s [] o) =
      some (cjAt .restore none [] s [] (true :: false :: o)) := by
  change some (TM2.stepAux (compareJobProgram (some true) .collectSuffix) _ _) = _
  simp [compareJobProgram, cjFinishCollect, cjPop, cjPush, cjGoto, TM2.stepAux, cjRegisters, cj_set_wire, cj_set_output]

private theorem cj_collect_suffix_runs (w s o : Word) (cache : Option Bool) :
    (cjRun (some true))^[w.length + 1] (some (cjAt .collectSuffix cache w s [] o)) =
      some (cjAt .restore none [] (w.reverse ++ s) [] (true :: false :: (List.replicate w.length true ++ o))) := by
  induction w generalizing s o cache with
  | nil => exact cj_collect_suffix_end s o cache
  | cons bit w ih =>
    apply cj_run_after (cj_collect_suffix_bit bit w s o cache)
    simp only [List.reverse_cons, List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
    exact ih (bit :: s) (true :: o) (some bit)

private theorem cj_restore_bit (mode : Option Bool) (bit : Bool) (w s c o : Word) (cache : Option Bool) :
    (compareJobTM mode).step (cjAt .restore cache w (bit :: s) c o) =
      some (cjAt .restore (some bit) (if mode.getD false then bit :: w else w) s (bit :: c) o) := by
  change some (TM2.stepAux (compareJobProgram mode .restore) _ _) = _
  cases h : mode.getD false <;>
    simp [compareJobProgram, cjPop, cjBit, cjGoto, TM2.stepAux, cjRegisters,
      cj_set_saved, cj_set_wire, cj_set_copy, h]

private theorem cj_restore_end (mode : Option Bool) (w c o : Word) (cache : Option Bool) :
    (compareJobTM mode).step (cjAt .restore cache w [] c o) = some (cjAt .emit none w [] c o) := by
  change some (TM2.stepAux (compareJobProgram mode .restore) _ _) = _
  simp [compareJobProgram, cjPop, cjGoto, TM2.stepAux, cjRegisters, cj_set_saved]

private theorem cj_restore_runs (mode : Option Bool) (w s c o : Word) (cache : Option Bool) :
    (cjRun mode)^[s.length + 1] (some (cjAt .restore cache w s c o)) =
      some (cjAt .emit none (if mode.getD false then s.reverse ++ w else w) [] (s.reverse ++ c) o) := by
  induction s generalizing w c cache with
  | nil =>
    simp only [List.reverse_nil, List.nil_append, ite_self]
    exact cj_restore_end mode w c o cache
  | cons bit s ih =>
    have hs := cj_restore_bit mode bit w s c o cache
    cases h : mode.getD false
    · simp only [h, Bool.false_eq_true, ite_false] at hs ⊢
      apply cj_run_after hs
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      simpa only [h, List.length_cons, Bool.false_eq_true, ite_false] using ih w (bit :: c) (some bit)
    · simp only [h, ite_true] at hs ⊢
      apply cj_run_after hs
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      simpa only [h, List.length_cons, ite_true] using ih (bit :: w) (bit :: c) (some bit)

private theorem cj_emit_bit (mode : Option Bool) (bit : Bool) (w c o : Word) (cache : Option Bool) :
    (compareJobTM mode).step (cjAt .emit cache w [] (bit :: c) o) =
      some (cjAt .emit (some bit) w [] c (bit :: o)) := by
  change some (TM2.stepAux (compareJobProgram mode .emit) _ _) = _
  simp [compareJobProgram, cjPop, cjBit, cjGoto, TM2.stepAux, cjRegisters, cj_set_copy, cj_set_output]

private theorem cj_emit_end (mode : Option Bool) (w o : Word) (cache : Option Bool) :
    (compareJobTM mode).step (cjAt .emit cache w [] [] o) =
      some (cjAt (if mode.getD false then .skipRow else .next) none w [] [] o) := by
  change some (TM2.stepAux (compareJobProgram mode .emit) _ _) = _
  simp [compareJobProgram, cjPop, cjGoto, TM2.stepAux, cjRegisters, cj_set_copy]

private theorem cj_emit_runs (mode : Option Bool) (w c o : Word) (cache : Option Bool) :
    (cjRun mode)^[c.length + 1] (some (cjAt .emit cache w [] c o)) =
      some (cjAt (if mode.getD false then .skipRow else .next) none w [] [] (c.reverse ++ o)) := by
  induction c generalizing o cache with
  | nil => exact cj_emit_end mode w o cache
  | cons bit c ih =>
    apply cj_run_after (cj_emit_bit mode bit w c o cache)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (bit :: o) (some bit)

private theorem cj_skip_bit (bit : Bool) (w o : Word) (cache : Option Bool) :
    (compareJobTM (some true)).step (cjAt .skipRow cache (true :: bit :: w) [] [] o) =
      some (cjAt .skipRow (some bit) w [] [] o) := by
  change some (TM2.stepAux (compareJobProgram (some true) .skipRow) _ _) = _
  simp [compareJobProgram, cjPop, cjBit, cjGoto, TM2.stepAux, cjRegisters, cj_set_wire]

private theorem cj_skip_end (w o : Word) (cache : Option Bool) :
    (compareJobTM (some true)).step (cjAt .skipRow cache (false :: w) [] [] o) =
      some (cjAt .next (some false) w [] [] o) := by
  change some (TM2.stepAux (compareJobProgram (some true) .skipRow) _ _) = _
  simp [compareJobProgram, cjPop, cjBit, cjGoto, TM2.stepAux, cjRegisters, cj_set_wire]

private theorem cj_skip_runs (row w o : Word) (cache : Option Bool) :
    (cjRun (some true))^[row.length + 1] (some (cjAt .skipRow cache (maskRowWord row ++ w) [] [] o)) =
      some (cjAt .next (some false) w [] [] o) := by
  induction row generalizing cache with
  | nil => exact cj_skip_end w o cache
  | cons bit row ih =>
    change (cjRun (some true))^[row.length + 1 + 1] (some (cjAt .skipRow cache
      (true :: bit :: (maskRowWord row ++ w)) [] [] o)) = _
    exact cj_run_after (cj_skip_bit bit _ o cache) (ih (some bit))

private theorem cj_print_runs (mode : Option Bool) (w o : Word) (cache : Option Bool) :
    (cjRun mode)^[o.length + 1] (some (cjAt .print cache w [] [] o)) =
      some (haltList (compareJobTM mode) (o.reverse ++ w)) := by
  induction o generalizing w cache with
  | nil =>
    change some (TM2.stepAux (compareJobProgram mode .print) _ _) = _
    simp only [compareJobProgram, cjPop, TM2.stepAux, cjRegisters, List.head?_nil, List.tail_nil,
      Option.isSome_none, Bool.cond_false, cj_set_output, List.reverse_nil, List.nil_append]
    have hs : (haltList (compareJobTM mode) w).stk = cjRegisters w [] [] [] := by funext k; cases k <;> rfl
    exact congrArg (fun S => some (⟨none, none, S⟩ : CompareJobCfg)) hs.symm
  | cons bit o ih =>
    have h : (compareJobTM mode).step (cjAt .print cache w [] [] (bit :: o)) =
        some (cjAt .print (some bit) (bit :: w) [] [] o) := by
      change some (TM2.stepAux (compareJobProgram mode .print) _ _) = _
      simp [compareJobProgram, cjPop, cjBit, cjGoto, TM2.stepAux, cjRegisters, cj_set_wire, cj_set_output]
    apply cj_run_after h
    exact (ih (bit :: w) (some bit)).trans (by rw [List.reverse_cons, List.append_assoc, List.singleton_append]; rfl)

private theorem cj_entry_reverse (mode : Option Bool) (body o : Word) :
    (batchEntryWord (mode.toList ++ body)).reverse ++ o =
      body.reverse ++ (mode.toList ++ false :: (List.replicate body.length true ++
        (List.replicate mode.toList.length true ++ o))) := by
  cases mode with
  | none => simp [batchEntryWord, List.reverse_append, List.append_assoc]
  | some suffix =>
    have hTicks : true :: (List.replicate body.length true ++ o) =
        List.replicate body.length true ++ true :: o := by
      change List.replicate (body.length + 1) true ++ o = _
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    simp only [Option.toList_some, batchEntryWord,
      List.length_cons, List.length_nil, List.reverse_append, List.reverse_cons, List.reverse_replicate, List.append_assoc,
      List.cons_append, List.nil_append, List.replicate_succ', List.replicate_zero, hTicks]

private def comparisonJobCost (suffix : Bool) (row : Word) (rest : List Word) : ℕ :=
  let size := (comparisonJobBody suffix row rest).length
  if suffix then 3 * size + row.length + 5 else 2 * size + row.length + 4

private theorem cj_row_runs (mode : Option Bool) (row : Word) (rest : List Word) (o : Word) (cache : Option Bool) :
    let entry := batchEntryWord (comparisonJobWord mode row rest)
    (cjRun mode)^[comparisonJobCost (mode.getD false) row rest]
      (some (cjAt .next cache (maskMatrixWord (row :: rest)) [] [] o)) =
      some (cjAt .next (if mode.getD false then some false else none) (maskMatrixWord rest) [] [] (entry.reverse ++ o)) := by
  dsimp only
  let w := maskMatrixWord rest
  let tagged := maskRowWord row
  have hw : maskMatrixWord (row :: rest) = tagged ++ w := rfl
  have hn : ∃ (marker : Bool) (tail : Word), tagged ++ w = marker :: tail := by
    cases row with
    | nil => exact ⟨false, w, rfl⟩
    | cons bit row => exact ⟨true, bit :: (maskRowWord row ++ w), rfl⟩
  obtain ⟨marker, tail, ht⟩ := hn
  have hStart := cj_begin mode marker tail o cache
  rw [← ht] at hStart
  rw [hw]
  cases hMode : mode.getD false
  · let start := List.replicate mode.toList.length true ++ o
    let header := mode.toList ++ false :: (List.replicate tagged.length true ++ start)
    have h₁ := cj_collect_row_runs mode row w [] start (some marker)
    have h₂ := cj_restore_runs mode w tagged.reverse [] header (some false)
    have h₃ := cj_emit_runs mode w tagged header none
    simp only [List.reverse_reverse, List.length_reverse, List.append_nil, hMode, Bool.false_eq_true, ite_false]
      at h₁ h₂ h₃ hStart
    have he : comparisonJobCost false row rest =
        tagged.length + 1 + (tagged.length + 1) + (row.length + 1) + 1 := by
      simp only [comparisonJobCost, comparisonJobBody, Bool.false_eq_true, ite_false, tagged]
      omega
    rw [he]
    apply cj_run_after hStart
    rw [Function.iterate_add_apply, h₁, Function.iterate_add_apply, h₂]
    simp only [comparisonJobWord, hMode, comparisonJobBody, Bool.false_eq_true, ite_false, cj_entry_reverse]
    exact h₃
  · have hm : mode = some true := by cases mode <;> simp_all
    subst mode
    let body := tagged ++ w
    let header := true :: false :: (List.replicate body.length true ++ true :: o)
    have h₁ := cj_collect_suffix_runs body [] (true :: o) (some marker)
    have h₂ := cj_restore_runs (some true) [] body.reverse [] header none
    have h₃ := cj_emit_runs (some true) body body header none
    have h₄ := cj_skip_runs row w (body.reverse ++ header) none
    simp only [List.reverse_reverse, List.length_reverse, List.append_nil, Option.getD_some, Option.toList_some,
      List.length_singleton, List.replicate_succ', List.replicate_zero, List.nil_append, List.singleton_append,
      ite_true] at h₁ h₂ h₃ hStart
    have he : comparisonJobCost true row rest =
        row.length + 1 + (body.length + 1) + (body.length + 1) + (body.length + 1) + 1 := by
      simp only [comparisonJobCost, comparisonJobBody, ite_true, body, tagged, w]
      omega
    simp only [ite_true]
    rw [he]
    apply cj_run_after hStart
    rw [Function.iterate_add_apply, h₁, Function.iterate_add_apply, h₂, Function.iterate_add_apply, h₃]
    change _ = some (cjAt .next (some false) w [] [] ((batchEntryWord ((some true).toList ++ body)).reverse ++ o))
    rw [cj_entry_reverse]
    exact h₄

private def comparisonJobsCost (mode : Option Bool) : List Word → ℕ
  | [] => 0
  | row :: rest => comparisonJobCost (mode.getD false) row rest + comparisonJobsCost mode rest

private theorem cj_rows_runs (mode : Option Bool) (rows : List Word) (o : Word) (cache : Option Bool) :
    (cjRun mode)^[comparisonJobsCost mode rows + 1] (some (cjAt .next cache (maskMatrixWord rows) [] [] o)) =
      some (cjAt .print none [] [] [] ((wordBatch (comparisonJobWords mode rows)).reverse ++ o)) := by
  induction rows generalizing o cache with
  | nil => exact cj_begin_end mode o cache
  | cons row rows ih =>
    let entry := batchEntryWord (comparisonJobWord mode row rows)
    have ht : comparisonJobsCost mode (row :: rows) + 1 =
        comparisonJobsCost mode rows + 1 + comparisonJobCost (mode.getD false) row rows := by
      simp only [comparisonJobsCost]
      omega
    rw [ht, Function.iterate_add_apply, cj_row_runs]
    change _ = some (cjAt .print none [] [] [] ((entry ++ wordBatch (comparisonJobWords mode rows)).reverse ++ o))
    rw [List.reverse_append, List.append_assoc]
    exact ih (entry.reverse ++ o) (if mode.getD false then some false else none)

private theorem comparison_jobs_bounds (mode : Option Bool) (rows : List Word) (L : ℕ) (h : (maskMatrixWord rows).length ≤ L) :
    comparisonJobsCost mode rows ≤ rows.length * (4 * L + 5) ∧
      (wordBatch (comparisonJobWords mode rows)).length ≤ rows.length * (2 * L + 3) := by
  induction rows with
  | nil => simp [comparisonJobsCost, comparisonJobWords, wordBatch]
  | cons row rows ih =>
    change (maskRowWord row ++ maskMatrixWord rows).length ≤ L at h
    rw [List.length_append] at h
    obtain ⟨hTime, hSize⟩ := ih (by omega)
    let size := (comparisonJobBody (mode.getD false) row rows).length
    have hTag := mask_row_word_length row
    have hBody : size ≤ L := by
      cases hMode : mode.getD false <;> simp only [size, comparisonJobBody, hMode, Bool.false_eq_true, ite_false, ite_true, List.length_append] <;> omega
    have hj : comparisonJobCost (mode.getD false) row rows ≤ 4 * L + 5 := by
      change (if mode.getD false then 3 * size + row.length + 5 else 2 * size + row.length + 4) ≤ _
      cases mode.getD false <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
    have he : (batchEntryWord (comparisonJobWord mode row rows)).length ≤ 2 * L + 3 := by
      rw [batch_entry_word_length, comparisonJobWord, List.length_append]
      change 2 * (mode.toList.length + size) + 1 ≤ _
      have hModeSize : mode.toList.length ≤ 1 := by cases mode <;> simp
      omega
    let entry := batchEntryWord (comparisonJobWord mode row rows)
    change comparisonJobCost (mode.getD false) row rows + comparisonJobsCost mode rows ≤ _ ∧
      (entry ++ wordBatch (comparisonJobWords mode rows)).length ≤ _
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul, List.length_append]
    change entry.length ≤ _ at he
    omega

private noncomputable def compareJobMachine (mode : Option Bool) : PolyMachine where
  tm := compareJobTM mode
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  timeBound := Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 8 * Polynomial.X + Polynomial.C 2

/-- Frame each tagged row as a batch entry. Comparison modes prepend
their mode bit, and suffix mode copies the remaining table into the entry. -/
private theorem compare_job_machine_computes (mode : Option Bool) (rows : List Word) :
    (compareJobMachine mode).computes (maskMatrixWord rows) (wordBatch (comparisonJobWords mode rows)) := by
  let w := maskMatrixWord rows
  let out := wordBatch (comparisonJobWords mode rows)
  let steps := out.length + 1 + (comparisonJobsCost mode rows + 1)
  refine ⟨⟨⟨steps, ?_⟩, ?_⟩⟩
  · have hi : initList (compareJobTM mode) w = cjAt .next none w [] [] [] := by
      have hs : (initList (compareJobTM mode) w).stk = cjRegisters w [] [] [] := by funext k; cases k <;> rfl
      exact congrArg (fun S => (⟨some .next, none, S⟩ : CompareJobCfg)) hs
    have h₁ := cj_rows_runs mode rows [] none
    have h₂ := cj_print_runs mode [] out.reverse none
    rw [List.append_nil] at h₁
    rw [List.length_reverse, List.reverse_reverse, List.append_nil] at h₂
    change (cjRun mode)^[steps] (some (initList (compareJobTM mode) (w.map (Equiv.refl Bool).symm))) =
      some (haltList (compareJobTM mode) (out.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, hi, steps]
    rw [Function.iterate_add_apply, h₁]
    exact h₂
  · obtain ⟨hTime, hSize⟩ := comparison_jobs_bounds mode rows w.length le_rfl
    change out.length ≤ _ at hSize
    have hCount : rows.length ≤ w.length := mask_matrix_row_count_le rows
    simp only [compareJobMachine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_pow, Polynomial.eval_C]
    change steps ≤ 6 * w.length ^ 2 + 8 * w.length + 2
    calc
      steps ≤ rows.length * (4 * w.length + 5) + rows.length * (2 * w.length + 3) + 2 := by
        dsimp only [steps]
        omega
      _ = rows.length * (6 * w.length + 8) + 2 := by ring
      _ ≤ w.length * (6 * w.length + 8) + 2 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hCount) _
      _ = _ := by ring

private theorem comparison_job_words_rows (rows : List Word) :
    comparisonJobWords (some false) rows = rows.map (fun row => false :: maskRowWord row) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [comparisonJobWords, comparisonJobWord, Option.toList_some, List.singleton_append, Option.getD_some, comparisonJobBody, Bool.false_eq_true, ite_false, List.map_cons, ih]

private theorem comparison_job_words_suffixes {n : ℕ} (rows : List (Finset (Fin n))) :
    comparisonJobWords (some true) (rows.map vertexMask) = laterShoreJobs rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [List.map_cons, comparisonJobWords, comparisonJobWord, Option.toList_some, List.singleton_append, Option.getD_some, comparisonJobBody, ite_true, laterShoreJobs, shoreCompareWord, ih]

private noncomputable def wholeTableComparisonJobsMachine : PolyMachine :=
  composePolyMachines (framePolyMachine (compareJobMachine (some false)) false) sharedBatchMachine

private theorem whole_table_comparison_jobs_computes {n : ℕ} (rows : List (Finset (Fin n))) :
    wholeTableComparisonJobsMachine.computes (maskMatrixWord (rows.map vertexMask))
      (wordBatch (rows.map fun row => shoreCompareWord false (vertexMask row) (rows.map vertexMask))) := by
  let matrix := maskMatrixWord (rows.map vertexMask)
  let prefixes := (rows.map vertexMask).map (fun row => false :: maskRowWord row)
  have hPrefixes : (compareJobMachine (some false)).computes matrix (wordBatch prefixes) := by
    simpa only [comparison_job_words_rows, matrix, prefixes] using compare_job_machine_computes (some false) (rows.map vertexMask)
  have hAppend : sharedBatchMachine.computes (slackContextWord matrix (wordBatch prefixes))
      (wordBatch (rows.map fun row => shoreCompareWord false (vertexMask row) (rows.map vertexMask))) := by
    simpa only [sharedBatchWord, prefixes, matrix, shoreCompareWord, List.map_map, List.cons_append, Function.comp_def] using
      shared_batch_machine_computes matrix prefixes
  exact compose_poly_machines_computes _ _ _ _ _
    (frame_machine_retains_input _ matrix (wordBatch prefixes) hPrefixes) hAppend

private theorem comparison_job_words_unmarked (rows : List Word) :
    comparisonJobWords none rows = rows.map maskRowWord := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [comparisonJobWords, comparisonJobWord, Option.toList_none, List.nil_append, Option.getD_none,
      comparisonJobBody, Bool.false_eq_true, ite_false, List.map_cons, ih]

private noncomputable def normalizedShoreMatrixMachine : PolyMachine :=
  composePolyMachines coverageFrameMachine keepFrameContextMachine

private theorem normalized_shore_matrix_machine_computes (target potential : Word) (rows : List Word) :
    normalizedShoreMatrixMachine.computes (slackContextWord target (slackContextWord potential (maskMatrixWord rows)))
      (maskMatrixWord rows) :=
  compose_poly_machines_computes _ _ _ _ _ (coverage_frame_machine_computes target potential (maskMatrixWord rows))
    (keep_frame_context_machine_computes (maskMatrixWord rows) target)

private noncomputable def pruningAllowedBatchMachine : PolyMachine :=
  composePolyMachines
    (composePolyMachines wholeTableComparisonJobsMachine (batchMachine shoreCompareMachine))
    (compareJobMachine none)

private theorem pruning_allowed_batch_machine_computes {n : ℕ} (rows : List (Finset (Fin n))) :
    pruningAllowedBatchMachine.computes (maskMatrixWord (rows.map vertexMask))
      (wordBatch ((rows.map (exceptShoreMask rows)).map maskRowWord)) := by
  let table := rows.map vertexMask
  let input (A : Finset (Fin n)) := shoreCompareWord false (vertexMask A) table
  let output (A : Finset (Fin n)) := maskRowWord (exceptShoreMask rows A)
  have hEntries (xs : List (Finset (Fin n))) : List.Forall₂ shoreCompareMachine.computes
      (xs.map input) (xs.map output) := by
    induction xs with
    | nil => exact .nil
    | cons A xs ih => exact .cons (shore_compare_masks_computes false A rows) ih
  have hRun : (batchMachine shoreCompareMachine).computes (wordBatch (rows.map input))
      (maskMatrixWord (rows.map (exceptShoreMask rows))) := by
    simpa only [output, maskMatrixWord, List.flatten_eq_flatMap, List.flatMap_map, id_eq] using
      batch_machine_computes shoreCompareMachine _ _ (hEntries rows)
  have hBatch := compare_job_machine_computes none (rows.map (exceptShoreMask rows))
  rw [comparison_job_words_unmarked] at hBatch
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (whole_table_comparison_jobs_computes rows) hRun)
    hBatch

private noncomputable def pruningLastMaskMachine : PolyMachine :=
  composePolyMachines (compareJobMachine (some true)) (batchMachine shoreCompareMachine)

private theorem pruning_last_mask_machine_computes {n : ℕ} (rows : List (Finset (Fin n))) :
    pruningLastMaskMachine.computes (maskMatrixWord (rows.map vertexMask)) (lastOccurrenceMask rows) := by
  have hEntries (xs : List (Finset (Fin n))) :
      List.Forall₂ shoreCompareMachine.computes (laterShoreJobs xs) ((lastOccurrenceMask xs).map fun b => [b]) := by
    induction xs with
    | nil => exact .nil
    | cons A xs ih => exact .cons (shore_compare_absent_computes A xs) ih
  have hFlatten (w : Word) : (w.map (fun b => [b])).flatten = w := by
    induction w with
    | nil => rfl
    | cons b w ih => change b :: (w.map (fun b => [b])).flatten = b :: w; rw [ih]
  have hJobs := compare_job_machine_computes (some true) (rows.map vertexMask)
  rw [comparison_job_words_suffixes] at hJobs
  have hRun := batch_machine_computes shoreCompareMachine _ _ (hEntries rows)
  rw [hFlatten] at hRun
  exact compose_poly_machines_computes _ _ _ _ _ hJobs hRun

private noncomputable def normalizedDeletionTaskMachine : PolyMachine :=
  composePolyMachines
    (pairOutputMachine pruningCoverageMachine (composePolyMachines normalizedShoreMatrixMachine pruningAllowedBatchMachine))
    sharedBatchMachine

private theorem normalized_deletion_tasks_machine_computes (wire : Word) {n : ℕ} (Z : Finset (Fin n))
    (potential : Word) (rows : List (Finset (Fin n))) (hRead : readNormalizedShoreReport wire = some ⟨n, Z, potential, rows⟩) :
    normalizedDeletionTaskMachine.computes wire
      (sharedBatchWord (maskMatrixWord (pairCoverageRows Z rows)) ((rows.map (exceptShoreMask rows)).map maskRowWord)) := by
  have hMatrix := normalized_shore_matrix_machine_computes (vertexMask Z) potential (rows.map vertexMask)
  rw [← (read_normalized_shore_report_sound wire Z potential rows hRead).2] at hMatrix
  have hAllowed := compose_poly_machines_computes _ _ _ _ _ hMatrix (pruning_allowed_batch_machine_computes rows)
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (pruning_coverage_machine_computes wire Z potential rows hRead) hAllowed)
    (shared_batch_machine_computes (maskMatrixWord (pairCoverageRows Z rows))
      ((rows.map (exceptShoreMask rows)).map maskRowWord))

private noncomputable def lastTrialEntryMachine : PolyMachine :=
  composePolyMachines (mapWordMachine (fun bit => [true, bit]) [false]) batchEntryMachine

private theorem last_trial_entry_machine_computes (flags : Word) :
    lastTrialEntryMachine.computes flags (batchEntryWord (pruneTrialTask [] flags)) := by
  have hTag : (mapWordMachine (fun bit => [true, bit]) [false]).computes flags (maskRowWord flags) :=
    map_word_machine_computes _ _ flags
  simpa only [lastTrialEntryMachine, pruneTrialTask, maskMatrixWord, List.flatMap_nil, List.append_nil] using
    compose_poly_machines_computes _ _ _ _ _ hTag (batch_entry_machine_computes (maskRowWord flags))

private noncomputable def normalizedPruningTaskMachine : PolyMachine :=
  let lastMask := composePolyMachines normalizedShoreMatrixMachine pruningLastMaskMachine
  let initial := composePolyMachines lastMask (mapWordMachine (fun _ => [true]) [])
  let lastTask := composePolyMachines lastMask lastTrialEntryMachine
  let tasks := composePolyMachines (pairOutputMachine normalizedDeletionTaskMachine lastTask) stripPrefixMachine
  let metadata := composePolyMachines takeFramePayloadMachine (framePolyMachine batchEntryMachine true)
  pairOutputMachine metadata (pairOutputMachine initial tasks)

/-- Build the complete pruning fold input from the normalized shore report. -/
private theorem normalized_pruning_task_machine_computes (wire packed : Word)
    (hPacked : normalizedPruningTasks wire = some packed) :
    normalizedPruningTaskMachine.computes wire packed := by
  cases hRead : readNormalizedShoreReport wire with
  | none => simp only [normalizedPruningTasks, hRead, Option.map_none, reduceCtorEq] at hPacked
  | some decoded =>
    obtain ⟨n, Z, potential, rows⟩ := decoded
    let matrix := maskMatrixWord (rows.map vertexMask)
    let last := lastOccurrenceMask rows
    let coverage := maskMatrixWord (pairCoverageRows Z rows)
    let allowed := rows.map (exceptShoreMask rows)
    let trialBatch := sharedBatchWord coverage (allowed.map maskRowWord)
    let lastEntry := batchEntryWord (pruneTrialTask [] last)
    let initial := List.replicate rows.length true
    have hWire : wire = slackContextWord (vertexMask Z) (slackContextWord potential matrix) :=
      (read_normalized_shore_report_sound wire Z potential rows hRead).2
    have hMatrix := normalized_shore_matrix_machine_computes (vertexMask Z) potential (rows.map vertexMask)
    rw [← hWire] at hMatrix
    have hLast := compose_poly_machines_computes _ _ _ _ _ hMatrix (pruning_last_mask_machine_computes rows)
    have hTrueBits (w : Word) : w.flatMap (fun _ => [true]) = List.replicate w.length true := by
      induction w with
      | nil => rfl
      | cons b w ih => simp only [List.flatMap_cons, List.singleton_append, ih, List.length_cons, List.replicate_succ]
    have hInitial : (mapWordMachine (fun _ => [true]) []).computes last initial := by
      simpa only [List.append_nil, hTrueBits, last, last_occurrence_mask_length, initial] using
        map_word_machine_computes (fun _ => [true]) [] last
    have hLastEntry := compose_poly_machines_computes _ _ _ _ _ hLast (last_trial_entry_machine_computes last)
    have hDeletion := normalized_deletion_tasks_machine_computes wire Z potential rows hRead
    have hTasks := compose_poly_machines_computes _ _ _ _ _
      (pair_output_machine_computes _ _ _ _ _ hDeletion hLastEntry) (strip_prefix_machine_computes trialBatch lastEntry)
    have hPayload := take_frame_payload_computes (vertexMask Z) (slackContextWord potential matrix)
    rw [← hWire] at hPayload
    have hFramedMetadata : (framePolyMachine batchEntryMachine true).computes (slackContextWord potential matrix)
        (retainedReportMetadata potential (rows.map vertexMask)) := by
      simpa only [retainedReportMetadata, slackContextWord, batchEntryWord, wordBatch, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append, matrix] using
        frame_machine_maps_payload batchEntryMachine potential matrix (batchEntryWord matrix) (batch_entry_machine_computes matrix)
    have hMetadata := compose_poly_machines_computes _ _ _ _ _ hPayload hFramedMetadata
    have hFold := pair_output_machine_computes _ _ _ _ _
      (compose_poly_machines_computes _ _ _ _ _ hLast hInitial) hTasks
    have hOut : packed = slackContextWord (retainedReportMetadata potential (rows.map vertexMask))
        (slackContextWord initial (trialBatch ++ lastEntry)) := by
      simp only [normalizedPruningTasks, hRead, Option.map_some, Option.some.injEq, expandedPruningData] at hPacked
      rw [← hPacked]
      have hFormatted := format_pruning_tasks_with_broadcast potential (rows.map vertexMask) coverage allowed last
      simpa only [formatPruningTasksWithBatch, formatPruningTasks, formatPruningBatch, pruneFoldWord, pruneFoldTasks,
        pruneFoldTasksWithCoverage, List.length_map, initial, trialBatch, lastEntry, allowed, coverage, last] using hFormatted.symm
    rw [hOut]
    exact pair_output_machine_computes _ _ _ _ _ hMetadata hFold

end BoundedWeights.ExactLP
