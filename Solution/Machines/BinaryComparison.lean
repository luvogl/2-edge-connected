module

public import Solution.Machines.BinaryValues
public import Solution.Machines.Framing
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader

/-! Compare padded binary fields in linear time.

Adapted from `forest-augmentation/Solution/Machines/BinaryArithmetic.lean` at revision `ff10561`.
-/

public section
set_option autoImplicit false

namespace BoundedWeights

open Function Turing

private def binaryLessStep (lt a b : Bool) : Bool := if a = b then lt else b

private def binaryLessScan : Word → Word → Bool → Bool
  | [], [], lt => lt
  | [], b :: right, lt => binaryLessScan [] right (binaryLessStep lt false b)
  | a :: left, [], lt => binaryLessScan left [] (binaryLessStep lt a false)
  | a :: left, b :: right, lt => binaryLessScan left right (binaryLessStep lt a b)
termination_by left right _ => left.length + right.length
decreasing_by
  all_goals simp_wf
  omega

private theorem binary_less_step_value (lt a b : Bool) (x y : ℕ) :
    (decide (x < y) || (decide (x = y) && binaryLessStep lt a b)) =
      (decide (2 * x + a.toNat < 2 * y + b.toNat) ||
        (decide (2 * x + a.toNat = 2 * y + b.toNat) && lt)) := by
  cases a <;> cases b <;> cases lt <;> apply Bool.eq_iff_iff.mpr <;>
    simp [binaryLessStep, Bool.or_eq_true, decide_eq_true_eq] <;> omega

private theorem binary_less_scan_value (left right : Word) (lt : Bool) :
    binaryLessScan left right lt =
      (decide (binaryValue left < binaryValue right) ||
        (decide (binaryValue left = binaryValue right) && lt)) := by
  have hZero : binaryValue ([] : Word) = 0 := rfl
  induction left generalizing right lt with
  | nil =>
    induction right generalizing lt with
    | nil => simp [binaryLessScan]
    | cons b right ih =>
      rw [binaryLessScan, ih, binaryValue_cons, hZero]
      simpa only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] using
        binary_less_step_value lt false b 0 (binaryValue right)
  | cons a left ih =>
    cases right with
    | nil =>
      rw [binaryLessScan, ih, binaryValue_cons, hZero]
      simpa only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] using
        binary_less_step_value lt a false (binaryValue left) 0
    | cons b right =>
      rw [binaryLessScan, ih, binaryValue_cons, binaryValue_cons]
      exact binary_less_step_value lt a b (binaryValue left) (binaryValue right)

private inductive BinaryLessStack
  | wire | left | scratch
  deriving DecidableEq

private instance : Fintype BinaryLessStack where
  elems := {.wire, .left, .scratch}
  complete k := by cases k <;> simp

private inductive BinaryLessPhase
  | length | takeLeft | restoreLeft | scan
  deriving DecidableEq

private instance : Fintype BinaryLessPhase where
  elems := {.length, .takeLeft, .restoreLeft, .scan}
  complete p := by cases p <;> simp

private abbrev BinaryLessMemory := Option Bool × Option Bool × Bool
private abbrev BinaryLessStmt := TM2.Stmt (fun _ : BinaryLessStack => Bool) BinaryLessPhase BinaryLessMemory
private abbrev BinaryLessCfg := TM2.Cfg (fun _ : BinaryLessStack => Bool) BinaryLessPhase BinaryLessMemory

private def blGoto (p : BinaryLessPhase) : BinaryLessStmt := .goto fun _ => p
private def blPop (k : BinaryLessStack) (q : BinaryLessStmt) : BinaryLessStmt := .pop k (fun s b => (b, s.2)) q
private def blPresent (s : BinaryLessMemory) : Bool := s.1.isSome
private def blBit (s : BinaryLessMemory) : Bool := s.1.getD false

private def binaryLessProgram : BinaryLessPhase → BinaryLessStmt
  | .length => blPop .wire (.branch blPresent
      (.branch blBit (.push .left (fun _ => true) (blGoto .length)) (blGoto .takeLeft)) .halt)
  | .takeLeft => blPop .left (.branch blPresent
      (blPop .wire (.branch blPresent (.push .scratch blBit (blGoto .takeLeft)) .halt)) (blGoto .restoreLeft))
  | .restoreLeft => blPop .scratch (.branch blPresent (.push .left blBit (blGoto .restoreLeft)) (blGoto .scan))
  | .scan => .pop .left (fun s b => (s.1, b, s.2.2))
      (blPop .wire (.branch (fun s => s.1.isSome || s.2.1.isSome)
        (.load (fun s => (s.1, s.2.1, binaryLessStep s.2.2 (s.2.1.getD false) (blBit s))) (blGoto .scan))
        (.push .wire (fun s => s.2.2) (.load (fun _ => (none, none, false)) .halt))))

private abbrev binaryLessTM : FinTM2 where
  K := BinaryLessStack
  k₀ := .wire
  k₁ := .wire
  Γ := fun _ => Bool
  Λ := BinaryLessPhase
  main := .length
  σ := BinaryLessMemory
  initialState := (none, none, false)
  m := binaryLessProgram

private def blStacks (wire left scratch : Word) : BinaryLessStack → Word
  | .wire => wire
  | .left => left
  | .scratch => scratch

private theorem bl_set_wire (w l s b : Word) : update (blStacks w l s) .wire b = blStacks b l s := by
  funext k; cases k <;> rfl
private theorem bl_set_left (w l s b : Word) : update (blStacks w l s) .left b = blStacks w b s := by
  funext k; cases k <;> rfl
private theorem bl_set_scratch (w l s b : Word) : update (blStacks w l s) .scratch b = blStacks w l b := by
  funext k; cases k <;> rfl

private abbrev blAt (phase : BinaryLessPhase) (mem : BinaryLessMemory) (w l s : Word) : BinaryLessCfg :=
  ⟨some phase, mem, blStacks w l s⟩

private abbrev blRun : Option BinaryLessCfg → Option BinaryLessCfg := fun c => c.bind binaryLessTM.step

private theorem bl_run_after {a b c : BinaryLessCfg} {n : ℕ}
    (hab : binaryLessTM.step a = some b) (hbc : blRun^[n] (some b) = some c) :
    blRun^[n + 1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change blRun^[n] (binaryLessTM.step a) = some c
  rwa [hab]

private theorem bl_length_runs (n : ℕ) (w l : Word) (cache : Option Bool) :
    blRun^[n + 1] (some (blAt .length (cache, none, false) (List.replicate n true ++ false :: w) l [])) =
      some (blAt .takeLeft (some false, none, false) w (List.replicate n true ++ l) []) := by
  induction n generalizing l cache with
  | zero =>
    change some (TM2.stepAux (binaryLessProgram .length) _ _) = _
    simp [binaryLessProgram, blPop, blPresent, blBit, blGoto, TM2.stepAux, blStacks, bl_set_wire]
  | succ n ih =>
    let tail := List.replicate n true ++ false :: w
    have h : binaryLessTM.step (blAt .length (cache, none, false) (true :: tail) l []) =
        some (blAt .length (some true, none, false) tail (true :: l) []) := by
      change some (TM2.stepAux (binaryLessProgram .length) _ _) = _
      simp [binaryLessProgram, blPop, blPresent, blBit, blGoto, TM2.stepAux, blStacks, bl_set_wire, bl_set_left]
    apply bl_run_after h
    simpa only [tail, List.replicate_succ', List.append_assoc, List.singleton_append] using ih (true :: l) (some true)

private theorem bl_take_left_runs (l w scratch : Word) (cache : Option Bool) :
    blRun^[l.length + 1]
      (some (blAt .takeLeft (cache, none, false) (l ++ w) (List.replicate l.length true) scratch)) =
        some (blAt .restoreLeft (none, none, false) w [] (l.reverse ++ scratch)) := by
  induction l generalizing scratch cache with
  | nil =>
    change some (TM2.stepAux (binaryLessProgram .takeLeft) _ _) = _
    simp [binaryLessProgram, blPop, blPresent, blGoto, TM2.stepAux, blStacks, bl_set_left]
  | cons b l ih =>
    have h : binaryLessTM.step (blAt .takeLeft (cache, none, false) (b :: (l ++ w))
        (true :: List.replicate l.length true) scratch) =
        some (blAt .takeLeft (some b, none, false) (l ++ w) (List.replicate l.length true) (b :: scratch)) := by
      change some (TM2.stepAux (binaryLessProgram .takeLeft) _ _) = _
      simp [binaryLessProgram, blPop, blPresent, blBit, blGoto, TM2.stepAux, blStacks, bl_set_left,
        bl_set_wire, bl_set_scratch]
    simp only [List.length_cons, List.cons_append, List.replicate_succ]
    apply bl_run_after h
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using ih (b :: scratch) (some b)

private theorem bl_restore_runs (scratch w l : Word) (cache : Option Bool) :
    blRun^[scratch.length + 1] (some (blAt .restoreLeft (cache, none, false) w l scratch)) =
      some (blAt .scan (none, none, false) w (scratch.reverse ++ l) []) := by
  induction scratch generalizing l cache with
  | nil =>
    change some (TM2.stepAux (binaryLessProgram .restoreLeft) _ _) = _
    simp [binaryLessProgram, blPop, blPresent, blGoto, TM2.stepAux, blStacks, bl_set_scratch]
  | cons b scratch ih =>
    have h : binaryLessTM.step (blAt .restoreLeft (cache, none, false) w l (b :: scratch)) =
        some (blAt .restoreLeft (some b, none, false) w (b :: l) scratch) := by
      change some (TM2.stepAux (binaryLessProgram .restoreLeft) _ _) = _
      simp [binaryLessProgram, blPop, blPresent, blBit, blGoto, TM2.stepAux, blStacks, bl_set_left, bl_set_scratch]
    apply bl_run_after h
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using ih (b :: l) (some b)

private theorem bl_scan_step (right left : Word) (lt : Bool) (b a : Option Bool)
    (h : left ≠ [] ∨ right ≠ []) :
    binaryLessTM.step (blAt .scan (b, a, lt) right left []) =
      some (blAt .scan (right.head?, left.head?, binaryLessStep lt (left.head?.getD false)
        (right.head?.getD false)) right.tail left.tail []) := by
  cases left <;> cases right <;> simp at h
  all_goals change some (TM2.stepAux (binaryLessProgram .scan) _ _) = _
  all_goals simp [binaryLessProgram, blPop, blBit, blGoto, TM2.stepAux, blStacks, bl_set_wire, bl_set_left]

private theorem bl_scan_runs (left right : Word) (lt : Bool) (a b : Option Bool) :
    ∃ n, n ≤ left.length + right.length + 1 ∧ blRun^[n] (some (blAt .scan (b, a, lt) right left [])) =
      some (haltList binaryLessTM [binaryLessScan left right lt]) := by
  cases left with
  | nil =>
    cases right with
    | nil =>
      refine ⟨1, by decide, ?_⟩
      change some (TM2.stepAux (binaryLessProgram .scan) _ _) = _
      simp only [binaryLessProgram, blPop, TM2.stepAux, blStacks, bl_set_wire, bl_set_left, List.head?_nil,
        List.tail_nil, Option.isSome_none, Bool.or_false, Bool.cond_false, binaryLessScan]
      have hs : (haltList binaryLessTM [lt]).stk = blStacks [lt] [] [] := by funext k; cases k <;> rfl
      exact congrArg (fun S => some (⟨none, (none, none, false), S⟩ : BinaryLessCfg)) hs.symm
    | cons r right =>
      have hStep := bl_scan_step (r :: right) [] lt b a (Or.inr (List.cons_ne_nil _ _))
      obtain ⟨n, hn, hRun⟩ := bl_scan_runs [] right (binaryLessStep lt false r) none (some r)
      refine ⟨n + 1, ?_, ?_⟩
      · simp only [List.length_nil, List.length_cons] at hn ⊢
        omega
      · rw [binaryLessScan]
        exact bl_run_after hStep hRun
  | cons l left =>
    cases right with
    | nil =>
      have hStep := bl_scan_step [] (l :: left) lt b a (Or.inl (List.cons_ne_nil _ _))
      obtain ⟨n, hn, hRun⟩ := bl_scan_runs left [] (binaryLessStep lt l false) (some l) none
      refine ⟨n + 1, ?_, ?_⟩
      · simp only [List.length_nil, List.length_cons] at hn ⊢
        omega
      · rw [binaryLessScan]
        exact bl_run_after hStep hRun
    | cons r right =>
      have hStep := bl_scan_step (r :: right) (l :: left) lt b a (Or.inl (List.cons_ne_nil _ _))
      obtain ⟨n, hn, hRun⟩ := bl_scan_runs left right (binaryLessStep lt l r) (some l) (some r)
      refine ⟨n + 1, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · rw [binaryLessScan]
        exact bl_run_after hStep hRun
termination_by left.length + right.length
decreasing_by
  all_goals simp_wf
  omega

noncomputable def Machine.lessBinary : Machine where
  tm := binaryLessTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  bound := Polynomial.C 3 * Polynomial.X + Polynomial.C 4

/-- Compare little-endian fields, allowing either field to have high zero
padding. Each newly read differing bit takes precedence over lower bits. -/
theorem Machine.runs_lessBinary (left right : Word) :
    Machine.lessBinary.runs (frameWord left right) [decide (binaryValue left < binaryValue right)] := by
  let w := frameWord left right
  let out := [decide (binaryValue left < binaryValue right)]
  obtain ⟨n, hn, hScan⟩ := bl_scan_runs left right false none none
  simp only [binary_less_scan_value, Bool.and_false, Bool.or_false] at hScan
  let steps := n + (left.length + 1) + (left.length + 1) + (left.length + 1)
  refine ⟨⟨⟨steps, ?_⟩, ?_⟩⟩
  · have hInit : initList binaryLessTM w = blAt .length (none, none, false) w [] [] := by
      have hs : (initList binaryLessTM w).stk = blStacks w [] [] := by
        funext k
        cases k <;> simp [initList, blStacks]
      exact congrArg (fun S => (⟨some .length, (none, none, false), S⟩ : BinaryLessCfg)) hs
    have h₁ := bl_length_runs left.length (left ++ right) [] none
    have h₂ := bl_take_left_runs left right [] (some false)
    have h₃ := bl_restore_runs left.reverse right [] none
    simp only [List.append_nil, List.length_reverse, List.reverse_reverse] at h₁ h₂ h₃
    change blRun^[steps] (some (initList binaryLessTM (w.map (Equiv.refl Bool).symm))) =
      some (haltList binaryLessTM (out.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, hInit, steps]
    change blRun^[_] (some (blAt .length (none, none, false)
      (List.replicate left.length true ++ false :: (left ++ right)) [] [])) = _
    rw [Function.iterate_add_apply, h₁, Function.iterate_add_apply, h₂, Function.iterate_add_apply, h₃]
    exact hScan
  · have hw : w.length = 2 * left.length + 1 + right.length := frameWord_length _ _
    simp only [Machine.lessBinary, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change steps ≤ 3 * w.length + 4
    dsimp only [steps]
    omega

end BoundedWeights
