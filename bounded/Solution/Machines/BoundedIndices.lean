module

public import Model
import Solution.Machines.Framing

/-! Convert a bounded length-prefixed binary index to unary in polynomial time.

Adapted from forest-augmentation, revision ff10561.
-/

public section
set_option autoImplicit false

namespace BoundedWeights

open Function Turing

@[expose] def unaryIndexWord (i : ℕ) : Word := List.replicate i true ++ [false]

private def binaryIndexStep (acc : ℕ) (bit : Bool) : ℕ := 2 * acc + bit.toNat

private theorem binary_index_step_le (acc : ℕ) (bit : Bool) : acc ≤ binaryIndexStep acc bit := by
  unfold binaryIndexStep
  omega

private theorem binary_index_fold_le (digits : Word) (acc : ℕ) :
    acc ≤ digits.foldl binaryIndexStep acc := by
  induction digits generalizing acc with
  | nil => exact le_rfl
  | cons bit digits ih => exact (binary_index_step_le acc bit).trans (ih (binaryIndexStep acc bit))

private theorem binary_index_fold_nat (i : ℕ) :
    (Computability.encodeNat i).reverse.foldl binaryIndexStep 0 = i := by
  rw [List.foldl_reverse]
  have hp (p : PosNum) : (Computability.encodePosNum p).foldr (fun bit acc => binaryIndexStep acc bit) 0 = (p : ℕ) := by
    induction p with
    | one => rfl
    | bit0 p ih =>
      rw [Computability.encodePosNum, List.foldr_cons, ih]
      simp only [binaryIndexStep, Bool.toNat_false, Nat.add_zero, PosNum.cast_bit0, two_mul]
    | bit1 p ih =>
      rw [Computability.encodePosNum, List.foldr_cons, ih]
      simp only [binaryIndexStep, Bool.toNat_true, PosNum.cast_bit1, two_mul]
  rw [← Num.to_of_nat i]
  unfold Computability.encodeNat
  rw [Num.of_to_nat]
  cases (i : Num) with
  | zero => rfl
  | pos p => exact hp p

private inductive BinaryIndexStack
  | wire | tally | digits | scratch
  deriving DecidableEq

private instance : Fintype BinaryIndexStack where
  elems := {.wire, .tally, .digits, .scratch}
  complete k := by cases k <;> simp

private inductive BinaryIndexPhase
  | length | takeDigits | nextBit | double | restore | print
  deriving DecidableEq

private instance : Fintype BinaryIndexPhase where
  elems := {.length, .takeDigits, .nextBit, .double, .restore, .print}
  complete p := by cases p <;> simp

private abbrev BinaryIndexStmt := TM2.Stmt (fun _ : BinaryIndexStack => Bool) BinaryIndexPhase (Option Bool)
private abbrev BinaryIndexCfg := TM2.Cfg (fun _ : BinaryIndexStack => Bool) BinaryIndexPhase (Option Bool)

private def biGoto (p : BinaryIndexPhase) : BinaryIndexStmt := .goto fun _ => p
private def biPop (k : BinaryIndexStack) (q : BinaryIndexStmt) : BinaryIndexStmt := .pop k (fun _ b => b) q
private def biBit (cache : Option Bool) : Bool := cache.getD false

private def binaryIndexProgram : BinaryIndexPhase → BinaryIndexStmt
  | .length => biPop .wire (.branch Option.isSome
      (.branch biBit (.push .tally (fun _ => true) (biGoto .length)) (biGoto .takeDigits)) .halt)
  | .takeDigits => biPop .tally (.branch Option.isSome
      (biPop .wire (.branch Option.isSome (.push .digits biBit (biGoto .takeDigits)) .halt)) (biGoto .nextBit))
  | .nextBit => biPop .digits (.branch Option.isSome
      (.branch biBit (.push .scratch (fun _ => true) (biGoto .double)) (biGoto .double))
      (.push .wire (fun _ => false) (biGoto .print)))
  | .double => biPop .tally (.branch Option.isSome
      (.push .scratch (fun _ => true) (.push .scratch (fun _ => true) (biGoto .double))) (biGoto .restore))
  | .restore => biPop .scratch (.branch Option.isSome
      (.push .tally (fun _ => true) (biGoto .restore)) (biGoto .nextBit))
  | .print => biPop .tally (.branch Option.isSome (.push .wire (fun _ => true) (biGoto .print)) .halt)

private abbrev binaryIndexTM : FinTM2 where
  K := BinaryIndexStack
  k₀ := .wire
  k₁ := .wire
  Γ := fun _ => Bool
  Λ := BinaryIndexPhase
  main := .length
  σ := Option Bool
  initialState := none
  m := binaryIndexProgram

private def biStacks (wire tally digits scratch : Word) : BinaryIndexStack → Word
  | .wire => wire
  | .tally => tally
  | .digits => digits
  | .scratch => scratch

private theorem bi_set_wire (w t d s x : Word) : update (biStacks w t d s) .wire x = biStacks x t d s := by
  funext k; cases k <;> rfl
private theorem bi_set_tally (w t d s x : Word) : update (biStacks w t d s) .tally x = biStacks w x d s := by
  funext k; cases k <;> rfl
private theorem bi_set_digits (w t d s x : Word) : update (biStacks w t d s) .digits x = biStacks w t x s := by
  funext k; cases k <;> rfl
private theorem bi_set_scratch (w t d s x : Word) : update (biStacks w t d s) .scratch x = biStacks w t d x := by
  funext k; cases k <;> rfl

private abbrev biAt (phase : BinaryIndexPhase) (cache : Option Bool) (w t d s : Word) : BinaryIndexCfg :=
  ⟨some phase, cache, biStacks w t d s⟩

private abbrev biRun : Option BinaryIndexCfg → Option BinaryIndexCfg := fun c => c.bind binaryIndexTM.step

private theorem bi_run_after {a b c : BinaryIndexCfg} {n : ℕ}
    (hab : binaryIndexTM.step a = some b) (hbc : biRun^[n] (some b) = some c) :
    biRun^[n + 1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change biRun^[n] (binaryIndexTM.step a) = some c
  rwa [hab]

private theorem bi_length_runs (count : ℕ) (w tally : Word) (cache : Option Bool) :
    biRun^[count + 1] (some (biAt .length cache (List.replicate count true ++ false :: w) tally [] [])) =
      some (biAt .takeDigits (some false) w (List.replicate count true ++ tally) [] []) := by
  induction count generalizing tally cache with
  | zero =>
    change some (TM2.stepAux (binaryIndexProgram .length) _ _) = _
    simp [binaryIndexProgram, biPop, biBit, biGoto, TM2.stepAux, biStacks, bi_set_wire]
  | succ count ih =>
    let tail := List.replicate count true ++ false :: w
    have h : binaryIndexTM.step (biAt .length cache (true :: tail) tally [] []) =
        some (biAt .length (some true) tail (true :: tally) [] []) := by
      change some (TM2.stepAux (binaryIndexProgram .length) _ _) = _
      simp [binaryIndexProgram, biPop, biBit, biGoto, TM2.stepAux, biStacks, bi_set_wire, bi_set_tally]
    apply bi_run_after h
    simpa only [tail, List.replicate_succ', List.append_assoc, List.singleton_append] using ih (true :: tally) (some true)

private theorem bi_take_digits_runs (digits w saved : Word) (cache : Option Bool) :
    biRun^[digits.length + 1] (some (biAt .takeDigits cache (digits ++ w) (List.replicate digits.length true) saved [])) =
      some (biAt .nextBit none w [] (digits.reverse ++ saved) []) := by
  induction digits generalizing saved cache with
  | nil =>
    change some (TM2.stepAux (binaryIndexProgram .takeDigits) _ _) = _
    simp [binaryIndexProgram, biPop, biGoto, TM2.stepAux, biStacks, bi_set_tally]
  | cons bit digits ih =>
    have h : binaryIndexTM.step (biAt .takeDigits cache (bit :: (digits ++ w))
        (true :: List.replicate digits.length true) saved []) =
        some (biAt .takeDigits (some bit) (digits ++ w) (List.replicate digits.length true) (bit :: saved) []) := by
      change some (TM2.stepAux (binaryIndexProgram .takeDigits) _ _) = _
      simp [binaryIndexProgram, biPop, biBit, biGoto, TM2.stepAux, biStacks, bi_set_tally, bi_set_wire, bi_set_digits]
    simp only [List.length_cons, List.replicate_succ, List.cons_append]
    apply bi_run_after h
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using ih (bit :: saved) (some bit)

private theorem bi_double_runs (acc : ℕ) (w digits scratch : Word) (cache : Option Bool) :
    biRun^[acc + 1] (some (biAt .double cache w (List.replicate acc true) digits scratch)) =
      some (biAt .restore none w [] digits (List.replicate (2 * acc) true ++ scratch)) := by
  induction acc generalizing scratch cache with
  | zero =>
    change some (TM2.stepAux (binaryIndexProgram .double) _ _) = _
    simp [binaryIndexProgram, biPop, biGoto, TM2.stepAux, biStacks, bi_set_tally]
  | succ acc ih =>
    have h : binaryIndexTM.step (biAt .double cache w (true :: List.replicate acc true) digits scratch) =
        some (biAt .double (some true) w (List.replicate acc true) digits (true :: true :: scratch)) := by
      change some (TM2.stepAux (binaryIndexProgram .double) _ _) = _
      simp [binaryIndexProgram, biPop, biGoto, TM2.stepAux, biStacks, bi_set_tally, bi_set_scratch]
    apply bi_run_after h
    rw [Nat.mul_succ, List.replicate_add, List.append_assoc]
    exact ih (true :: true :: scratch) (some true)

private theorem bi_restore_runs (count : ℕ) (w tally digits : Word) (cache : Option Bool) :
    biRun^[count + 1] (some (biAt .restore cache w tally digits (List.replicate count true))) =
      some (biAt .nextBit none w (List.replicate count true ++ tally) digits []) := by
  induction count generalizing tally cache with
  | zero =>
    change some (TM2.stepAux (binaryIndexProgram .restore) _ _) = _
    simp [binaryIndexProgram, biPop, biGoto, TM2.stepAux, biStacks, bi_set_scratch]
  | succ count ih =>
    have h : binaryIndexTM.step (biAt .restore cache w tally digits (true :: List.replicate count true)) =
        some (biAt .restore (some true) w (true :: tally) digits (List.replicate count true)) := by
      change some (TM2.stepAux (binaryIndexProgram .restore) _ _) = _
      simp [binaryIndexProgram, biPop, biGoto, TM2.stepAux, biStacks, bi_set_scratch, bi_set_tally]
    apply bi_run_after h
    simpa only [List.replicate_succ', List.append_assoc, List.singleton_append] using ih (true :: tally) (some true)

private theorem bi_next_bit (bit : Bool) (w tally digits : Word) (cache : Option Bool) :
    binaryIndexTM.step (biAt .nextBit cache w tally (bit :: digits) []) =
      some (biAt .double (some bit) w tally digits (List.replicate bit.toNat true)) := by
  cases bit <;> change some (TM2.stepAux (binaryIndexProgram .nextBit) _ _) = _
  all_goals simp [binaryIndexProgram, biPop, biBit, biGoto, TM2.stepAux, biStacks, bi_set_digits, bi_set_scratch,
    List.replicate_succ]

private theorem bi_scan_runs (digits w : Word) (acc : ℕ) (cache : Option Bool) :
    ∃ steps, steps ≤ digits.length * (3 * digits.foldl binaryIndexStep acc + 4) + 1 ∧
      biRun^[steps] (some (biAt .nextBit cache w (List.replicate acc true) digits [])) =
        some (biAt .print none (false :: w) (List.replicate (digits.foldl binaryIndexStep acc) true) [] []) := by
  induction digits generalizing acc cache with
  | nil =>
    refine ⟨1, by simp, ?_⟩
    change some (TM2.stepAux (binaryIndexProgram .nextBit) _ _) = _
    simp [binaryIndexProgram, biPop, biGoto, TM2.stepAux, biStacks, bi_set_digits, bi_set_wire]
  | cons bit bits ih =>
    let next := binaryIndexStep acc bit
    let final := bits.foldl binaryIndexStep next
    have hCount : List.replicate (2 * acc) true ++ List.replicate bit.toNat true = List.replicate next true := by
      change _ = List.replicate (2 * acc + bit.toNat) true
      rw [List.replicate_add]
    have h₁ := bi_next_bit bit w (List.replicate acc true) bits cache
    have h₂ := bi_double_runs acc w bits (List.replicate bit.toNat true) (some bit)
    have h₃ := bi_restore_runs next w [] bits none
    rw [hCount] at h₂
    rw [List.append_nil] at h₃
    obtain ⟨steps, hSteps, hNext⟩ := ih next none
    refine ⟨steps + (next + 1) + (acc + 1) + 1, ?_, ?_⟩
    · change steps ≤ bits.length * (3 * final + 4) + 1 at hSteps
      change steps + (next + 1) + (acc + 1) + 1 ≤ (bits.length + 1) * (3 * final + 4) + 1
      have ha : acc ≤ next := binary_index_step_le acc bit
      have hn : next ≤ final := binary_index_fold_le bits next
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · apply bi_run_after h₁
      rw [Function.iterate_add_apply, h₂, Function.iterate_add_apply, h₃]
      exact hNext

private theorem bi_print_runs (count : ℕ) (w : Word) (cache : Option Bool) :
    biRun^[count + 1] (some (biAt .print cache w (List.replicate count true) [] [])) =
      some (haltList binaryIndexTM (List.replicate count true ++ w)) := by
  induction count generalizing w cache with
  | zero =>
    change some (TM2.stepAux (binaryIndexProgram .print) _ _) = _
    simp only [binaryIndexProgram, biPop, TM2.stepAux, biStacks, List.replicate_zero, List.head?_nil, List.tail_nil,
      Option.isSome_none, Bool.cond_false, bi_set_tally, List.nil_append]
    have hs : (haltList binaryIndexTM w).stk = biStacks w [] [] [] := by funext k; cases k <;> rfl
    exact congrArg (fun S => some (⟨none, none, S⟩ : BinaryIndexCfg)) hs.symm
  | succ count ih =>
    have h : binaryIndexTM.step (biAt .print cache w (true :: List.replicate count true) [] []) =
        some (biAt .print (some true) (true :: w) (List.replicate count true) [] []) := by
      change some (TM2.stepAux (binaryIndexProgram .print) _ _) = _
      simp [binaryIndexProgram, biPop, biGoto, TM2.stepAux, biStacks, bi_set_tally, bi_set_wire]
    apply bi_run_after h
    exact (ih (true :: w) (some true)).trans
      (by rw [List.replicate_succ', List.append_assoc, List.singleton_append]; rfl)

noncomputable def boundedBinaryIndexMachine : Machine where
  tm := binaryIndexTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  bound := Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 7 * Polynomial.X + Polynomial.C 5

/-- Convert a binary index to unary when its value is bounded by the
length of the accompanying word. The accompanying bits are preserved. -/
theorem Machine.runs_boundedBinaryIndex (i : ℕ) (w : Word) (hi : i ≤ w.length) :
    boundedBinaryIndexMachine.runs (natWord i ++ w) (unaryIndexWord i ++ w) := by
  let digits := Computability.encodeNat i
  let input := natWord i ++ w
  let out := unaryIndexWord i ++ w
  obtain ⟨scan, hScan, hRun⟩ := bi_scan_runs digits.reverse w 0 none
  rw [binary_index_fold_nat i] at hRun hScan
  rw [List.length_reverse] at hScan
  let steps := i + 1 + scan + (digits.length + 1) + (digits.length + 1)
  refine ⟨⟨⟨steps, ?_⟩, ?_⟩⟩
  · have hInit : initList binaryIndexTM input = biAt .length none input [] [] [] := by
      have hs : (initList binaryIndexTM input).stk = biStacks input [] [] [] := by funext k; cases k <;> rfl
      exact congrArg (fun S => (⟨some .length, none, S⟩ : BinaryIndexCfg)) hs
    have hIn : input = frameWord digits w := by
      simp only [input, natWord, frameWord, List.append_assoc, List.cons_append, List.nil_append, digits]
    have h₁ := bi_length_runs digits.length (digits ++ w) [] none
    have h₂ := bi_take_digits_runs digits w [] (some false)
    have h₃ := bi_print_runs i (false :: w) none
    simp only [List.append_nil, List.replicate_zero] at h₁ h₂ hRun
    have hOut : List.replicate i true ++ false :: w = out := by
      simp only [out, unaryIndexWord, List.append_assoc, List.cons_append, List.nil_append]
    change biRun^[steps] (some (initList binaryIndexTM (input.map (Equiv.refl Bool).symm))) =
      some (haltList binaryIndexTM (out.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, hInit, steps]
    rw [hIn]
    change biRun^[_] (some (biAt .length none (List.replicate digits.length true ++ false :: (digits ++ w)) [] [] [])) = _
    rw [Function.iterate_add_apply, h₁, Function.iterate_add_apply, h₂, Function.iterate_add_apply, hRun]
    exact h₃.trans (by rw [hOut])
  · have hIn : input.length = 2 * digits.length + 1 + w.length := by
      simp only [input, natWord, List.length_append, List.length_replicate, List.length_cons, List.length_nil, digits]
      omega
    have hBound : digits.length * (3 * i + 4) ≤ 3 * input.length ^ 2 + 4 * input.length := by
      calc
        _ ≤ input.length * (3 * input.length + 4) := Nat.mul_le_mul (by omega) (by omega)
        _ = _ := by ring
    simp only [boundedBinaryIndexMachine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]
    change steps ≤ 3 * input.length ^ 2 + 7 * input.length + 5
    dsimp only [steps]
    omega

end BoundedWeights
