module

public import Solution.Optimization.ExactLP.Machines.Batch
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Machines.Batch

/-! # Counting flags and decoding bounded binary indices -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset
open Function Turing

private def incrementLittleEndian : Word → Word
  | [] => [true]
  | false :: w => true :: w
  | true :: w => false :: incrementLittleEndian w

private theorem increment_encode_positive (p : PosNum) :
    incrementLittleEndian (Computability.encodePosNum p) = Computability.encodePosNum p.succ := by
  induction p <;> simp only [Computability.encodePosNum, incrementLittleEndian, PosNum.succ, *]

private theorem increment_encode_nat (n : ℕ) :
    incrementLittleEndian (Computability.encodeNat n) = Computability.encodeNat (n + 1) := by
  have hc : ((n + 1 : ℕ) : Num) = (n : Num).succ :=
    Num.to_nat_inj.mp (by rw [Num.to_of_nat, Num.succ_to_nat, Num.to_of_nat])
  unfold Computability.encodeNat
  rw [hc]
  cases hn : (n : Num) with
  | zero => rfl
  | pos p => exact increment_encode_positive p

private inductive CountRegister
  | wire | bits | scratch | length
  deriving DecidableEq

private instance : Fintype CountRegister where
  elems := {.wire, .bits, .scratch, .length}
  complete k := by cases k <;> simp

private inductive CountPhase
  | scan | increment | restore | reverseBits | writeBits | writeLength
  deriving DecidableEq

private instance : Fintype CountPhase where
  elems := {.scan, .increment, .restore, .reverseBits, .writeBits, .writeLength}
  complete p := by cases p <;> simp

private abbrev CountStmt := TM2.Stmt (fun _ : CountRegister => Bool) CountPhase (Option Bool)
private abbrev CountCfg := TM2.Cfg (fun _ : CountRegister => Bool) CountPhase (Option Bool)

private def countJump (p : CountPhase) : CountStmt := .goto fun _ => p
private def countPop (k : CountRegister) (q : CountStmt) : CountStmt := .pop k (fun _ b => b) q
private def countPush (k : CountRegister) (q : CountStmt) : CountStmt := .push k (fun b => b.getD false) q

private def countFlagsProgram : CountPhase → CountStmt
  | .scan => countPop .wire (.branch Option.isSome
      (.branch (fun b => b.getD false) (countJump .increment) (countJump .scan)) (countJump .reverseBits))
  | .increment => countPop .bits (.branch (fun b => b.getD false)
      (.push .scratch (fun _ => false) (countJump .increment))
      (.push .bits (fun _ => true) (countJump .restore)))
  | .restore => countPop .scratch (.branch Option.isSome
      (countPush .bits (countJump .restore)) (countJump .scan))
  | .reverseBits => countPop .bits (.branch Option.isSome
      (countPush .scratch (.push .length (fun _ => true) (countJump .reverseBits))) (countJump .writeBits))
  | .writeBits => countPop .scratch (.branch Option.isSome
      (countPush .wire (countJump .writeBits)) (.push .wire (fun _ => false) (countJump .writeLength)))
  | .writeLength => countPop .length (.branch Option.isSome (countPush .wire (countJump .writeLength)) .halt)

private abbrev countFlagsTM : FinTM2 where
  K := CountRegister
  k₀ := .wire
  k₁ := .wire
  Γ := fun _ => Bool
  Λ := CountPhase
  main := .scan
  σ := Option Bool
  initialState := none
  m := countFlagsProgram

private def countRegisters (wire bits scratch length : Word) : CountRegister → Word
  | .wire => wire
  | .bits => bits
  | .scratch => scratch
  | .length => length

private theorem count_set_wire (w b s n v : Word) :
    update (countRegisters w b s n) .wire v = countRegisters v b s n := by
  funext k
  cases k <;> rfl

private theorem count_set_bits (w b s n v : Word) :
    update (countRegisters w b s n) .bits v = countRegisters w v s n := by
  funext k
  cases k <;> rfl

private theorem count_set_scratch (w b s n v : Word) :
    update (countRegisters w b s n) .scratch v = countRegisters w b v n := by
  funext k
  cases k <;> rfl

private theorem count_set_length (w b s n v : Word) :
    update (countRegisters w b s n) .length v = countRegisters w b s v := by
  funext k
  cases k <;> rfl

private abbrev countAt (p : CountPhase) (cache : Option Bool) (w b s n : Word) : CountCfg :=
  ⟨some p, cache, countRegisters w b s n⟩

private abbrev countRun : Option CountCfg → Option CountCfg := fun c => c.bind countFlagsTM.step

private theorem count_run_after {a b c : CountCfg} {n : ℕ}
    (hab : countFlagsTM.step a = some b) (hbc : countRun^[n] (some b) = some c) :
    countRun^[n + 1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change countRun^[n] (countFlagsTM.step a) = some c
  rwa [hab]

private theorem count_scan_bit (b : Bool) (w bits : Word) (cache : Option Bool) :
    countFlagsTM.step (countAt .scan cache (b :: w) bits [] []) =
      some (countAt (if b then .increment else .scan) (some b) w bits [] []) := by
  cases b <;>
    change some (TM2.stepAux (countFlagsProgram .scan) _ _) = _
  all_goals
    simp only [countFlagsProgram, countPop, TM2.stepAux, countRegisters, List.head?_cons, List.tail_cons,
      Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false, countJump, count_set_wire, ite_true,
      Bool.false_eq_true, ite_false]

private theorem count_scan_end (bits : Word) (cache : Option Bool) :
    countFlagsTM.step (countAt .scan cache [] bits [] []) =
      some (countAt .reverseBits none [] bits [] []) := by
  change some (TM2.stepAux (countFlagsProgram .scan) _ _) = _
  simp only [countFlagsProgram, countPop, TM2.stepAux, countRegisters, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false, countJump, count_set_wire]

private theorem count_restore_bit (b : Bool) (w bits scratch : Word) (cache : Option Bool) :
    countFlagsTM.step (countAt .restore cache w bits (b :: scratch) []) =
      some (countAt .restore (some b) w (b :: bits) scratch []) := by
  change some (TM2.stepAux (countFlagsProgram .restore) _ _) = _
  simp only [countFlagsProgram, countPop, countPush, TM2.stepAux, countRegisters, List.head?_cons, List.tail_cons,
    Option.isSome_some, Option.getD_some, Bool.cond_true, countJump, count_set_bits, count_set_scratch]

private theorem count_restore_end (w bits : Word) (cache : Option Bool) :
    countFlagsTM.step (countAt .restore cache w bits [] []) = some (countAt .scan none w bits [] []) := by
  change some (TM2.stepAux (countFlagsProgram .restore) _ _) = _
  simp only [countFlagsProgram, countPop, TM2.stepAux, countRegisters, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false, countJump, count_set_scratch]

private theorem count_restore_runs (w bits scratch : Word) (cache : Option Bool) :
    countRun^[scratch.length + 1] (some (countAt .restore cache w bits scratch [])) =
      some (countAt .scan none w (scratch.reverse ++ bits) [] []) := by
  induction scratch generalizing bits cache with
  | nil => exact count_restore_end w bits cache
  | cons b scratch ih =>
    apply count_run_after (count_restore_bit b w bits scratch cache)
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append] using
      ih (b :: bits) (some b)

private theorem count_inc_carry (w bits scratch : Word) (cache : Option Bool) :
    countFlagsTM.step (countAt .increment cache w (true :: bits) scratch []) =
      some (countAt .increment (some true) w bits (false :: scratch) []) := by
  change some (TM2.stepAux (countFlagsProgram .increment) _ _) = _
  simp only [countFlagsProgram, countPop, TM2.stepAux, countRegisters, List.head?_cons, List.tail_cons,
    Option.getD_some, Bool.cond_true, countJump, count_set_bits, count_set_scratch]

private theorem count_inc_false (w bits scratch : Word) (cache : Option Bool) :
    countFlagsTM.step (countAt .increment cache w (false :: bits) scratch []) =
      some (countAt .restore (some false) w (true :: bits) scratch []) := by
  change some (TM2.stepAux (countFlagsProgram .increment) _ _) = _
  simp only [countFlagsProgram, countPop, TM2.stepAux, countRegisters, List.head?_cons, List.tail_cons,
    Option.getD_some, Bool.cond_false, countJump, count_set_bits]

private theorem count_inc_empty (w scratch : Word) (cache : Option Bool) :
    countFlagsTM.step (countAt .increment cache w [] scratch []) =
      some (countAt .restore none w [true] scratch []) := by
  change some (TM2.stepAux (countFlagsProgram .increment) _ _) = _
  simp only [countFlagsProgram, countPop, TM2.stepAux, countRegisters, List.head?_nil, List.tail_nil,
    Option.getD_none, Bool.cond_false, countJump, count_set_bits]

private theorem count_increment_runs (w bits scratch : Word) (cache : Option Bool) :
    ∃ n, n ≤ 2 * bits.length + scratch.length + 2 ∧
      countRun^[n] (some (countAt .increment cache w bits scratch [])) =
        some (countAt .scan none w (scratch.reverse ++ incrementLittleEndian bits) [] []) := by
  induction bits generalizing cache scratch with
  | nil =>
    refine ⟨scratch.length + 1 + 1, by simp, ?_⟩
    exact count_run_after (count_inc_empty w scratch cache) (count_restore_runs w [true] scratch none)
  | cons b bits ih =>
    cases b
    · refine ⟨scratch.length + 1 + 1, by simp only [List.length_cons]; omega, ?_⟩
      exact count_run_after (count_inc_false w bits scratch cache) (count_restore_runs w (true :: bits) scratch (some false))
    · obtain ⟨n, h, hn⟩ := ih (false :: scratch) (some true)
      refine ⟨n + 1, by simp only [List.length_cons] at h ⊢; omega, ?_⟩
      apply count_run_after (count_inc_carry w bits scratch cache)
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, incrementLittleEndian] using hn

private theorem count_input_runs (L a : ℕ) (w : Word) (cache : Option Bool)
    (hSize : a + w.length ≤ L) :
    ∃ n, n ≤ w.length * (2 * L + 3) + 1 ∧
      countRun^[n] (some (countAt .scan cache w (Computability.encodeNat a) [] [])) =
        some (countAt .reverseBits none [] (Computability.encodeNat (a + w.countP id)) [] []) := by
  induction w generalizing a cache with
  | nil =>
    refine ⟨1, by simp, ?_⟩
    exact count_scan_end _ _
  | cons b w ih =>
    have h : a + w.length + 1 ≤ L := by simpa only [List.length_cons, Nat.add_assoc] using hSize
    cases b
    · obtain ⟨n, hn, he⟩ := ih a (some false) (by omega)
      refine ⟨n + 1, ?_, ?_⟩
      · rw [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      · exact count_run_after (count_scan_bit false w _ cache) he
    · obtain ⟨n, hn, hInc⟩ := count_increment_runs w (Computability.encodeNat a) [] (some true)
      rw [List.reverse_nil, List.nil_append, increment_encode_nat] at hInc
      have hSizeBits : (Computability.encodeNat a).length ≤ L := by
        rw [encode_nat_length]
        exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
      obtain ⟨m, hm, hTail⟩ := ih (a + 1) none (by omega)
      refine ⟨m + n + 1, ?_, ?_⟩
      · rw [List.length_cons, Nat.add_mul, Nat.one_mul]
        simp only [List.length_nil] at hn
        omega
      · apply count_run_after (count_scan_bit true w _ cache)
        simp only [ite_true]
        rw [Function.iterate_add_apply, hInc, hTail]
        have hc : (true :: w).countP id = w.countP id + 1 := by simp only [List.countP_cons, id_eq, ite_true]
        rw [hc, Nat.add_right_comm a, Nat.add_assoc]

private theorem count_reverse_bit (b : Bool) (bits scratch len : Word) (cache : Option Bool) :
    countFlagsTM.step (countAt .reverseBits cache [] (b :: bits) scratch len) =
      some (countAt .reverseBits (some b) [] bits (b :: scratch) (true :: len)) := by
  change some (TM2.stepAux (countFlagsProgram .reverseBits) _ _) = _
  simp only [countFlagsProgram, countPop, countPush, TM2.stepAux, countRegisters, List.head?_cons, List.tail_cons,
    Option.isSome_some, Option.getD_some, Bool.cond_true, countJump, count_set_bits, count_set_scratch, count_set_length]

private theorem count_reverse_end (scratch len : Word) (cache : Option Bool) :
    countFlagsTM.step (countAt .reverseBits cache [] [] scratch len) =
      some (countAt .writeBits none [] [] scratch len) := by
  change some (TM2.stepAux (countFlagsProgram .reverseBits) _ _) = _
  simp only [countFlagsProgram, countPop, TM2.stepAux, countRegisters, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false, countJump, count_set_bits]

private theorem count_reverse_runs (bits scratch len : Word) (cache : Option Bool) :
    countRun^[bits.length + 1] (some (countAt .reverseBits cache [] bits scratch len)) =
      some (countAt .writeBits none [] [] (bits.reverse ++ scratch) (List.replicate bits.length true ++ len)) := by
  induction bits generalizing scratch len cache with
  | nil => exact count_reverse_end scratch len cache
  | cons b bits ih =>
    apply count_run_after (count_reverse_bit b bits scratch len cache)
    simpa only [List.reverse_cons, List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append] using
      ih (b :: scratch) (true :: len) (some b)

private theorem count_write_bit (b : Bool) (w scratch len : Word) (cache : Option Bool) :
    countFlagsTM.step (countAt .writeBits cache w [] (b :: scratch) len) =
      some (countAt .writeBits (some b) (b :: w) [] scratch len) := by
  change some (TM2.stepAux (countFlagsProgram .writeBits) _ _) = _
  simp only [countFlagsProgram, countPop, countPush, TM2.stepAux, countRegisters, List.head?_cons, List.tail_cons,
    Option.isSome_some, Option.getD_some, Bool.cond_true, countJump, count_set_scratch, count_set_wire]

private theorem count_write_bit_end (w len : Word) (cache : Option Bool) :
    countFlagsTM.step (countAt .writeBits cache w [] [] len) =
      some (countAt .writeLength none (false :: w) [] [] len) := by
  change some (TM2.stepAux (countFlagsProgram .writeBits) _ _) = _
  simp only [countFlagsProgram, countPop, TM2.stepAux, countRegisters, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false, countJump, count_set_scratch, count_set_wire]

private theorem count_write_bits_runs (w scratch len : Word) (cache : Option Bool) :
    countRun^[scratch.length + 1] (some (countAt .writeBits cache w [] scratch len)) =
      some (countAt .writeLength none (false :: (scratch.reverse ++ w)) [] [] len) := by
  induction scratch generalizing w cache with
  | nil => exact count_write_bit_end w len cache
  | cons b scratch ih =>
    apply count_run_after (count_write_bit b w scratch len cache)
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append] using
      ih (b :: w) (some b)

private theorem count_write_length_bit (b : Bool) (w len : Word) (cache : Option Bool) :
    countFlagsTM.step (countAt .writeLength cache w [] [] (b :: len)) =
      some (countAt .writeLength (some b) (b :: w) [] [] len) := by
  change some (TM2.stepAux (countFlagsProgram .writeLength) _ _) = _
  simp only [countFlagsProgram, countPop, countPush, TM2.stepAux, countRegisters, List.head?_cons, List.tail_cons,
    Option.isSome_some, Option.getD_some, Bool.cond_true, countJump, count_set_length, count_set_wire]

private theorem count_write_length_end (w : Word) (cache : Option Bool) :
    countFlagsTM.step (countAt .writeLength cache w [] [] []) = some (haltList countFlagsTM w) := by
  change some (TM2.stepAux (countFlagsProgram .writeLength) _ _) = _
  simp only [countFlagsProgram, countPop, TM2.stepAux, countRegisters, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false, count_set_length]
  have hs : (haltList countFlagsTM w).stk = countRegisters w [] [] [] := by funext k; cases k <;> rfl
  exact congrArg (fun S => some (⟨none, none, S⟩ : CountCfg)) hs.symm

private theorem count_write_length_runs (w len : Word) (cache : Option Bool) :
    countRun^[len.length + 1] (some (countAt .writeLength cache w [] [] len)) =
      some (haltList countFlagsTM (len.reverse ++ w)) := by
  induction len generalizing w cache with
  | nil => exact count_write_length_end w cache
  | cons b len ih =>
    apply count_run_after (count_write_length_bit b w len cache)
    exact (ih (b :: w) (some b)).trans (by
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      rfl)

private theorem count_output_runs (n : ℕ) :
    let bits := Computability.encodeNat n
    countRun^[bits.length + 1 + (bits.length + 1) + (bits.length + 1)]
      (some (countAt .reverseBits none [] bits [] [])) = some (haltList countFlagsTM (natWord n)) := by
  intro bits
  have h₁ := count_reverse_runs bits [] [] none
  rw [List.append_nil, List.append_nil] at h₁
  have h₂ := count_write_bits_runs [] bits.reverse (List.replicate bits.length true) none
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at h₂
  have h₃ := count_write_length_runs (false :: bits) (List.replicate bits.length true) none
  rw [List.length_replicate, List.reverse_replicate] at h₃
  rw [Function.iterate_add_apply, h₁, Function.iterate_add_apply, h₂]
  exact h₃.trans (by
    change some (haltList countFlagsTM (List.replicate bits.length true ++ false :: bits)) =
      some (haltList countFlagsTM (List.replicate bits.length true ++ [false] ++ bits))
    rw [List.append_assoc, List.singleton_append])

private noncomputable def countFlagsMachine : PolyMachine where
  tm := countFlagsTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  timeBound := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 6 * Polynomial.X + Polynomial.C 4

/-- Count selected rows using a little-endian binary counter, then write
the length-prefixed natural number expected by the certificate reader. -/
private theorem count_flags_machine_computes (w : Word) :
    countFlagsMachine.computes w (natWord (w.countP id)) := by
  let n := w.countP id
  let bits := Computability.encodeNat n
  obtain ⟨k, hk, hEval⟩ := count_input_runs w.length 0 w none (by omega)
  have hOut := count_output_runs n
  simp only [Nat.zero_add] at hEval
  change countRun^[k] (some (countAt .scan none w [] [] [])) =
    some (countAt .reverseBits none [] bits [] []) at hEval
  let steps := bits.length + 1 + (bits.length + 1) + (bits.length + 1) + k
  refine ⟨⟨⟨steps, ?_⟩, ?_⟩⟩
  · have hi : initList countFlagsTM w = countAt .scan none w [] [] [] := by
      have hs : (initList countFlagsTM w).stk = countRegisters w [] [] [] := by funext k; cases k <;> rfl
      exact congrArg (fun S => (⟨some .scan, none, S⟩ : CountCfg)) hs
    change countRun^[steps] (some (initList countFlagsTM (w.map (Equiv.refl Bool).symm))) =
      some (haltList countFlagsTM ((natWord n).map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, steps, hi]
    rw [Function.iterate_add_apply, hEval]
    exact hOut
  · have hb : bits.length ≤ w.length := by
      change (Computability.encodeNat n).length ≤ _
      rw [encode_nat_length]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (List.countP_le_length (p := id))
    have hPoly : w.length * (2 * w.length + 3) + 1 = 2 * w.length ^ 2 + 3 * w.length + 1 := by ring
    rw [hPoly] at hk
    simp only [countFlagsMachine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    change steps ≤ 2 * w.length ^ 2 + 6 * w.length + 4
    dsimp only [steps]
    omega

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

private noncomputable def boundedBinaryIndexMachine : PolyMachine where
  tm := binaryIndexTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  timeBound := Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 7 * Polynomial.X + Polynomial.C 5

/-- Convert a binary index to unary when its value is bounded by the
length of the accompanying word. The accompanying bits are preserved. -/
private theorem bounded_binary_index_machine_computes (i : ℕ) (w : Word) (hi : i ≤ w.length) :
    boundedBinaryIndexMachine.computes (natWord i ++ w) (shoreSelectorIndex i ++ w) := by
  let digits := Computability.encodeNat i
  let input := natWord i ++ w
  let out := shoreSelectorIndex i ++ w
  obtain ⟨scan, hScan, hRun⟩ := bi_scan_runs digits.reverse w 0 none
  rw [binary_index_fold_nat i] at hRun hScan
  rw [List.length_reverse] at hScan
  let steps := i + 1 + scan + (digits.length + 1) + (digits.length + 1)
  refine ⟨⟨⟨steps, ?_⟩, ?_⟩⟩
  · have hInit : initList binaryIndexTM input = biAt .length none input [] [] [] := by
      have hs : (initList binaryIndexTM input).stk = biStacks input [] [] [] := by funext k; cases k <;> rfl
      exact congrArg (fun S => (⟨some .length, none, S⟩ : BinaryIndexCfg)) hs
    have hIn : input = slackContextWord digits w := by
      simp only [input, natWord, slackContextWord, List.append_assoc, List.cons_append, List.nil_append, digits]
    have h₁ := bi_length_runs digits.length (digits ++ w) [] none
    have h₂ := bi_take_digits_runs digits w [] (some false)
    have h₃ := bi_print_runs i (false :: w) none
    simp only [List.append_nil, List.replicate_zero] at h₁ h₂ hRun
    have hOut : List.replicate i true ++ false :: w = out := by
      simp only [out, shoreSelectorIndex, List.append_assoc, List.cons_append, List.nil_append]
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

private noncomputable def encodeBinaryRanksMachine : PolyMachine :=
  batchMachine (composePolyMachines countFlagsMachine batchEntryMachine)

private theorem encode_binary_ranks_machine_computes (ranks : List ℕ) :
    encodeBinaryRanksMachine.computes (wordBatch (ranks.map shoreSelectorIndex)) (wordBatch (ranks.map natWord)) := by
  have h := batch_machine_on_entries (composePolyMachines countFlagsMachine batchEntryMachine)
    ranks shoreSelectorIndex (fun i => batchEntryWord (natWord i)) (fun i _ => by
      have hCount := count_flags_machine_computes (shoreSelectorIndex i)
      have hNum : (shoreSelectorIndex i).countP id = i := by
        simp [shoreSelectorIndex, List.countP_replicate]
      rw [hNum] at hCount
      exact compose_poly_machines_computes _ _ _ _ _ hCount (batch_entry_machine_computes (natWord i)))
  simpa only [encodeBinaryRanksMachine, wordBatch, List.flatMap_map, Function.comp_def] using h

end BoundedWeights.ExactLP
