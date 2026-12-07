module

public import Model
import Mathlib.Tactic.Ring

/-! Count true bits using a binary counter.

Adapted from `forest-augmentation/Solution/Machines/BinaryIndices.lean` at revision `ff10561`.
-/

public section
set_option autoImplicit false

namespace BoundedWeights

open Finset Function Turing

private theorem encode_nat_length (n : ℕ) : (Computability.encodeNat n).length = n.size := by
  have enc (p : PosNum) : (Computability.encodePosNum p).length = Nat.size (p : ℕ) := by
    induction p with
    | one => rfl
    | bit0 p ih =>
      rw [Computability.encodePosNum, List.length_cons, ih, PosNum.cast_bit0, ← two_mul,
        ← Nat.bit_false_apply, Nat.size_bit]
      exact Nat.ne_of_gt (by rw [Nat.bit_false_apply]; exact Nat.mul_pos (by decide) (PosNum.to_nat_pos _))
    | bit1 p ih =>
      rw [Computability.encodePosNum, List.length_cons, ih, PosNum.cast_bit1, ← two_mul,
        ← Nat.bit_true_apply, Nat.size_bit]
      exact Nat.ne_of_gt (by rw [Nat.bit_true_apply]; omega)
  rw [← Num.to_of_nat n]
  cases h : (n : Num) with
  | zero => rfl
  | pos p =>
    unfold Computability.encodeNat
    rw [Num.of_to_nat]
    exact enc p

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

noncomputable def Machine.countFlags : Machine where
  tm := countFlagsTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  bound := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 6 * Polynomial.X + Polynomial.C 4

/-- Count selected rows using a little-endian binary counter, then write
the length-prefixed natural number expected by the certificate reader. -/
theorem Machine.runs_countFlags (w : Word) :
    Machine.countFlags.runs w (natWord (w.countP id)) := by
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
    simp only [Machine.countFlags, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    change steps ≤ 2 * w.length ^ 2 + 6 * w.length + 4
    dsimp only [steps]
    omega

end BoundedWeights
