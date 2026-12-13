module

public import Solution.Optimization.RationalArithmetic
import Solution.Machines.BinaryCanonical
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.WordFolds
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Compute powers of a fixed rational from a unary exponent. Each
multiplication increases the bit length by at most a fixed amount. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

private theorem size_mul_le (n m : ℕ) : (n*m).size ≤ n.size + m.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  have hn : n < 2^n.size := Nat.size_le.mp le_rfl
  have hm : m < 2^m.size := Nat.size_le.mp le_rfl
  calc
    n*m ≤ (2^n.size)*m := Nat.mul_le_mul_right m hn.le
    _ < (2^n.size)*(2^m.size) := Nat.mul_lt_mul_of_pos_left hm (by positivity)

private theorem ratWord_bit_length (q : ℚ) : (ratWord q).length = 2*q.num.natAbs.size + 2*q.den.size + 3 := by
  simp only [ratWord,natWord,List.length_append,List.length_cons,List.length_nil,List.length_replicate,
    binary_digits_length]
  omega

private def exponentPad (q : ℚ) : Word := List.replicate (2*q.num.natAbs.size + 2*q.den.size) true

private theorem flatMap_empty (w : Word) : w.flatMap (fun _ => ([] : Word)) = [] := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [List.flatMap_cons,List.nil_append,ih]

private theorem powerRat_length_step (q : ℚ) (k : ℕ) :
    (ratWord (q^(k+1))).length ≤ (ratWord (q^k)).length + (exponentPad q).length := by
  rw [ratWord_bit_length,ratWord_bit_length]
  simp only [Rat.num_pow,Rat.den_pow,Int.natAbs_pow,exponentPad,List.length_replicate]
  have hn := size_mul_le (q.num.natAbs^k) q.num.natAbs
  have hd := size_mul_le (q.den^k) q.den
  rw [pow_succ,pow_succ]
  omega

private noncomputable def powerRatStep (q : ℚ) : Machine :=
  (Machine.keepFrameContext.pairOutput (Machine.mapWord (fun _ => []) (ratWord q))).compose Machine.multiplyRat

private theorem runs_powerRatStep (q z : ℚ) (pad : Word) :
    (powerRatStep q).runs (frameWord (ratWord z) pad) (ratWord (z*q)) := by
  let w := frameWord (ratWord z) pad
  have hq := Machine.runs_mapWord (fun _ => []) (ratWord q) w
  simp only [flatMap_empty,List.nil_append] at hq
  exact Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_keepFrameContext (ratWord z) pad) hq)
    (Machine.runs_multiplyRat z q)

private theorem powerRat_fold (q : ℚ) (k n : ℕ) :
    InputBoundedWordFold (powerRatStep q) (ratWord (q^k)) (List.replicate n (exponentPad q))
      (ratWord (q^(k+n))) := by
  induction n generalizing k with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.replicate_succ,show k+(n+1) = (k+1)+n by omega]
    exact .cons (by simpa only [pow_succ] using runs_powerRatStep q (q^k) (exponentPad q))
      (powerRat_length_step q k) (ih (k+1))

noncomputable def Machine.unaryPowerRat (q : ℚ) : Machine :=
  let init := Machine.mapWord (fun _ => []) (ratWord 1)
  let entries := Machine.mapWord (fun _ => batchEntryWord (exponentPad q)) []
  (init.pairOutput entries).compose (Machine.foldWords (powerRatStep q))

theorem Machine.runs_unaryPowerRat (q : ℚ) (w : Word) :
    (Machine.unaryPowerRat q).runs w (ratWord (q^w.length)) := by
  let init := ratWord (1 : ℚ)
  let entries := List.replicate w.length (exponentPad q)
  have hinit := Machine.runs_mapWord (fun _ => []) init w
  simp only [flatMap_empty,List.nil_append] at hinit
  have hbatch := Machine.runs_mapWord (fun _ => batchEntryWord (exponentPad q)) [] w
  have he : w.flatMap (fun _ => batchEntryWord (exponentPad q)) ++ [] = wordBatch entries := by
    simp only [List.append_nil,entries,wordBatch]
    clear hinit hbatch entries
    induction w with
    | nil => rfl
    | cons b w ih => simp only [List.flatMap_cons,List.length_cons,List.replicate_succ,ih]
  rw [he] at hbatch
  have hfold : InputBoundedWordFold (powerRatStep q) init entries (ratWord (q^w.length)) := by
    simpa only [init,pow_zero,zero_add] using powerRat_fold q 0 w.length
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hinit hbatch)
    (Machine.runs_foldWords_inputBounded _ init entries _ hfold)

end WeightedECSS
