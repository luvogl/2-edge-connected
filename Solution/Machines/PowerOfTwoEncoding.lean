module

public import Solution.Machines.UnaryBounds
import Solution.Machines.BinaryCanonical
import Solution.Machines.BinaryFields
import Solution.Machines.BinaryValues
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameOperations
import Solution.Machines.NaturalComparison
import Solution.Machines.UnaryArithmetic
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Obtain the exponent and bounded unary size of a power-of-two ceiling. -/

public section
set_option autoImplicit false

namespace BoundedWeights

lemma clog_two_eq_size_pred {k : ℕ} (hk : 0 < k) : Nat.clog 2 k = (k-1).size := by
  apply le_antisymm
  · apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    have h := Nat.lt_size_self (k-1)
    omega
  · apply Nat.size_le.mpr
    have h := Nat.le_pow_clog (by decide : 1 < 2) k
    omega

lemma nextPower_le_twice {k : ℕ} (hk : 0 < k) : nextPower k ≤ 2*k := by
  by_cases h : k ≤ 1
  · have : k = 1 := by omega
    subst k
    decide
  unfold nextPower
  have hp := Nat.pow_pred_clog_lt_self 2 (show 1 < k by omega)
  change 2 ^ (Nat.clog 2 k - 1) < k at hp
  have hn := Nat.clog_pos (by decide : 1 < 2) (show 1 < k by omega)
  have he : Nat.clog 2 k = (Nat.clog 2 k - 1) + 1 := by omega
  conv_lhs => rw [he,pow_succ]
  omega

/-- Increase a unary counter to a fixed lower bound. -/
noncomputable def Machine.maxUnary (floor : ℕ) : Machine :=
  let q := (Machine.unaryToNat.pairOutput (Machine.constantWord (natWord floor))).compose Machine.lessNat
  q.chooseQuery (Machine.constantWord (List.replicate floor true)) Machine.identityWord

theorem Machine.runs_maxUnary (floor k : ℕ) :
    (Machine.maxUnary floor).runs (List.replicate k true) (List.replicate (max k floor) true) := by
  let w := List.replicate k true
  have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _
    (Machine.runs_unaryToNat k) (Machine.runs_constantWord w (natWord floor))) (Machine.runs_lessNat k floor)
  exact Machine.runs_chooseQuery _ _ _ h
    (fun hb => by simpa only [max_eq_right (of_decide_eq_true hb).le] using
      Machine.runs_constantWord w (List.replicate floor true))
    (fun hb => by simpa only [max_eq_left (Nat.le_of_not_gt (of_decide_eq_false hb))] using Machine.runs_identityWord w)

noncomputable def Machine.ceilingExponent : Machine :=
  (Machine.dropBit.compose Machine.unaryToNat).compose (Machine.keepFrameContext.compose Machine.wordLength)

theorem Machine.runs_ceilingExponent (k : ℕ) (hk : 0 < k) :
    Machine.ceilingExponent.runs (List.replicate k true) (List.replicate (Nat.clog 2 k) true) := by
  let digits := Computability.encodeNat (k-1)
  have hDrop := Machine.runs_dropBit true (List.replicate (k-1) true)
  have he : true :: List.replicate (k-1) true = List.replicate k true := by
    rw [← List.replicate_succ, Nat.sub_add_cancel hk]
  rw [he] at hDrop
  have hNat := Machine.runs_compose _ _ _ _ _ hDrop (Machine.runs_unaryToNat (k-1))
  have hn : natWord (k-1) = frameWord digits [] := by simp [natWord,frameWord,digits]
  rw [hn] at hNat
  have h := Machine.runs_wordLength digits
  rw [show digits.length = Nat.clog 2 k by rw [clog_two_eq_size_pred hk]; exact binary_digits_length _] at h
  exact Machine.runs_compose _ _ _ _ _ hNat
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext digits []) h)

noncomputable def Machine.encodePowerOfTwo : Machine :=
  (Machine.mapWord (fun _ => [false]) [true]).compose (Machine.canonicalBinary.compose Machine.frameEntry)

theorem Machine.runs_encodePowerOfTwo (s : ℕ) :
    Machine.encodePowerOfTwo.runs (List.replicate s true) (natWord (2^s)) := by
  have hBin : binaryValue (List.replicate s false ++ [true]) = 2^s := by
    induction s with
    | zero => decide
    | succ s ih => simp only [List.replicate_succ,List.cons_append,binaryValue_cons,Bool.toNat_false,add_zero,ih,pow_succ']
  have h := Machine.runs_mapWord (fun _ => [false]) [true] (List.replicate s true)
  simp only [← List.map_eq_flatMap,List.map_replicate] at h
  exact Machine.runs_compose _ _ _ _ _ h (hBin ▸ Machine.runs_frameBinaryNat (List.replicate s false ++ [true]))

/-- Return the least power of two at least the positive input, and its exponent, both in unary. -/
noncomputable def Machine.unaryCeilingPower : Machine :=
  let exp := Machine.ceilingExponent
  let width := Machine.unaryLengthAffine 2 0
  let q := (width.pairOutput (exp.compose Machine.encodePowerOfTwo)).compose (Machine.unaryBelow 1)
  q.pairOutput exp

theorem Machine.runs_unaryCeilingPower (k : ℕ) (hk : 0 < k) :
    Machine.unaryCeilingPower.runs (List.replicate k true)
      (frameWord (List.replicate (nextPower k) true) (List.replicate (Nat.clog 2 k) true)) := by
  let w := List.replicate k true
  have hExp := Machine.runs_ceilingExponent k hk
  have hPow := Machine.runs_compose _ _ _ _ _ hExp (Machine.runs_encodePowerOfTwo (Nat.clog 2 k))
  have hSize := Machine.runs_unaryLengthAffine 2 0 w
  simp only [w,List.length_replicate,Nat.add_zero,mul_comm k] at hSize
  have hArgs := Machine.runs_pairOutput _ _ w _ _ hSize hPow
  have hq := Machine.runs_unaryBelow 1 (nextPower k) (2*k) (nextPower k) (nextPower_le_twice hk)
    (fun _ => by simp)
  exact Machine.runs_pairOutput _ _ w _ _ (Machine.runs_compose _ _ _ _ _ hArgs hq) hExp

/-- Divide a unary counter by the fixed positive stride, rounding upward. -/
noncomputable def Machine.ceilDivideUnary (stride : ℕ) : Machine :=
  (Machine.identityWord.pairOutput Machine.unaryToNat).compose (Machine.unaryBelow stride)

lemma ceilStride_spec (n stride : ℕ) (hstride : 0 < stride) :
    let d := (n+stride-1)/stride
    d ≤ n ∧ n ≤ stride*d ∧ ∀ i : ℕ, i*stride < n ↔ i < d := by
  dsimp
  have h (i : ℕ) : i * stride < n ↔ i < (n+stride-1)/stride := by
    rw [Nat.lt_div_iff_mul_lt hstride]
    omega
  refine ⟨?_,?_,h⟩
  · have hn := (Nat.le_mul_of_pos_right n hstride)
    apply le_of_not_gt
    intro hh
    exact (not_lt_of_ge hn) ((h n).mpr hh)
  · apply le_of_not_gt
    intro hh
    exact (lt_irrefl ((n+stride-1)/stride)) ((h _).mp (by simpa only [mul_comm] using hh))

theorem Machine.runs_ceilDivideUnary (n stride : ℕ) (hstride : 0 < stride) :
    (Machine.ceilDivideUnary stride).runs (List.replicate n true) (List.replicate ((n+stride-1)/stride) true) := by
  have h := ceilStride_spec n stride hstride
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _
    (Machine.runs_identityWord _) (Machine.runs_unaryToNat n))
    (Machine.runs_unaryBelow stride n n _ h.1 (fun i => h.2.2 i.val))

end BoundedWeights
