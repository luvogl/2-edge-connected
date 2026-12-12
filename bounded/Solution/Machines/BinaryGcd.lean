module

public import Solution.Machines.BinaryDivision
import Solution.Machines.BitFolds
import Solution.Machines.BinaryMultiplication
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FrameOperations
import Solution.Machines.WordFolds

/-! Euclid's algorithm on canonical binary fields with a bit-length iteration bound. -/

public section
set_option autoImplicit false

namespace BoundedWeights

private def gcdState (a b : ℕ) : Word :=
  frameWord (Computability.encodeNat a) (frameWord (Computability.encodeNat b) [])

private noncomputable def euclidStep : Machine :=
  let b := Machine.takeFramePayload.compose Machine.keepFrameContext
  let ready := b.compose Machine.anyBit
  let args := Machine.keepFrameContext.pairOutput b
  let remainder := (Machine.divideBinary.compose Machine.takeFramePayload).compose Machine.frameEntry
  let advance := b.pairOutput (args.compose remainder)
  Machine.keepFrameContext.compose (ready.chooseQuery advance Machine.identityWord)

private lemma binary_any (w : Word) : w.any id = decide (0 < binaryValue w) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · simp only [List.any_cons, id_eq, Bool.false_or,ih,binaryValue_cons,Bool.toNat_false,Nat.add_zero]
      exact decide_eq_decide.mpr (by omega)
    · simp only [List.any_cons,id_eq,Bool.true_or,binaryValue_cons,Bool.toNat_true]
      exact (decide_eq_true (by omega)).symm

private lemma runs_euclidStep (a b : ℕ) :
    euclidStep.runs (frameWord (gcdState a b) []) (if b = 0 then gcdState a b else gcdState b (a % b)) := by
  let p := Computability.encodeNat a
  let q := Computability.encodeNat b
  let w := gcdState a b
  have hFlag := Machine.runs_anyBit q
  rw [binary_any,binaryValue_encode] at hFlag
  have hP := Machine.runs_keepFrameContext p (frameWord q [])
  have hQ := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload p (frameWord q []))
    (Machine.runs_keepFrameContext q [])
  have hCheck := Machine.runs_compose _ _ _ _ _ hQ hFlag
  have h := Machine.runs_chooseQuery _ _ Machine.identityWord (out := if b = 0 then gcdState a b else gcdState b (a%b))
    hCheck (fun hb => by
    have hpos : 0 < b := of_decide_eq_true hb
    have he : 0 < binaryValue q := by simp [q,binaryValue_encode,hpos]
    have hDiv := Machine.runs_divideBinary p q he
    rw [show binaryValue p = a from binaryValue_encode _,show binaryValue q = b from binaryValue_encode _] at hDiv
    have hRem := Machine.runs_compose _ _ _ _ _ hDiv
      (Machine.runs_takeFramePayload (Computability.encodeNat (a/b)) (Computability.encodeNat (a%b)))
    have hArg := Machine.runs_pairOutput _ _ w _ _ hP hQ
    have hEntry := Machine.runs_compose _ _ _ _ _ hRem (Machine.runs_frameEntry (Computability.encodeNat (a%b)))
    simpa only [ite_eq_right hpos.ne',w,gcdState] using
      Machine.runs_pairOutput _ _ w _ _ hQ (Machine.runs_compose _ _ _ _ _ hArg hEntry)) (fun hb => by
    have he : b = 0 := by
      have := of_decide_eq_false hb
      omega
    simpa only [ite_eq_left he,w,gcdState] using Machine.runs_identityWord w)
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext w []) h

private lemma euclidStep_width (a b : ℕ) :
    (if b = 0 then gcdState a b else gcdState b (a%b)).length ≤ (gcdState a b).length := by
  by_cases hb : b = 0
  · simp [hb]
  · simp only [ite_eq_right hb,gcdState,frameWord_length,binary_digits_length]
    have hSize := Nat.size_le_size (Nat.mod_le a b)
    omega

private lemma half_remainder (a b : ℕ) (hb : 0 < b) (hab : b < a) : 2*(a % b) < a := by
  by_cases h : 2*b ≤ a
  · have hMod := Nat.mod_lt a hb
    omega
  · rw [Nat.mod_eq_sub_mod hab.le,Nat.mod_eq_of_lt (by omega : a-b < b)]
    omega

private lemma two_step_size (a b : ℕ) (hb : b ≠ 0) (hm : a%b ≠ 0) :
    (b % (a%b)).size < b.size := by
  have hMod := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
  have hHalf := half_remainder b (a%b) (Nat.pos_of_ne_zero hm) hMod
  have hsize := Nat.lt_size_self b
  have hPos : 0 < b.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero hb)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hPos.ne'
  rw [hk,pow_succ] at hsize
  have h : b % (a%b) < 2^k := by omega
  rw [hk]
  exact Nat.lt_succ_of_le (Nat.size_le.mpr h)

private lemma euclidTrace (a b fuel : ℕ) (hfuel : 2*b.size ≤ fuel) :
    NonincreasingWordFold euclidStep (gcdState a b) (List.replicate fuel [])
      (gcdState (a.gcd b) 0) := by
  by_cases hb : b = 0
  · subst b
    rw [Nat.gcd_zero_right]
    induction fuel with
    | zero => exact .nil _
    | succ f ih =>
      exact .cons (by simpa only [ite_true] using runs_euclidStep a 0) (Nat.le_refl _) (ih (by simp))
  · have hp := Nat.size_pos.mpr (Nat.pos_of_ne_zero hb)
    have hf : 2 ≤ fuel := by omega
    obtain ⟨k,hk⟩ : ∃ k, fuel = k+1+1 := ⟨fuel-2,by omega⟩
    subst fuel
    have hGcd : a.gcd b = b.gcd (a%b) := by
      rw [Nat.gcd_comm a b,Nat.gcd_rec b a,Nat.gcd_comm (a%b) b]
    rw [List.replicate_succ,hGcd]
    refine .cons (by simpa only [ite_eq_right hb] using runs_euclidStep a b)
      (by simpa only [ite_eq_right hb] using euclidStep_width a b) ?_
    by_cases he : a%b = 0
    · exact euclidTrace b (a%b) (k+1) (by simp [he])
    · have hs := two_step_size a b hb he
      have hh : b.gcd (a%b) = (a%b).gcd (b%(a%b)) := by
        rw [Nat.gcd_comm b (a%b),Nat.gcd_rec (a%b) b,Nat.gcd_comm (b%(a%b)) (a%b)]
      rw [List.replicate_succ,hh]
      exact .cons (by simpa only [ite_eq_right he] using runs_euclidStep b (a%b))
        (by simpa only [ite_eq_right he] using euclidStep_width b (a%b))
        (euclidTrace (a%b) (b%(a%b)) k (by omega))
termination_by b.size
decreasing_by
  · simp [he]
    exact hp
  · exact hs

private noncomputable def gcdInput : Machine :=
  let a := Machine.keepFrameContext.compose Machine.canonicalBinary
  let b := Machine.takeFramePayload.compose (Machine.canonicalBinary.compose Machine.frameEntry)
  let fuel := Machine.takeFramePayload.compose (Machine.mapWord (fun _ => [false,false]) [])
  (a.pairOutput b).pairOutput fuel

private lemma runs_gcdInput (a b : Word) :
    gcdInput.runs (frameWord a b) (frameWord (gcdState (binaryValue a) (binaryValue b))
      (wordBatch (List.replicate (2*b.length) []))) := by
  have ha := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext a b) (Machine.runs_canonicalBinary a)
  have hb := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload a b)
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_canonicalBinary b) (Machine.runs_frameEntry (Computability.encodeNat (binaryValue b))))
  have hFuel (w : Word) : w.flatMap (fun _ => [false,false]) = wordBatch (List.replicate (2*w.length) []) := by
    induction w with
    | nil => rfl
    | cons d w ih =>
      have hlen : 2*(d::w).length = 2*w.length+1+1 := by simp; omega
      rw [List.flatMap_cons,ih,hlen,List.replicate_succ,List.replicate_succ]
      rfl
  have h := Machine.runs_mapWord (fun _ => [false,false]) [] b
  rw [List.append_nil,hFuel] at h
  exact Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ ha hb)
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload a b) h)

noncomputable def Machine.gcdBinary : Machine :=
  gcdInput.compose ((Machine.foldWords euclidStep).compose Machine.keepFrameContext)

theorem Machine.runs_gcdBinary (a b : Word) :
    Machine.gcdBinary.runs (frameWord a b) (Computability.encodeNat ((binaryValue a).gcd (binaryValue b))) := by
  let n := binaryValue a
  let m := binaryValue b
  have hs : m.size ≤ b.length := Nat.size_le.mpr (binary_word_value_lt_pow b)
  have ht := euclidTrace n m (2*b.length) (by omega)
  have h := Machine.runs_foldWords_nonincreasing _ _ _ _ ht
  exact Machine.runs_compose _ _ _ _ _ (runs_gcdInput a b)
    (Machine.runs_compose _ _ _ _ _ h
      (Machine.runs_keepFrameContext (Computability.encodeNat (n.gcd m)) (frameWord (Computability.encodeNat 0) [])))

end BoundedWeights
