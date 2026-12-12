module

public import Solution.Machines.BinaryValues
public import Solution.Machines.Framing
import Solution.Machines.BinaryMultiplication
public import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.TrimSuffix
public import Solution.Machines.WordTransforms
import all Solution.Machines.FlagCounts

/-! Remove leading zero padding and frame a canonical binary natural number. -/

public section
set_option autoImplicit false

namespace BoundedWeights

lemma binaryValue_injective_at_width (a b : Word) (h : a.length = b.length) (hv : binaryValue a = binaryValue b) : a = b := by
  induction a generalizing b with
  | nil => exact (List.length_eq_zero_iff.mp h.symm).symm
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.length_cons,Nat.add_right_cancel_iff,binaryValue_cons] at h hv
      cases x <;> cases y <;> simp only [Bool.toNat_false,Bool.toNat_true] at hv
      · exact congrArg (false :: ·) (ih b h (by omega))
      · omega
      · omega
      · exact congrArg (true :: ·) (ih b h (by omega))

lemma binary_digits_length (n : ℕ) : (Computability.encodeNat n).length = n.size := encode_nat_length n

lemma binaryValue_canonical_padding (w : Word) :
    w = Computability.encodeNat (binaryValue w) ++ List.replicate (w.length - (binaryValue w).size) false := by
  let n := binaryValue w
  apply binaryValue_injective_at_width
  · simp only [List.length_append,List.length_replicate,binary_digits_length]
    exact (Nat.add_sub_of_le (Nat.size_le.mpr (binary_word_value_lt_pow w))).symm
  · simp only [binary_word_value_padding,binaryValue_encode]

lemma encodeNat_reverse_head (n : ℕ) : (Computability.encodeNat n).reverse = [] ∨
    ∃ w, (Computability.encodeNat n).reverse = true :: w := by
  cases h : (Computability.encodeNat n).reverse with
  | nil => exact Or.inl rfl
  | cons b w =>
    cases b
    · have he : Computability.encodeNat n = w.reverse ++ [false] := by
        simpa only [List.reverse_reverse,List.reverse_cons] using congrArg List.reverse h
      have hv : binaryValue w.reverse = n := by
        rw [← binaryValue_encode n,he]
        exact (binary_word_value_padding w.reverse 1).symm
      have hg := Nat.size_le.mpr (binary_word_value_lt_pow w.reverse)
      rw [hv,← binary_digits_length,he,List.length_append,List.length_singleton] at hg
      omega
    · exact Or.inr ⟨w,rfl⟩

private noncomputable def leadingPadding : Machine :=
  (Machine.reverseAppend []).compose
    ((Machine.mapWord (fun b => [!b]) [false]).compose Machine.takeUnaryPrefix)

private lemma runs_leadingPadding (w : Word) :
    leadingPadding.runs w (List.replicate (w.length - (binaryValue w).size) true) := by
  let n := binaryValue w
  let extra := w.length - n.size
  let digits := Computability.encodeNat n
  have hPad : w = digits ++ List.replicate extra false := binaryValue_canonical_padding w
  have hr := Machine.runs_reverseAppend [] w
  have hRev : w.reverse ++ [] = List.replicate extra false ++ digits.reverse := by
    rw [List.append_nil,hPad,List.reverse_append,List.reverse_replicate]
  rw [hRev] at hr
  have hm := Machine.runs_mapWord (fun b => [!b]) [false] (List.replicate extra false ++ digits.reverse)
  have hMap : (List.replicate extra false ++ digits.reverse).flatMap (fun b => [!b]) ++ [false] =
      List.replicate extra true ++ false :: ((digits.reverse.drop 1).flatMap (fun b => [!b]) ++
        (if digits.reverse.isEmpty then [] else [false])) := by
    rcases encodeNat_reverse_head n with h | ⟨d,h⟩
    · have hd : digits.reverse = [] := h
      simp [hd,List.flatMap_replicate]
    · have hd : digits.reverse = true :: d := h
      simp [hd,List.flatMap_replicate,List.append_assoc]
  rw [hMap] at hm
  exact Machine.runs_compose _ _ _ _ _ hr
    (Machine.runs_compose _ _ _ _ _ hm (Machine.runs_takeUnaryPrefix extra _))

noncomputable def Machine.canonicalBinary : Machine :=
  (leadingPadding.pairOutput Machine.identityWord).compose Machine.trimSuffix

theorem Machine.runs_canonicalBinary (w : Word) :
    Machine.canonicalBinary.runs w (Computability.encodeNat (binaryValue w)) := by
  let n := binaryValue w
  let padding := List.replicate (w.length - n.size) true
  let zeroes := List.replicate padding.length false
  have hw : w = Computability.encodeNat n ++ zeroes := by
    simpa only [zeroes,padding,List.length_replicate] using binaryValue_canonical_padding w
  have ht := Machine.runs_trimSuffix padding (Computability.encodeNat n) zeroes (by simp [zeroes])
  rw [← hw] at ht
  exact Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ w _ _ (runs_leadingPadding w) (Machine.runs_identityWord w))
    ht

theorem Machine.runs_frameBinaryNat (w : Word) :
    (Machine.canonicalBinary.compose Machine.frameEntry).runs w (natWord (binaryValue w)) := by
  have h := Machine.runs_frameEntry (Computability.encodeNat (binaryValue w))
  have hh : frameWord (Computability.encodeNat (binaryValue w)) [] = natWord (binaryValue w) := by
    simp [frameWord,natWord,List.append_assoc]
  rw [hh] at h
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_canonicalBinary w) h

end BoundedWeights
