module

public import Solution.Optimization.ExactLP.Model
import Solution.Optimization.ExactLP.Imports

/-! # Length-prefixed words, rational encodings, and parsing primitives -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset
open Function Turing

private def integralAtScale (D : ℕ) (q : ℚ) : Prop :=
  ∃ z : ℤ, (z : ℚ) = (D : ℚ) * q

private theorem integral_at_scale_of_den_dvd (D : ℕ) (q : ℚ) (hD : q.den ∣ D) :
    integralAtScale D q := by
  obtain ⟨k, hk⟩ := hD
  refine ⟨(k : ℤ) * q.num, ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, hk, Nat.cast_mul, mul_comm (q.den : ℚ),
    mul_assoc, mul_comm (q.den : ℚ), Rat.mul_den_eq_num]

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

private theorem nat_word_length (n : ℕ) : (natWord n).length = 2 * n.size + 1 := by
  simp [natWord, encode_nat_length]
  omega

private theorem rat_word_length (q : ℚ) :
    (ratWord q).length = 2 * q.num.natAbs.size + 2 * q.den.size + 3 := by
  simp [ratWord, intWord, nat_word_length]
  omega

private theorem reduced_fraction_size (p : ℚ) (z : ℤ) (d : ℕ) (hd : 0 < d)
    (h : p = (z : ℚ) / d) : p.den ≤ d ∧ p.num.natAbs ≤ z.natAbs := by
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have heq : Rat.divInt z (d : ℤ) = p := by rw [Rat.divInt_eq_div, Int.cast_natCast, h]
  have hfactor : ∃ k : ℤ, k ≠ 0 ∧ z = p.num * k ∧ (d : ℤ) = p.den * k := by
    cases p with
    | div a b hb hc => exact Rat.divInt_num_den hd' heq
  obtain ⟨k, hk, hn, hd⟩ := hfactor
  have hk' : 1 ≤ k.natAbs := by omega
  constructor
  · have he := congrArg Int.natAbs hd
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at he
    rw [he]
    exact Nat.le_mul_of_pos_right _ (by omega)
  · rw [hn, Int.natAbs_mul]
    exact Nat.le_mul_of_pos_right _ (by omega)

private def readUnaryLength : Word → Option (ℕ × Word)
  | [] => none
  | false :: w => some (0, w)
  | true :: w => (readUnaryLength w).map fun (n, rest) => (n + 1, rest)

private theorem read_unary_length_prefix (n : ℕ) (rest : Word) :
    readUnaryLength (List.replicate n true ++ false :: rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, readUnaryLength, ih, Option.map_some]

private def readFixedBits : ℕ → Word → Option (Word × Word)
  | 0, w => some ([], w)
  | _ + 1, [] => none
  | n + 1, b :: w => (readFixedBits n w).map fun (bits, rest) => (b :: bits, rest)

private theorem read_fixed_bits_prefix (bits rest : Word) :
    readFixedBits bits.length (bits ++ rest) = some (bits, rest) := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp only [List.length_cons, List.cons_append, readFixedBits, ih, Option.map_some]

private def readNatWord (w : Word) : Option (ℕ × Word) :=
  (readUnaryLength w).bind fun (n, rest) =>
    (readFixedBits n rest).map fun (bits, tail) => (Computability.decodeNat bits, tail)

private theorem read_nat_word_prefix (n : ℕ) (rest : Word) :
    readNatWord (natWord n ++ rest) = some (n, rest) := by
  simp only [readNatWord, natWord, List.append_assoc, List.cons_append, List.nil_append,
    read_unary_length_prefix, Option.bind_some, read_fixed_bits_prefix,
    Option.map_some, Computability.decode_encodeNat]

private def readIntWord : Word → Option (ℤ × Word)
  | [] => none
  | sign :: w =>
    (readNatWord w).map fun (n, tail) => ((if sign then -(n : ℤ) else n), tail)

private theorem read_int_word_prefix (z : ℤ) (rest : Word) :
    readIntWord (intWord z ++ rest) = some (z, rest) := by
  simp only [intWord, List.cons_append, readIntWord, read_nat_word_prefix, Option.map_some, decide_eq_true_eq]
  by_cases h : z < 0
  · rw [ite_eq_left h, ← Int.eq_neg_natAbs_of_nonpos h.le]
  · rw [ite_eq_right h, Int.natAbs_of_nonneg (le_of_not_gt h)]

private def readRatWord (w : Word) : Option (ℚ × Word) :=
  (readIntWord w).bind fun (num, rest) =>
    (readNatWord rest).bind fun (den, tail) =>
      if den = 0 then none else some (mkRat num den, tail)

private theorem read_rat_word_prefix (q : ℚ) (rest : Word) :
    readRatWord (ratWord q ++ rest) = some (q, rest) := by
  simp only [readRatWord, ratWord, List.append_assoc, read_int_word_prefix, Option.bind_some,
    read_nat_word_prefix, ite_eq_right q.den_ne_zero, Rat.mkRat_self]

private def readWordList {A : Type*} (item : Word → Option (A × Word)) :
    ℕ → Word → Option (List A × Word)
  | 0, w => some ([], w)
  | n + 1, w =>
    (item w).bind fun (a, rest) =>
      (readWordList item n rest).map fun (xs, tail) => (a :: xs, tail)

private theorem read_word_list_prefix {A : Type*} (item : Word → Option (A × Word))
    (encode : A → Word) (h : ∀ a rest, item (encode a ++ rest) = some (a, rest))
    (xs : List A) (tail : Word) :
    readWordList item xs.length (xs.flatMap encode ++ tail) = some (xs, tail) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, readWordList,
      h, Option.bind_some, ih, Option.map_some]

private theorem list_flat_map_length_bound {A B : Type*} (xs : List A) (f : A → List B)
    (n : ℕ) (h : ∀ a ∈ xs, (f a).length ≤ n) : (xs.flatMap f).length ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm]
    exact Nat.add_le_add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb))) (h a List.mem_cons_self)

private def slackContextWord (context payload : Word) : Word :=
  List.replicate context.length true ++ false :: (context ++ payload)

private def readSlackContext (w : Word) : Option (Word × Word) :=
  (readUnaryLength w).bind fun (length, rest) => readFixedBits length rest

private theorem read_slack_context_word (context payload : Word) :
    readSlackContext (slackContextWord context payload) = some (context, payload) := by
  simp only [readSlackContext, slackContextWord, read_unary_length_prefix, Option.bind_some, read_fixed_bits_prefix]

private theorem slack_context_word_length (context payload : Word) :
    (slackContextWord context payload).length = 2 * context.length + 1 + payload.length := by
  simp only [slackContextWord, List.length_append, List.length_replicate, List.length_cons]
  omega

private def batchEntryWord (w : Word) : Word :=
  List.replicate w.length true ++ false :: w

private def wordBatch (ws : List Word) : Word := ws.flatMap batchEntryWord

private theorem batch_entry_word_length (w : Word) : (batchEntryWord w).length = 2 * w.length + 1 := by
  simp only [batchEntryWord, List.length_append, List.length_cons, List.length_replicate]
  omega

private theorem word_batch_nonshort (ws : List Word) : ws.length ≤ (wordBatch ws).length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change ws.length + 1 ≤ (batchEntryWord w ++ wordBatch ws).length
    rw [List.length_append, batch_entry_word_length]
    omega

private theorem read_unary_length_sound (w : Word) (n : ℕ) (rest : Word)
    (h : readUnaryLength w = some (n, rest)) : w = List.replicate n true ++ false :: rest := by
  induction w generalizing n rest with
  | nil => simp [readUnaryLength] at h
  | cons b w ih =>
    cases b
    · simp only [readUnaryLength, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
    · cases hRead : readUnaryLength w with
      | none => simp [readUnaryLength, hRead] at h
      | some payload =>
        obtain ⟨m, tail⟩ := payload
        simp only [readUnaryLength, hRead, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rw [ih m tail hRead]
        rfl

private theorem read_fixed_bits_sound (n : ℕ) (w bits rest : Word) (h : readFixedBits n w = some (bits, rest)) :
    bits.length = n ∧ w = bits ++ rest := by
  induction n generalizing w bits rest with
  | zero =>
    simp only [readFixedBits, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    cases w with
    | nil => simp [readFixedBits] at h
    | cons b w =>
      cases hRead : readFixedBits n w with
      | none => simp [readFixedBits, hRead] at h
      | some payload =>
        obtain ⟨xs, tail⟩ := payload
        simp only [readFixedBits, hRead, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hl, hw⟩ := ih w xs tail hRead
        exact ⟨by simp only [List.length_cons, hl], by rw [hw]; rfl⟩

private theorem read_slack_context_sound (w context payload : Word)
    (h : readSlackContext w = some (context, payload)) : w = slackContextWord context payload := by
  unfold readSlackContext at h
  cases hRead : readUnaryLength w with
  | none => simp [hRead] at h
  | some body =>
    obtain ⟨length, rest⟩ := body
    simp only [hRead, Option.bind_some] at h
    obtain ⟨hl, he⟩ := read_fixed_bits_sound length rest context payload h
    rw [read_unary_length_sound w length rest hRead, ← hl, he]
    rfl

private theorem read_word_list_sound {α : Type*} (read : Word → Option (α × Word)) (encode : α → Word)
    (hRead : ∀ w a rest, read w = some (a, rest) → w = encode a ++ rest)
    (n : ℕ) (w : Word) (items : List α) (tail : Word)
    (h : readWordList read n w = some (items, tail)) :
    items.length = n ∧ w = items.flatMap encode ++ tail := by
  induction n generalizing w items tail with
  | zero =>
    simp only [readWordList, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    cases ha : read w with
    | none => simp [readWordList, ha] at h
    | some first =>
      obtain ⟨a, rest⟩ := first
      cases hm : readWordList read n rest with
      | none => simp [readWordList, ha, hm] at h
      | some result =>
        obtain ⟨xs, extra⟩ := result
        simp only [readWordList, ha, Option.bind_some, hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hl, hr⟩ := ih rest xs extra hm
        refine ⟨by simp only [List.length_cons, hl], ?_⟩
        rw [hRead w a rest ha, hr, List.flatMap_cons, List.append_assoc]

private def shoreSelectorIndex (i : ℕ) : Word :=
  List.replicate i true ++ [false]

end BoundedWeights.ExactLP
