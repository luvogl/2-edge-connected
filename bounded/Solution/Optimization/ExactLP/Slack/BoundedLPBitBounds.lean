module

public import Solution.Optimization.ExactLP.Slack.BoundedLPVertices
import all Solution.Optimization.ExactLP.Slack.BoundedLPVertices
import all Solution.Optimization.ExactLP.Slack.NormalizationEncoding
import Solution.Optimization.ExactLP.Imports
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Bit bounds for exact optima of bounded rational LPs -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset
open scoped Matrix

private def clearRational (scale : ℕ) (q : ℚ) : ℤ :=
  ((scale / q.den : ℕ) : ℤ) * q.num

private theorem cast_clear_rational (scale : ℕ) (q : ℚ) (h : q.den ∣ scale) :
    (clearRational scale q : ℚ) = (scale : ℚ) * q := by
  calc
    _ = ((scale / q.den : ℕ) : ℚ) * (q * (q.den : ℚ)) := by
      simp only [clearRational, Int.cast_mul, Int.cast_natCast, Rat.mul_den_eq_num]
    _ = ((scale / q.den : ℕ) : ℚ) * (q.den : ℚ) * q := by ring
    _ = _ := by rw [← Nat.cast_mul, Nat.div_mul_cancel h]

private theorem clear_rational_abs_le (scale : ℕ) (q : ℚ) (bound : ℕ) (h : q.num.natAbs ≤ bound) :
    (clearRational scale q).natAbs ≤ scale * bound := by
  simp only [clearRational, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul (Nat.div_le_self ..) h

private theorem tight_integer_lp_system {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (x : Fin n → ℚ) (hx : matrixLPDetermined A b x) (B : ℕ)
    (hA : ∀ i j, (A i j).den ≤ B ∧ (A i j).num.natAbs ≤ B)
    (hb : ∀ i, (b i).den ≤ B ∧ (b i).num.natAbs ≤ B) :
    ∃ (M : Matrix (Fin m) (Fin n) ℤ) (rhs : Fin m → ℤ),
      (∀ i j, (M i j).natAbs ≤ B ^ (n + 2)) ∧ (∀ i, (rhs i).natAbs ≤ B ^ (n + 2)) ∧
      (M.map (Int.cast : ℤ → ℚ)) *ᵥ x = (fun i => (rhs i : ℚ)) ∧
      ∀ d : Fin n → ℚ, (M.map (Int.cast : ℤ → ℚ)) *ᵥ d = 0 → d = 0 := by
  let scale (i : Fin m) := (b i).den * ∏ j, (A i j).den
  have hPos (i : Fin m) : 0 < scale i := Nat.mul_pos (b i).pos (prod_pos fun j _ => (A i j).pos)
  have hDenA (i : Fin m) (j : Fin n) : (A i j).den ∣ scale i :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem (fun k => (A i k).den) (mem_univ j)) _
  have hDenB (i : Fin m) : (b i).den ∣ scale i := dvd_mul_right _ _
  have hScale (i : Fin m) : scale i ≤ B ^ (n + 1) := by
    have hProd : (∏ j, (A i j).den) ≤ B ^ n := by
      simpa only [prod_const, card_univ, Fintype.card_fin] using
        (prod_le_prod (s := (univ : Finset (Fin n))) (fun j _ => (hA i j).1))
    rw [pow_succ']
    exact Nat.mul_le_mul (hb i).1 hProd
  let M : Matrix (Fin m) (Fin n) ℤ := Matrix.of fun i j =>
    if A i ⬝ᵥ x = b i then clearRational (scale i) (A i j) else 0
  let rhs (i : Fin m) : ℤ := if A i ⬝ᵥ x = b i then clearRational (scale i) (b i) else 0
  have hBound (i : Fin m) (q : ℚ) (hq : q.num.natAbs ≤ B) :
      (clearRational (scale i) q).natAbs ≤ B ^ (n + 2) := by
    rw [pow_succ]
    exact (clear_rational_abs_le _ _ _ hq).trans (Nat.mul_le_mul_right _ (hScale i))
  have hEval (u : Fin n → ℚ) (i : Fin m) :
      ((M.map (Int.cast : ℤ → ℚ)) *ᵥ u) i =
        if A i ⬝ᵥ x = b i then (scale i : ℚ) * (A i ⬝ᵥ u) else 0 := by
    simp only [Matrix.mulVec, Matrix.map_apply, M, Matrix.of_apply]
    by_cases hi : A i ⬝ᵥ x = b i
    · simp only [hi, ite_true]
      have hCoeff (j : Fin n) := cast_clear_rational (scale i) (A i j) (hDenA i j)
      simp only [dotProduct, hCoeff, mul_assoc, mul_sum]
    · simp only [hi, ite_false]
      simp only [dotProduct, Int.cast_zero, zero_mul, sum_const_zero]
  refine ⟨M, rhs, ?_, ?_, ?_, ?_⟩
  · intro i j
    by_cases hi : A i ⬝ᵥ x = b i
    · simpa only [M, Matrix.of_apply, hi, ite_true] using hBound i (A i j) (hA i j).2
    · simp only [M, Matrix.of_apply, hi, ite_false, Int.natAbs_zero, Nat.zero_le]
  · intro i
    by_cases hi : A i ⬝ᵥ x = b i
    · simpa only [rhs, hi, ite_true] using hBound i (b i) (hb i).2
    · simp only [rhs, hi, ite_false, Int.natAbs_zero, Nat.zero_le]
  · funext i
    rw [hEval]
    by_cases hi : A i ⬝ᵥ x = b i
    · simp only [rhs, hi, ite_true, cast_clear_rational _ _ (hDenB i)]
    · simp only [rhs, hi, ite_false, Int.cast_zero]
  · intro d hd
    apply hx d
    intro i hi
    have he := congrFun hd i
    rw [hEval, ite_eq_left ((mem_matrix_lp_tight_rows A b x i).mp hi), Pi.zero_apply] at he
    exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast (hPos i).ne')

private theorem int_dot_nat_abs_le {m : ℕ} (a b : Fin m → ℤ) (B : ℕ)
    (ha : ∀ i, (a i).natAbs ≤ B) (hb : ∀ i, (b i).natAbs ≤ B) :
    (a ⬝ᵥ b).natAbs ≤ m * B ^ 2 := by
  have hTerm (i : Fin m) : |a i * b i| ≤ ((B ^ 2 : ℕ) : ℤ) := by
    rw [← Int.natCast_natAbs, Nat.cast_le, Int.natAbs_mul, pow_two]
    exact Nat.mul_le_mul (ha i) (hb i)
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, dotProduct]
  calc
    |∑ i, a i * b i| ≤ ∑ i, |a i * b i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin m, ((B ^ 2 : ℕ) : ℤ) := sum_le_sum fun i _ => hTerm i
    _ = ((m * B ^ 2 : ℕ) : ℤ) := by simp [Nat.cast_mul]

private theorem int_det_nat_abs_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (B : ℕ)
    (hA : ∀ i j, (A i j).natAbs ≤ B) :
    A.det.natAbs ≤ n.factorial * B ^ n := by
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Nat.cast_mul, Nat.cast_pow]
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (fun i j => by
    change |A i j| ≤ (B : ℤ)
    rw [← Int.natCast_natAbs, Nat.cast_le]
    exact hA i j)
  simpa only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] using h

private theorem int_fraction_bounds (x : ℚ) (num den : ℤ) (hDen : den ≠ 0)
    (hEq : (num : ℚ) = (den : ℚ) * x) : x.den ≤ den.natAbs ∧ x.num.natAbs ≤ num.natAbs := by
  have hPos : 0 < den.natAbs := Int.natAbs_pos.mpr hDen
  have hCast : (den : ℚ) ≠ 0 := by exact_mod_cast hDen
  have hFraction : x = (num : ℚ) / (den : ℚ) := (eq_div_iff hCast).mpr (by rw [mul_comm, ← hEq])
  rcases le_or_gt 0 den with h | h
  · have hNat : (den : ℚ) = (den.natAbs : ℚ) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) (Int.eq_natAbs_of_nonneg h)
    rw [hNat] at hFraction
    exact reduced_fraction_size x num den.natAbs hPos hFraction
  · have hNat : (den.natAbs : ℚ) = -(den : ℚ) := by
      have he : (den.natAbs : ℤ) = -den := by rw [Int.natCast_natAbs, abs_of_neg h]
      simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun z : ℤ => (z : ℚ)) he
    have hFraction' : x = ((-num : ℤ) : ℚ) / (den.natAbs : ℚ) := by
      rw [hNat, Int.cast_neg, neg_div_neg_eq, ← hFraction]
    simpa only [Int.natAbs_neg] using reduced_fraction_size x (-num) den.natAbs hPos hFraction'

/-- Solve the integer normal equations of a determining system by Cramer's rule.
The sum-of-squares argument keeps all rectangular systems, including overdetermined ones. -/
private theorem determined_int_system_fraction_bounds {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) (x : Fin n → ℚ) (B : ℕ)
    (hA : ∀ i j, (A i j).natAbs ≤ B) (hb : ∀ i, (b i).natAbs ≤ B)
    (hx : (A.map (Int.cast : ℤ → ℚ)) *ᵥ x = fun i => (b i : ℚ))
    (hKer : ∀ d : Fin n → ℚ, (A.map (Int.cast : ℤ → ℚ)) *ᵥ d = 0 → d = 0) :
    ∀ j, (x j).den ≤ n.factorial * (m * B ^ 2) ^ n ∧
      (x j).num.natAbs ≤ n.factorial * (m * B ^ 2) ^ n := by
  let Q := A.map (Int.castRingHom ℚ)
  let gram := Aᵀ * A
  let rhs := Aᵀ *ᵥ b
  let R := gram.map (Int.castRingHom ℚ)
  have hMap : R = Qᵀ * Q := Matrix.map_mul
  have hRhs : (fun i => (rhs i : ℚ)) = Qᵀ *ᵥ (fun i => (b i : ℚ)) := by
    funext i
    exact RingHom.map_mulVec (Int.castRingHom ℚ) Aᵀ b i
  have hSystem : R *ᵥ x = fun i => (rhs i : ℚ) := by
    rw [hMap, ← Matrix.mulVec_mulVec, hRhs]
    exact congrArg (Qᵀ *ᵥ ·) hx
  have hDetCast (T : Matrix (Fin n) (Fin n) ℤ) : (T.det : ℚ) = (T.map (Int.castRingHom ℚ)).det :=
    (Int.castRingHom ℚ).map_det T
  have hDet : gram.det ≠ 0 := by
    intro h0
    have hDetQ : R.det = 0 := by
      change (gram.map (Int.castRingHom ℚ)).det = 0
      rw [← hDetCast, h0, Int.cast_zero]
    obtain ⟨d, hd, hNull⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDetQ
    have hSquare := congrArg (d ⬝ᵥ ·) hNull
    rw [hMap, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, dotProduct_zero,
      dotProduct_self_eq_zero] at hSquare
    exact hd (hKer d hSquare)
  have hGram (i j : Fin n) : (gram i j).natAbs ≤ m * B ^ 2 :=
    int_dot_nat_abs_le (fun k => A k i) (fun k => A k j) B (fun k => hA k i) (fun k => hA k j)
  have hRight (j : Fin n) : (rhs j).natAbs ≤ m * B ^ 2 :=
    int_dot_nat_abs_le (fun k => A k j) b B (fun k => hA k j) hb
  have hCramer : R.cramer (fun i => (rhs i : ℚ)) = R.det • x := by
    rw [← hSystem, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  intro j
  let C := gram.updateCol j rhs
  have hCramerAt : (C.det : ℚ) = (gram.det : ℚ) * x j := by
    have he := congrFun hCramer j
    rw [Matrix.cramer_apply] at he
    change (R.updateCol j (fun i => (rhs i : ℚ))).det = R.det * x j at he
    have hCol : C.map (Int.castRingHom ℚ) = R.updateCol j (fun i => (rhs i : ℚ)) := Matrix.map_updateCol _
    rw [← hCol, ← hDetCast] at he
    change (C.det : ℚ) = (gram.map (Int.castRingHom ℚ)).det * x j at he
    rw [← hDetCast] at he
    exact he
  obtain ⟨hDen, hNum⟩ := int_fraction_bounds (x j) C.det gram.det hDet hCramerAt
  refine ⟨hDen.trans (int_det_nat_abs_le gram _ hGram), hNum.trans (int_det_nat_abs_le C _ ?_)⟩
  intro i k
  by_cases hk : k = j
  · subst k
    simpa [C] using hRight i
  · simpa [C, Matrix.updateCol_apply, hk] using hGram i k

private theorem matrix_lp_determined_fraction_bounds {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (x : Fin n → ℚ) (hx : matrixLPDetermined A b x) (B : ℕ)
    (hA : ∀ i j, (A i j).den ≤ B ∧ (A i j).num.natAbs ≤ B)
    (hb : ∀ i, (b i).den ≤ B ∧ (b i).num.natAbs ≤ B) :
    ∀ j, (x j).den ≤ n.factorial * (m * (B ^ (n + 2)) ^ 2) ^ n ∧
      (x j).num.natAbs ≤ n.factorial * (m * (B ^ (n + 2)) ^ 2) ^ n := by
  obtain ⟨M, rhs, hM, hRhs, hEq, hKer⟩ := tight_integer_lp_system A b x hx B hA hb
  exact determined_int_system_fraction_bounds M rhs x _ hM hRhs hEq hKer

private theorem encoded_member_length_le {α : Type*} (encode : α → Word) (xs : List α) (a : α) (ha : a ∈ xs) :
    (encode a).length ≤ (xs.flatMap encode).length := by
  have hSub := (List.singleton_sublist.mpr ha).flatMap encode
  simpa only [List.flatMap_singleton] using hSub.length_le

private theorem listed_lp_dimensions_le_wire (lp : ListedRationalLP) :
    lp.1.length ≤ (listedLPWord lp).length ∧ lp.2.length ≤ (listedLPWord lp).length := by
  have hCols := rational_list_encoding_length lp.1
  have hRows := listed_lp_row_count_le_bits lp.2
  simp only [listedLPWord, List.length_append]
  omega

private theorem listed_lp_row_length_le_wire (lp : ListedRationalLP) (i : Fin lp.2.length) :
    (encodeListedLPRow lp.2[i.val]).length ≤ (listedLPWord lp).length := by
  have h := encoded_member_length_le encodeListedLPRow lp.2 lp.2[i.val] (List.getElem_mem i.isLt)
  simp only [listedLPWord, List.length_append]
  omega

private theorem listed_lp_entry_lengths_le_wire (lp : ListedRationalLP) (hr : ListedLPRectangular lp) :
    (∀ i j, (ratWord (listedLPCoefficients lp hr i j)).length ≤ (listedLPWord lp).length) ∧
      (∀ i, (ratWord (listedLPRhs lp i)).length ≤ (listedLPWord lp).length) := by
  constructor
  · intro i j
    have h := encoded_member_length_le ratWord lp.2[i.val].2 (listedLPCoefficients lp hr i j)
      (by rw [← listed_lp_row_coefficients lp hr i]; exact List.mem_ofFn.mpr ⟨j, rfl⟩)
    have hRow := listed_lp_row_length_le_wire lp i
    simp only [encodeListedLPRow, List.length_append] at hRow
    omega
  · intro i
    have hRow := listed_lp_row_length_le_wire lp i
    simp only [encodeListedLPRow, List.length_append] at hRow
    exact (Nat.le_add_right _ _).trans hRow

private theorem rat_parts_le_power_of_wire_length (q : ℚ) (L : ℕ) (h : (ratWord q).length ≤ L) :
    q.den ≤ 2 ^ L ∧ q.num.natAbs ≤ 2 ^ L := by
  rw [rat_word_length] at h
  exact ⟨(Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

private def listedLPPrecision (L : ℕ) : ℕ := 2 * L ^ 3 + 6 * L ^ 2

private theorem determinant_bound_le_power_of_wire_length (m n L : ℕ) (hm : m ≤ L) (hn : n ≤ L) :
    n.factorial * (m * ((2 ^ L) ^ (n + 2)) ^ 2) ^ n ≤ 2 ^ listedLPPrecision L := by
  have hN : n ≤ 2 ^ L := hn.trans (Nat.lt_pow_self (a := 2) (by decide)).le
  have hM : m ≤ 2 ^ L := hm.trans (Nat.lt_pow_self (a := 2) (by decide)).le
  have hF : n.factorial ≤ (2 ^ L) ^ n := (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hN _)
  have hEntries : m * ((2 ^ L) ^ (n + 2)) ^ 2 ≤ 2 ^ (L + 2 * (L * (L + 2))) := by
    calc
      _ ≤ (2 ^ L) * ((2 ^ L) ^ (L + 2)) ^ 2 :=
        Nat.mul_le_mul hM (Nat.pow_le_pow_left (Nat.pow_le_pow_right (Nat.two_pow_pos L) (by omega)) _)
      _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  calc
    _ ≤ (2 ^ L) ^ n * (2 ^ (L + 2 * (L * (L + 2)))) ^ n :=
      Nat.mul_le_mul hF (Nat.pow_le_pow_left hEntries _)
    _ = 2 ^ ((L + (L + 2 * (L * (L + 2)))) * n) := by rw [← mul_pow, ← pow_add, ← pow_mul]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      apply (Nat.mul_le_mul_left _ hn).trans
      simp only [listedLPPrecision]
      ring_nf
      exact le_rfl

/-- A bound depending only on the input bit length, valid for every point
determined by tight constraints, even when the feasible set has empty interior. -/
private theorem listed_lp_determined_fraction_bounds (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (x : Fin lp.1.length → ℚ) (hx : matrixLPDetermined (listedLPCoefficients lp hr) (listedLPRhs lp) x) :
    ∀ j, (x j).den ≤ 2 ^ listedLPPrecision (listedLPWord lp).length ∧
      (x j).num.natAbs ≤ 2 ^ listedLPPrecision (listedLPWord lp).length := by
  let L := (listedLPWord lp).length
  obtain ⟨hA, hb⟩ := listed_lp_entry_lengths_le_wire lp hr
  obtain ⟨hn, hm⟩ := listed_lp_dimensions_le_wire lp
  have hBounds := matrix_lp_determined_fraction_bounds (listedLPCoefficients lp hr) (listedLPRhs lp) x hx (2 ^ L)
    (fun i j => rat_parts_le_power_of_wire_length _ L (hA i j))
    (fun i => rat_parts_le_power_of_wire_length _ L (hb i))
  have hD := determinant_bound_le_power_of_wire_length lp.2.length lp.1.length L hm hn
  exact fun j => ⟨(hBounds j).1.trans hD, (hBounds j).2.trans hD⟩

/-- The exact optimal assignment has an encoding of polynomial length. -/
private theorem listed_lp_exists_short_optimum (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (hb : ListedLPBounded lp) (hf : ∃ values, ListedLPFeasible lp values) :
    ∃ values, ListedLPOptimal lp values ∧
      (values.flatMap ratWord).length ≤ (listedLPWord lp).length * (4 * listedLPPrecision (listedLPWord lp).length + 7) := by
  obtain ⟨x, hBest, hDet⟩ := listed_lp_exists_determined_optimum lp hr hb hf
  let L := (listedLPWord lp).length
  let precision := listedLPPrecision L
  have hPart := listed_lp_determined_fraction_bounds lp hr x hDet
  have hLen (j : Fin lp.1.length) : (ratWord (x j)).length ≤ 4 * precision + 7 := by
    obtain ⟨hDen, hNum⟩ := hPart j
    have h₁ := Nat.size_le_size hDen
    have h₂ := Nat.size_le_size hNum
    rw [Nat.size_pow] at h₁ h₂
    rw [rat_word_length]
    change (x j).den.size ≤ precision + 1 at h₁
    change (x j).num.natAbs.size ≤ precision + 1 at h₂
    omega
  refine ⟨List.ofFn x, hBest, ?_⟩
  have hWire : lp.1.length ≤ L := (listed_lp_dimensions_le_wire lp).1
  have hList := list_flat_map_length_bound (List.ofFn x) ratWord (4 * precision + 7) (fun q hq => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
    exact hLen j)
  rw [List.length_ofFn] at hList
  exact hList.trans (Nat.mul_le_mul_right _ hWire)

end BoundedWeights.ExactLP
