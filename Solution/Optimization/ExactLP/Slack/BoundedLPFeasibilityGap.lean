module

public import Solution.Optimization.ExactLP.Slack.LPObjectiveThreshold
public import Solution.Optimization.ExactLP.Slack.BoundedLPConstraintBitBounds
import all Solution.Optimization.ExactLP.Slack.LPObjectiveThreshold
import all Solution.Optimization.ExactLP.Slack.BoundedLPConstraintBitBounds
import Solution.Optimization.ExactLP.Imports

/-! # An exact feasibility gap for bounded rational linear programs -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset
open scoped Matrix

private def violationMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    Matrix (Fin (m + (n + 1) + (n + 1))) (Fin (n + 1)) ℚ :=
  fun i j =>
    Fin.append
      (Fin.append (fun k : Fin m => (Fin.cons (1 : ℚ) (fun c : Fin n => A k c) : Fin (n + 1) → ℚ))
        (fun (k c : Fin (n + 1)) => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) k c))
      (fun (k c : Fin (n + 1)) => (-(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)) k c) i j

private def violationRhs {m n : ℕ} (b : Fin m → ℚ) (radius cap : ℚ) :
    Fin (m + (n + 1) + (n + 1)) → ℚ :=
  Fin.addCases (Fin.addCases b (Fin.cons 0 (fun _ : Fin n => -radius))) (Fin.cons (-cap) (fun _ : Fin n => -radius))

private def violationObjective (n : ℕ) : Fin (n + 1) → ℚ := Pi.single 0 (-1)

private theorem violation_objective_eval {n : ℕ} (y : Fin (n + 1) → ℚ) :
    violationObjective n ⬝ᵥ y = -y 0 := by
  rw [violationObjective, single_dotProduct, neg_one_mul]

private theorem dotProduct_cons_pair {n : ℕ} (a b : ℚ) (u v : Fin n → ℚ) :
    Fin.cons a u ⬝ᵥ Fin.cons b v = a * b + u ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

private theorem violation_feasible_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (radius cap t : ℚ) (x : Fin n → ℚ) :
    matrixLPFeasible (violationMatrix A) (violationRhs (n := n) b radius cap) (Fin.cons t x) ↔
      0 ≤ t ∧ t ≤ cap ∧ (∀ j, |x j| ≤ radius) ∧ ∀ i, b i ≤ t + A i ⬝ᵥ x := by
  let y : Fin (n + 1) → ℚ := Fin.cons t x
  have hDiag (j : Fin (n + 1)) : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) j ⬝ᵥ y = y j :=
    congrFun (Matrix.one_mulVec y) j
  have hNegative (j : Fin (n + 1)) : (-(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)) j ⬝ᵥ y = -y j := by
    change -((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) j) ⬝ᵥ y = -y j
    rw [neg_dotProduct, hDiag]
  have hRow (i : Fin m) : Fin.cons (1 : ℚ) (A i) ⬝ᵥ y = t + A i ⬝ᵥ x := by
    simp only [y, dotProduct_cons_pair, one_mul]
  have hOriginal (i : Fin m) :
      violationMatrix A (Fin.castAdd (n + 1) (Fin.castAdd (n + 1) i)) = Fin.cons 1 (A i) := by
    funext j
    simp only [violationMatrix, Fin.append_left]
  have hLow (i : Fin (n + 1)) :
      violationMatrix A (Fin.castAdd (n + 1) (Fin.natAdd m i)) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) i := by
    funext j
    simp only [violationMatrix, Fin.append_left, Fin.append_right]
  have hHigh (i : Fin (n + 1)) :
      violationMatrix A (Fin.natAdd (m + (n + 1)) i) = (-(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)) i := by
    funext j
    simp only [violationMatrix, Fin.append_right]
  have hParts :
      matrixLPFeasible (violationMatrix A) (violationRhs (n := n) b radius cap) y ↔
        (∀ i, b i ≤ t + A i ⬝ᵥ x) ∧
        (∀ j, (Fin.cons 0 (fun _ : Fin n => -radius) : Fin (n + 1) → ℚ) j ≤ y j) ∧
        (∀ j, (Fin.cons (-cap) (fun _ : Fin n => -radius) : Fin (n + 1) → ℚ) j ≤ -y j) := by
    unfold matrixLPFeasible
    rw [Fin.forall_fin_add, Fin.forall_fin_add]
    simp only [violationRhs, Fin.addCases_left, Fin.addCases_right, hOriginal, hLow, hHigh, hRow, hDiag, hNegative,
      and_assoc]
  refine hParts.trans ?_
  simp only [Fin.forall_fin_succ, y, Fin.cons_zero, Fin.cons_succ, abs_le, neg_le_neg_iff]
  constructor
  · rintro ⟨hr, ⟨ht, hlo⟩, hcap, hhi⟩
    exact ⟨ht, hcap, fun j => ⟨hlo j, hhi j⟩, hr⟩
  · rintro ⟨ht, hcap, hxBox, hr⟩
    exact ⟨hr, ⟨ht, fun j => (hxBox j).1⟩, hcap, fun j => (hxBox j).2⟩

private theorem violation_rhs_bounds {m n : ℕ} (b : Fin m → ℚ) (R H B : ℕ)
    (hOne : 1 ≤ B) (hR : R ≤ B) (hH : H ≤ B) (hb : ∀ i, (b i).den ≤ B ∧ (b i).num.natAbs ≤ B) :
    ∀ i : Fin (m + (n + 1) + (n + 1)),
      (violationRhs (n := n) b (R : ℚ) (H : ℚ) i).den ≤ B ∧
        (violationRhs (n := n) b (R : ℚ) (H : ℚ) i).num.natAbs ≤ B := by
  rw [Fin.forall_fin_add, Fin.forall_fin_add]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro j
    simpa only [violationRhs, Fin.addCases_left] using hb j
  · intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [violationRhs, Fin.addCases_left, Fin.addCases_right, Fin.cons_zero,
        Rat.den_zero, Rat.num_zero, Int.natAbs_zero, hOne, Nat.zero_le, and_self]
    · simp only [violationRhs, Fin.addCases_left, Fin.addCases_right, Fin.cons_succ,
        Rat.den_neg_eq_den, Rat.den_natCast, Rat.num_neg_eq_neg_num, Rat.num_natCast,
        Int.natAbs_neg, Int.natAbs_natCast, hOne, hR, and_self]
  · intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [violationRhs, Fin.addCases_right, Fin.cons_zero, Rat.den_neg_eq_den, Rat.den_natCast,
        Rat.num_neg_eq_neg_num, Rat.num_natCast, Int.natAbs_neg, Int.natAbs_natCast, hOne, hH, and_self]
    · simp only [violationRhs, Fin.addCases_right, Fin.cons_succ, Rat.den_neg_eq_den, Rat.den_natCast,
        Rat.num_neg_eq_neg_num, Rat.num_natCast, Int.natAbs_neg, Int.natAbs_natCast, hOne, hR, and_self]

private theorem violation_matrix_bounds {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (B : ℕ)
    (hB : 1 ≤ B) (hA : ∀ i j, (A i j).den ≤ B ∧ (A i j).num.natAbs ≤ B) :
    ∀ (i : Fin (m + (n + 1) + (n + 1))) (j : Fin (n + 1)),
      (violationMatrix A i j).den ≤ B ∧ (violationMatrix A i j).num.natAbs ≤ B := by
  have hZero : (0 : ℚ).den ≤ B ∧ (0 : ℚ).num.natAbs ≤ B := by simp [hB]
  have hOne : (1 : ℚ).den ≤ B ∧ (1 : ℚ).num.natAbs ≤ B := by simp [hB]
  have hNegative : (-1 : ℚ).den ≤ B ∧ (-1 : ℚ).num.natAbs ≤ B := by simpa using hOne
  rw [Fin.forall_fin_add, Fin.forall_fin_add]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro k j
    unfold violationMatrix
    simp only [Fin.append_left]
    refine Fin.cases ?_ (fun l => ?_) j
    · simpa only [Fin.cons_zero] using hOne
    · simpa only [Fin.cons_succ] using hA k _
  · intro k j
    unfold violationMatrix
    simp only [Fin.append_left, Fin.append_right, Matrix.one_apply]
    split
    · exact hOne
    · exact hZero
  · intro k j
    unfold violationMatrix
    simp only [Fin.append_right, Matrix.neg_apply, Matrix.one_apply]
    split
    · exact hNegative
    · simpa only [neg_zero] using hZero

private theorem rat_positive_ge_inverse_bound (q : ℚ) (D : ℕ) (hq : 0 < q) (hD : q.den ≤ D) :
    (1 : ℚ) / (D : ℚ) ≤ q := by
  have hNum : 0 < q.num := by
    have hx : (0 : ℚ) < (q.num : ℚ) := by
      rw [← Rat.mul_den_eq_num]
      exact mul_pos hq (by exact_mod_cast q.pos)
    exact_mod_cast hx
  have hNumOne : (1 : ℚ) ≤ (q.num : ℚ) := by exact_mod_cast (show (1 : ℤ) ≤ q.num by omega)
  have hProd : (1 : ℚ) ≤ q * (D : ℚ) := by
    rw [← Rat.mul_den_eq_num] at hNumOne
    exact hNumOne.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hD) hq.le)
  exact (div_le_iff₀ (by exact_mod_cast q.pos.trans_le hD)).mpr hProd

private def feasibilityBoxRadius (L : ℕ) : ℕ := 2 ^ listedLPPrecision L

private def feasibilityGapExponent (L : ℕ) : ℕ :=
  listedLPPrecision (4 * L + listedLPPrecision L + 8)

private def feasibilityGapDenominator (L : ℕ) : ℕ := 2 ^ feasibilityGapExponent L

private def feasibilityTolerance (L : ℕ) : ℚ := 1 / (4 * (feasibilityGapDenominator L : ℚ))

private theorem feasibility_tolerance_pos (L : ℕ) : 0 < feasibilityTolerance L := by
  unfold feasibilityTolerance feasibilityGapDenominator
  positivity

private theorem twice_feasibility_tolerance_lt_gap (L : ℕ) :
    2 * feasibilityTolerance L < (1 : ℚ) / (feasibilityGapDenominator L : ℚ) := by
  have hD : (0 : ℚ) < (feasibilityGapDenominator L : ℚ) := by
    unfold feasibilityGapDenominator
    positivity
  unfold feasibilityTolerance
  have hScale : 2 * (1 / (4 * (feasibilityGapDenominator L : ℚ))) = 2 / (4 * (feasibilityGapDenominator L : ℚ)) := by
    rw [← mul_div_assoc, mul_one]
  rw [hScale, div_lt_div_iff₀ (mul_pos (by norm_num) hD) hD]
  linarith

private theorem twice_feasibility_tolerance_le_one (L : ℕ) : 2 * feasibilityTolerance L ≤ 1 := by
  apply (twice_feasibility_tolerance_lt_gap L).le.trans
  apply div_le_one_of_le₀
  · exact_mod_cast (Nat.one_le_two_pow (n := feasibilityGapExponent L))
  · unfold feasibilityGapDenominator
    positivity

/-- With the coordinate box imposed, minimizing a common relaxation of the
rows has a denominator bound independent of the number of rows. -/
private theorem exists_minimum_row_violation {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (L : ℕ) (hn : n ≤ L)
    (hA : ∀ i j, (A i j).den ≤ 2 ^ L ∧ (A i j).num.natAbs ≤ 2 ^ L)
    (hb : ∀ i, (b i).den ≤ 2 ^ L ∧ (b i).num.natAbs ≤ 2 ^ L) :
    let R : ℚ := (feasibilityBoxRadius L : ℚ) + 2
    let H : ℚ := ((2 ^ L : ℕ) : ℚ)
    ∃ (t : ℚ) (x : Fin n → ℚ),
      t.den ≤ feasibilityGapDenominator L ∧ 0 ≤ t ∧ (∀ i, b i ≤ t + A i ⬝ᵥ x) ∧
        ∀ u : ℚ, ∀ y : Fin n → ℚ, 0 ≤ u → u ≤ H → (∀ j, |y j| ≤ R) →
          (∀ i, b i ≤ u + A i ⬝ᵥ y) → t ≤ u := by
  let Rn := feasibilityBoxRadius L + 2
  let Hn : ℕ := 2 ^ L
  let R := (feasibilityBoxRadius L : ℚ) + 2
  let H := (Hn : ℚ)
  let M := violationMatrix A
  let rhs := violationRhs (n := n) b R H
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hH : 0 ≤ H := Nat.cast_nonneg _
  have hFeas : matrixLPFeasible M rhs (Fin.cons H (0 : Fin n → ℚ)) := by
    apply (violation_feasible_iff A b R H H 0).mpr
    refine ⟨hH, le_rfl, fun j => ?_, fun i => ?_⟩
    · simpa only [Pi.zero_apply, abs_zero] using hR
    · rw [dotProduct_zero, add_zero]
      exact (le_abs_self (b i)).trans (rat_abs_le_of_numerator_le (b i) Hn (hb i).2)
  have hBound : ∃ C : ℚ, ∀ y, matrixLPFeasible M rhs y → ∀ j, |y j| ≤ C := by
    refine ⟨max R H, fun y hy j => ?_⟩
    have hCons := (Fin.cons_self_tail y).symm ▸ hy
    obtain ⟨h0, hCap, hBox, _⟩ := (violation_feasible_iff A b R H (y 0) (Fin.tail y)).mp hCons
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [abs_of_nonneg h0]
      exact hCap.trans (le_max_right ..)
    · exact (hBox k).trans (le_max_left ..)
  obtain ⟨v, hv, hVertex, hMax⟩ :=
    matrix_lp_exists_determined_optimum M rhs (violationObjective n) ⟨_, hFeas⟩ hBound
  let T := 4 * L + listedLPPrecision L + 8
  have hBB : Hn ≤ 2 ^ T := Nat.pow_le_pow_right (by decide) (by dsimp [T]; omega)
  have hRB : Rn ≤ 2 ^ T := by
    have hOne : 1 ≤ feasibilityBoxRadius L := Nat.one_le_two_pow
    calc
      _ ≤ 4 * feasibilityBoxRadius L := by dsimp [Rn]; omega
      _ = 2 ^ (listedLPPrecision L + 2) := by rw [feasibilityBoxRadius, pow_add]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [T]; omega)
  have hEntryA := violation_matrix_bounds A (2 ^ T) Nat.one_le_two_pow
    (fun i j => ⟨(hA i j).1.trans hBB, (hA i j).2.trans hBB⟩)
  have hEntryB := violation_rhs_bounds (n := n) b Rn Hn (2 ^ T) Nat.one_le_two_pow hRB hBB
    (fun i => ⟨(hb i).1.trans hBB, (hb i).2.trans hBB⟩)
  simp only [Rn, Nat.cast_add, Nat.cast_ofNat] at hEntryB
  have hSize : n + 1 ≤ T := by dsimp [T]; omega
  have hParts := matrix_lp_determined_fraction_bounds_of_entry_bound M rhs v hVertex T hSize hEntryA hEntryB
  let t := v 0
  let x := Fin.tail v
  have hCons : matrixLPFeasible M rhs (Fin.cons t x) := by dsimp only [t, x]; rwa [Fin.cons_self_tail]
  obtain ⟨h0, _, _, hRows⟩ := (violation_feasible_iff A b R H t x).mp hCons
  refine ⟨t, x, (hParts 0).1, h0, hRows, ?_⟩
  intro u y hu0 huCap hy hConstraints
  have hPoint := (violation_feasible_iff A b R H u y).mpr ⟨hu0, huCap, hy, hConstraints⟩
  have h := hMax (Fin.cons u y) hPoint
  rw [violation_objective_eval, violation_objective_eval, Fin.cons_zero] at h
  exact neg_le_neg_iff.mp h

/-- Even twice the tolerance cannot make an infeasible system feasible
inside the larger coordinate box. -/
private theorem rational_feasible_of_small_violation_of_entry_bound {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (L : ℕ) (hn : n ≤ L)
    (hA : ∀ i j, (A i j).den ≤ 2 ^ L ∧ (A i j).num.natAbs ≤ 2 ^ L)
    (hb : ∀ i, (b i).den ≤ 2 ^ L ∧ (b i).num.natAbs ≤ 2 ^ L)
    (y : Fin n → ℚ) (hy : ∀ j, |y j| ≤ (feasibilityBoxRadius L : ℚ) + 2)
    (hNear : ∀ i, b i ≤ 2 * feasibilityTolerance L + A i ⬝ᵥ y) :
    ∃ x, matrixLPFeasible A b x := by
  obtain ⟨t, x, hDen, h0, hRows, hMinimum⟩ := exists_minimum_row_violation A b L hn hA hb
  have hCap : 2 * feasibilityTolerance L ≤ ((2 ^ L : ℕ) : ℚ) :=
    (twice_feasibility_tolerance_le_one L).trans (by exact_mod_cast (Nat.one_le_two_pow (n := L)))
  have hUpper := hMinimum (2 * feasibilityTolerance L) y (by linarith [feasibility_tolerance_pos L]) hCap hy hNear
  have ht : t = 0 := by
    by_contra hne
    have hLower := rat_positive_ge_inverse_bound t (feasibilityGapDenominator L) (lt_of_le_of_ne h0 (Ne.symm hne)) hDen
    exact ((twice_feasibility_tolerance_lt_gap L).trans_le hLower).not_ge hUpper
  exact ⟨x, fun i => by simpa only [ht, zero_add] using hRows i⟩

private theorem rational_feasible_of_small_violation {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (L : ℕ) (_hm : m ≤ L) (hn : n ≤ L)
    (hA : ∀ i j, (A i j).den ≤ 2 ^ L ∧ (A i j).num.natAbs ≤ 2 ^ L)
    (hb : ∀ i, (b i).den ≤ 2 ^ L ∧ (b i).num.natAbs ≤ 2 ^ L)
    (y : Fin n → ℚ) (hy : ∀ j, |y j| ≤ (feasibilityBoxRadius L : ℚ) + 2)
    (hNear : ∀ i, b i ≤ 2 * feasibilityTolerance L + A i ⬝ᵥ y) :
    ∃ x, matrixLPFeasible A b x :=
  rational_feasible_of_small_violation_of_entry_bound A b L hn hA hb y hy hNear

end BoundedWeights.ExactLP
