module

public import Solution.Optimization.ExactLP.Slack.BoundedLPFeasibilityGap
import all Solution.Optimization.ExactLP.Slack.BoundedLPFeasibilityGap
import Solution.Optimization.ExactLP.Imports

/-! # A full-dimensional relaxation for exact LP feasibility -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset
open scoped Matrix

private def feasibilityInnerRadius (L n : ℕ) : ℚ := 1 / (2 : ℚ) ^ (feasibilityGapExponent L + 2 + L + n)

private theorem feasibility_tolerance_as_power (L : ℕ) :
    feasibilityTolerance L = 1 / (2 : ℚ) ^ (feasibilityGapExponent L + 2) := by
  simp only [feasibilityTolerance, feasibilityGapDenominator, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  norm_num
  rw [mul_comm]

private theorem feasibility_inner_radius_pos (L n : ℕ) : 0 < feasibilityInnerRadius L n := by
  unfold feasibilityInnerRadius
  positivity

private theorem feasibility_inner_radius_mul (L n : ℕ) :
    ((2 ^ L : ℕ) : ℚ) * ((2 ^ n : ℕ) : ℚ) * feasibilityInnerRadius L n = feasibilityTolerance L := by
  rw [feasibilityInnerRadius, feasibility_tolerance_as_power]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  have hPow : (2 : ℚ) ^ (feasibilityGapExponent L + 2 + L + n) =
      (2 : ℚ) ^ (feasibilityGapExponent L + 2) * ((2 : ℚ) ^ L * (2 : ℚ) ^ n) := by
    simp only [pow_add, mul_assoc]
  rw [hPow]
  field_simp

private theorem feasibility_inner_radius_le_one (L n : ℕ) : feasibilityInnerRadius L n ≤ 1 := by
  apply (div_le_one_of_le₀ ?_ ?_)
  · exact one_le_pow₀ (by norm_num)
  · positivity

private theorem feasibility_radius_controls_row (L n : ℕ) :
    (n : ℚ) * ((2 ^ L : ℕ) : ℚ) * feasibilityInnerRadius L n ≤ feasibilityTolerance L := by
  have hN : (n : ℚ) ≤ ((2 ^ n : ℕ) : ℚ) := by exact_mod_cast (Nat.lt_pow_self (a := 2) (by decide) : n < 2 ^ n).le
  calc
    _ ≤ ((2 ^ n : ℕ) : ℚ) * ((2 ^ L : ℕ) : ℚ) * feasibilityInnerRadius L n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg _)) (feasibility_inner_radius_pos ..).le
    _ = _ := by rw [mul_comm ((2 ^ n : ℕ) : ℚ), feasibility_inner_radius_mul]

private def realRowDot {n : ℕ} (a : Fin n → ℚ) (y : Fin n → ℝ) : ℝ :=
  (fun j => (a j : ℝ)) ⬝ᵥ y

private theorem cast_dotProduct_real {n : ℕ} (a x : Fin n → ℚ) :
    realRowDot a (fun j => (x j : ℝ)) = (a ⬝ᵥ x : ℚ) := by
  simp only [realRowDot, dotProduct, Rat.cast_sum, Rat.cast_mul]

private def robustLPRegion {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (L : ℕ) :
    Set (Fin n → ℝ) :=
  {y | (∀ j, |y j| ≤ (feasibilityBoxRadius L : ℝ) + 1) ∧
    ∀ i, (b i : ℝ) ≤ (feasibilityTolerance L : ℝ) + realRowDot (A i) y}

private theorem real_row_dot_change_le {n : ℕ} (a : Fin n → ℚ) (x y : Fin n → ℝ) (B r : ℝ)
    (hA : ∀ j, |(a j : ℝ)| ≤ B) (hBox : ∀ j, |x j - y j| ≤ r) (hB : 0 ≤ B) :
    |realRowDot a x - realRowDot a y| ≤ (n : ℝ) * B * r := by
  rw [realRowDot, realRowDot, ← dotProduct_sub, dotProduct]
  change |∑ j : Fin n, (a j : ℝ) * (x j - y j)| ≤ _
  calc
    _ ≤ ∑ j : Fin n, |(a j : ℝ) * (x j - y j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, B * r := sum_le_sum (fun j _ => by
      rw [abs_mul]
      exact mul_le_mul (hA j) (hBox j) (abs_nonneg _) hB)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

private theorem real_point_abs_le_of_near {n : ℕ} (x y : Fin n → ℝ) (B r : ℝ)
    (hX : ∀ j, |x j| ≤ B) (hNear : ∀ j, |y j - x j| ≤ r) :
    ∀ j, |y j| ≤ B + r := by
  intro j
  have h := abs_add_le (y j - x j) (x j)
  rw [sub_add_cancel] at h
  linarith [hX j, hNear j]

private theorem exists_rational_point_near {n : ℕ} (y : Fin n → ℝ) (r : ℝ) (hr : 0 < r) :
    ∃ x : Fin n → ℚ, ∀ j, |(x j : ℝ) - y j| ≤ r := by
  have hPoint (j : Fin n) : ∃ q : ℚ, |(q : ℝ) - y j| ≤ r := by
    obtain ⟨q, hlo, hhi⟩ := exists_rat_btwn (show y j - r < y j + r by linarith)
    exact ⟨q, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  choose x hx using hPoint
  exact ⟨x, hx⟩

private theorem rational_feasible_of_robust_point {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (L : ℕ) (hm : m ≤ L) (hn : n ≤ L)
    (hA : ∀ i j, (A i j).den ≤ 2 ^ L ∧ (A i j).num.natAbs ≤ 2 ^ L)
    (hb : ∀ i, (b i).den ≤ 2 ^ L ∧ (b i).num.natAbs ≤ 2 ^ L)
    (y : Fin n → ℝ) (hy : y ∈ robustLPRegion A b L) :
    ∃ x, matrixLPFeasible A b x := by
  let r : ℝ := (feasibilityInnerRadius L n : ℝ)
  let B : ℝ := ((2 ^ L : ℕ) : ℝ)
  have hr : 0 < r := by dsimp only [r]; exact_mod_cast feasibility_inner_radius_pos L n
  obtain ⟨x, hx⟩ := exists_rational_point_near y r hr
  obtain ⟨hyBox, hyRows⟩ := hy
  have hRadius : (n : ℝ) * B * r ≤ (feasibilityTolerance L : ℝ) := by
    dsimp only [B, r]
    exact_mod_cast feasibility_radius_controls_row L n
  have hrOne : r ≤ 1 := by dsimp only [r]; exact_mod_cast feasibility_inner_radius_le_one L n
  apply rational_feasible_of_small_violation A b L hm hn hA hb x
  · intro j
    have hAbs := real_point_abs_le_of_near y (fun j => (x j : ℝ)) ((feasibilityBoxRadius L : ℝ) + 1) r hyBox hx j
    have hBox : |(x j : ℝ)| ≤ (feasibilityBoxRadius L : ℝ) + 2 := by linarith
    exact_mod_cast hBox
  · intro i
    have hEntry (j : Fin n) : |(A i j : ℝ)| ≤ B := by
      dsimp only [B]
      exact_mod_cast rat_abs_le_of_numerator_le (A i j) (2 ^ L) (hA i j).2
    have hChange := (real_row_dot_change_le (A i) (fun j => (x j : ℝ)) y B r hEntry hx (Nat.cast_nonneg _)).trans hRadius
    rw [cast_dotProduct_real] at hChange
    have hRow : (b i : ℝ) ≤ 2 * (feasibilityTolerance L : ℝ) + ((A i ⬝ᵥ x : ℚ) : ℝ) :=
      by linarith [(abs_le.mp hChange).1, hyRows i]
    exact_mod_cast hRow

private theorem robust_box_around_feasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (L : ℕ)
    (hA : ∀ i j, (A i j).num.natAbs ≤ 2 ^ L)
    (x : Fin n → ℚ) (hx : matrixLPFeasible A b x) (hX : ∀ j, |x j| ≤ (feasibilityBoxRadius L : ℚ)) :
    ∀ y : Fin n → ℝ, (∀ j, |y j - (x j : ℝ)| ≤ (feasibilityInnerRadius L n : ℝ)) → y ∈ robustLPRegion A b L := by
  intro y hy
  let B : ℝ := ((2 ^ L : ℕ) : ℝ)
  let r : ℝ := (feasibilityInnerRadius L n : ℝ)
  have hrOne : r ≤ 1 := by dsimp only [r]; exact_mod_cast feasibility_inner_radius_le_one L n
  have hRadius : (n : ℝ) * B * r ≤ (feasibilityTolerance L : ℝ) := by dsimp only [B, r]; exact_mod_cast feasibility_radius_controls_row L n
  have hCenter (j : Fin n) : |(x j : ℝ)| ≤ (feasibilityBoxRadius L : ℝ) := by exact_mod_cast hX j
  refine ⟨fun j => ?_, fun i => ?_⟩
  · have hAbs := real_point_abs_le_of_near (fun j => (x j : ℝ)) y _ r hCenter hy j
    linarith
  · have hEntry (j : Fin n) : |(A i j : ℝ)| ≤ B := by
      dsimp only [B]
      exact_mod_cast rat_abs_le_of_numerator_le (A i j) (2 ^ L) (hA i j)
    have hChange := (real_row_dot_change_le (A i) y (fun j => (x j : ℝ)) B r hEntry hy (Nat.cast_nonneg _)).trans hRadius
    rw [cast_dotProduct_real] at hChange
    have hRow : (b i : ℝ) ≤ ((A i ⬝ᵥ x : ℚ) : ℝ) := by exact_mod_cast hx i
    linarith [(abs_le.mp hChange).1]

private theorem robust_listed_lp_region_has_box (lp : ListedRationalLP)
    (hr : ListedLPRectangular lp) (hb : ListedLPBounded lp) (hf : ∃ values, ListedLPFeasible lp values) :
    let L := (listedLPWord lp).length
    ∃ x : Fin lp.1.length → ℚ, ∀ y : Fin lp.1.length → ℝ,
      (∀ j, |y j - (x j : ℝ)| ≤ (feasibilityInnerRadius L lp.1.length : ℝ)) →
        y ∈ robustLPRegion (listedLPCoefficients lp hr) (listedLPRhs lp) L := by
  let L := (listedLPWord lp).length
  obtain ⟨x, hOpt, hDet⟩ := listed_lp_exists_determined_optimum lp hr hb hf
  have hRadius (j : Fin lp.1.length) : |x j| ≤ (feasibilityBoxRadius L : ℚ) :=
    rat_abs_le_of_numerator_le (x j) (feasibilityBoxRadius L) (listed_lp_determined_fraction_bounds lp hr x hDet j).2
  have hA := (listed_lp_entry_lengths_le_wire lp hr).1
  exact ⟨x, robust_box_around_feasible (listedLPCoefficients lp hr) (listedLPRhs lp) L
    (fun i j => (rat_parts_le_power_of_wire_length _ L (hA i j)).2) x
    ((listed_lp_feasible_of_fn_iff lp hr x).mp hOpt.1) hRadius⟩

/-- Exact feasibility reduces to the relaxed real region. Feasible instances
have a rational center and an explicit positive box radius. -/
private theorem bounded_listed_lp_feasible_iff_robust_nonempty (lp : ListedRationalLP)
    (hr : ListedLPRectangular lp) (hb : ListedLPBounded lp) :
    (∃ values, ListedLPFeasible lp values) ↔
      (robustLPRegion (listedLPCoefficients lp hr) (listedLPRhs lp) (listedLPWord lp).length).Nonempty := by
  let L := (listedLPWord lp).length
  constructor
  · intro hf
    obtain ⟨x, hBox⟩ := robust_listed_lp_region_has_box lp hr hb hf
    refine ⟨fun j => (x j : ℝ), hBox _ (fun j => ?_)⟩
    rw [sub_self, abs_zero]
    exact_mod_cast (feasibility_inner_radius_pos L lp.1.length).le
  · rintro ⟨y, hy⟩
    obtain ⟨hn, hm⟩ := listed_lp_dimensions_le_wire lp
    obtain ⟨hA, hB⟩ := listed_lp_entry_lengths_le_wire lp hr
    obtain ⟨x, hx⟩ := rational_feasible_of_robust_point (listedLPCoefficients lp hr) (listedLPRhs lp) L hm hn
      (fun i j => rat_parts_le_power_of_wire_length _ _ (hA i j))
      (fun i => rat_parts_le_power_of_wire_length _ _ (hB i)) y hy
    exact ⟨List.ofFn x, (listed_lp_feasible_of_fn_iff lp hr x).mpr hx⟩

/-- A Euclidean ball of the same radius fits inside the verified coordinate box. -/
private theorem robust_listed_lp_region_has_ball (lp : ListedRationalLP)
    (hr : ListedLPRectangular lp) (hb : ListedLPBounded lp) (hf : ∃ values, ListedLPFeasible lp values) :
    let L := (listedLPWord lp).length
    let r : ℝ := (feasibilityInnerRadius L lp.1.length : ℝ)
    ∃ x : Fin lp.1.length → ℚ, ∀ y : Fin lp.1.length → ℝ,
      (∑ j, (y j - (x j : ℝ)) ^ 2) ≤ r ^ 2 →
        y ∈ robustLPRegion (listedLPCoefficients lp hr) (listedLPRhs lp) L := by
  let L := (listedLPWord lp).length
  let r : ℝ := (feasibilityInnerRadius L lp.1.length : ℝ)
  have hr0 : 0 ≤ r := by dsimp only [r]; exact_mod_cast (feasibility_inner_radius_pos L lp.1.length).le
  obtain ⟨x, hBox⟩ := robust_listed_lp_region_has_box lp hr hb hf
  refine ⟨x, fun y hy => hBox y (fun j => ?_)⟩
  have h : (y j - (x j : ℝ)) ^ 2 ≤ r ^ 2 :=
    (single_le_sum (f := fun i => (y i - (x i : ℝ)) ^ 2) (fun i _ => sq_nonneg _) (mem_univ j)).trans hy
  by_contra! hAbs
  have hPow := pow_lt_pow_left₀ (show r < |y j - (x j : ℝ)| from hAbs) hr0 (by decide : 2 ≠ 0)
  rw [sq_abs] at hPow
  exact hPow.not_ge h

private theorem robust_lp_region_norm_sq_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (L : ℕ) (y : Fin n → ℝ) (hy : y ∈ robustLPRegion A b L) :
    (∑ j, (y j) ^ 2) ≤ (n : ℝ) * ((feasibilityBoxRadius L : ℝ) + 1) ^ 2 := by
  have hCoord (j : Fin n) : (y j) ^ 2 ≤ ((feasibilityBoxRadius L : ℝ) + 1) ^ 2 := by
    rw [← sq_abs (y j)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hy.1 j) 2
  exact (sum_le_sum (fun j _ => hCoord j)).trans_eq (by simp)

private theorem real_row_dot_single {n : ℕ} (j : Fin n) (c : ℚ) (x : Fin n → ℝ) :
    realRowDot (Pi.single j c) x = (c : ℝ) * x j := by
  have h : (fun k => (((Pi.single j c : Fin n → ℚ) k : ℚ) : ℝ)) = Pi.single j (c : ℝ) := by
    funext k
    by_cases hk : k = j <;> simp [hk]
  rw [realRowDot, h, single_dotProduct]

private theorem real_row_dot_negated {n : ℕ} (a : Fin n → ℚ) (x : Fin n → ℝ) :
    realRowDot (-a) x = -realRowDot a x := by
  have h : (fun j => ((-a) j : ℝ)) = -(fun j => (a j : ℝ)) := by
    funext j
    simp only [Pi.neg_apply, Rat.cast_neg]
  rw [realRowDot, h, neg_dotProduct, realRowDot]

/-- A query outside the relaxed region either exposes an impossible constant
row or supplies a nonzero rational normal for a strict separating cut. -/
private theorem robust_lp_separating_row {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (L : ℕ) (x : Fin n → ℝ) (hx : x ∉ robustLPRegion A b L) :
    (robustLPRegion A b L = ∅) ∨
      ∃ a : Fin n → ℚ, a ≠ 0 ∧ ∀ y ∈ robustLPRegion A b L, realRowDot a y < realRowDot a x := by
  classical
  by_cases hBox : ∀ j, |x j| ≤ (feasibilityBoxRadius L : ℝ) + 1
  · have hBad : ¬ ∀ i, (b i : ℝ) ≤ (feasibilityTolerance L : ℝ) + realRowDot (A i) x :=
      fun h => hx ⟨hBox, h⟩
    simp only [not_forall, not_le] at hBad
    obtain ⟨i, hi⟩ := hBad
    by_cases hZero : A i = 0
    · left
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hRow := hy.2 i
      simp only [hZero, realRowDot, Pi.zero_apply, Rat.cast_zero,
        show (fun _ : Fin n => (0 : ℝ)) = 0 from rfl, zero_dotProduct, add_zero] at hi hRow
      exact hi.not_ge hRow
    · right
      refine ⟨-A i, neg_ne_zero.mpr hZero, fun y hy => ?_⟩
      rw [real_row_dot_negated, real_row_dot_negated]
      linarith [hy.2 i]
  · simp only [not_forall, not_le] at hBox
    obtain ⟨j, hj⟩ := hBox
    have hSingle (c : ℚ) (hc : c ≠ 0) : (Pi.single j c : Fin n → ℚ) ≠ 0 := by
      intro he
      exact hc (by simpa only [Pi.single_eq_same, Pi.zero_apply] using congrFun he j)
    right
    by_cases hSign : 0 ≤ x j
    · refine ⟨Pi.single j 1, hSingle 1 one_ne_zero, fun y hy => ?_⟩
      rw [abs_of_nonneg hSign] at hj
      simp only [real_row_dot_single, Rat.cast_one, one_mul]
      exact ((le_abs_self (y j)).trans (hy.1 j)).trans_lt hj
    · refine ⟨Pi.single j (-1), hSingle (-1) (by norm_num), fun y hy => ?_⟩
      rw [abs_of_neg (lt_of_not_ge hSign)] at hj
      simp only [real_row_dot_single, Rat.cast_neg, Rat.cast_one, neg_one_mul]
      exact ((neg_le_abs (y j)).trans (hy.1 j)).trans_lt hj

end BoundedWeights.ExactLP
