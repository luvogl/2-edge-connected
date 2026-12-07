module

public import Solution.Optimization.ExactLP.Slack.EllipsoidIterationParameters
public import Solution.Optimization.ExactLP.Slack.RationalEllipsoidFeasibility
import all Solution.Optimization.ExactLP.Machines.BinaryArithmetic
import all Solution.Optimization.ExactLP.Slack.BoxedLPHeader
import all Solution.Optimization.ExactLP.Slack.EllipsoidIterationParameters
import all Solution.Optimization.ExactLP.Slack.RationalEllipsoidFeasibility
import Solution.Optimization.ExactLP.Imports

/-! # Fixed-width representation of the rational ellipsoid state -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open scoped Matrix

private def OnEllipsoidGrid (k : ℕ) (q : ℚ) : Prop :=
  ∃ z : ℤ, q = (z : ℚ) / dyadicGrid k

private theorem integer_on_ellipsoid_grid (k : ℕ) (z : ℤ) : OnEllipsoidGrid k (z : ℚ) := by
  refine ⟨z * (2 : ℤ) ^ k, ?_⟩
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, dyadicGrid]
  exact (mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0))).symm

private theorem OnEllipsoidGrid.add {k : ℕ} {u v : ℚ}
    (hu : OnEllipsoidGrid k u) (hv : OnEllipsoidGrid k v) : OnEllipsoidGrid k (u + v) := by
  obtain ⟨a, rfl⟩ := hu
  obtain ⟨b, rfl⟩ := hv
  exact ⟨a + b, by rw [← add_div, Int.cast_add]⟩

private theorem OnEllipsoidGrid.neg {k : ℕ} {u : ℚ}
    (hu : OnEllipsoidGrid k u) : OnEllipsoidGrid k (-u) := by
  obtain ⟨a, rfl⟩ := hu
  exact ⟨-a, by rw [Int.cast_neg, neg_div]⟩

private theorem dyadic_sqrt_quotient_on_grid (k : ℕ) (u v : ℚ) :
    OnEllipsoidGrid k (dyadicSqrtQuotient k u v) := by
  let s := Nat.sqrt (⌊dyadicGrid k ^ 2 * (u ^ 2 / v)⌋ : ℤ).toNat
  have h : OnEllipsoidGrid k (dyadicSqrtFloor k (u ^ 2 / v)) :=
    ⟨(s : ℤ), by
      change (s : ℚ) / dyadicGrid k = ((s : ℤ) : ℚ) / dyadicGrid k
      rw [Int.cast_natCast]⟩
  unfold dyadicSqrtQuotient
  by_cases hu : u < 0
  · rw [ite_eq_left hu]
    exact h.neg
  · rw [ite_eq_right hu]
    exact h

private theorem dyadic_cut_center_on_grid {n : ℕ} (k : ℕ) (c : Fin n → ℚ)
    (Q : Matrix (Fin n) (Fin n) ℚ) (g : Fin n → ℚ) (hc : ∀ i, OnEllipsoidGrid k (c i)) :
    ∀ i, OnEllipsoidGrid k (dyadicCutCenter k c Q g i) := by
  intro i
  simp only [dyadicCutCenter, sub_eq_add_neg]
  exact (hc i).add (dyadic_sqrt_quotient_on_grid k _ _).neg

private theorem dyadic_rounded_cut_shape_on_grid {n : ℕ} (k : ℕ) (η : ℚ)
    (Q : Matrix (Fin n) (Fin n) ℚ) (g : Fin n → ℚ) :
    ∀ i j, OnEllipsoidGrid k (dyadicRoundedCutShape k η Q g i j) := by
  intro i j
  unfold dyadicRoundedCutShape outwardRoundedShape
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  apply OnEllipsoidGrid.add
  · exact ⟨_, rfl⟩
  · by_cases hij : i = j
    · simp only [Matrix.one_apply, hij, ite_true, mul_one]
      exact ⟨(n : ℤ), by rw [Int.cast_natCast, div_eq_mul_inv]⟩
    · simp only [Matrix.one_apply, hij, ite_false, mul_zero]
      exact ⟨0, by simp⟩

private theorem ellipsoid_grid_integer_abs_bound (k p : ℕ) (q : ℚ) (h : OnEllipsoidGrid k q)
    (hq : |q| ≤ (2 : ℚ) ^ p) :
    ∃ z : ℤ, q = (z : ℚ) / dyadicGrid k ∧ z.natAbs ≤ 2 ^ (p + k) := by
  obtain ⟨z, rfl⟩ := h
  refine ⟨z, rfl, ?_⟩
  rw [abs_div, abs_of_pos (dyadic_grid_pos k)] at hq
  have hz := (div_le_iff₀ (dyadic_grid_pos k)).mp hq
  rw [dyadicGrid, ← pow_add, ← Int.cast_abs, ← Int.natCast_natAbs] at hz
  exact_mod_cast hz

private theorem unit_direction_dot_one {n : ℕ} (i : Fin n) :
    (Pi.single i (1 : ℝ) : Fin n → ℝ) ⬝ᵥ Pi.single i 1 = 1 := by
  simp only [single_dotProduct, Pi.single_eq_same, one_mul]

private theorem unit_direction_quadratic {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (Pi.single i (1 : ℝ) : Fin n → ℝ) ⬝ᵥ (Q *ᵥ Pi.single i 1) = Q i i := by
  simp only [Matrix.mulVec_single_one, single_dotProduct, Matrix.col_apply, one_mul]

private theorem shape_mulVec_coordinate_sq_le {n outer step : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : EllipsoidShapeBounds Q outer step) (v : Fin n → ℝ) (i : Fin n) :
    ((Q *ᵥ v) i) ^ 2 ≤ Q i i * (v ⬝ᵥ (Q *ᵥ v)) := by
  let e : Fin n → ℝ := Pi.single i 1
  obtain ⟨B, _, hB⟩ := shape_factor_of_uniform_lower_bound Q hQ.symmetric _
    (inverse_dyadic_pos _) hQ.lower
  have hEntry : (Bᵀ *ᵥ e) ⬝ᵥ (Bᵀ *ᵥ v) = (Q *ᵥ v) i := by
    calc
      _ = e ⬝ᵥ (B *ᵥ (Bᵀ *ᵥ v)) := by rw [Matrix.dotProduct_mulVec e B, Matrix.mulVec_transpose]
      _ = _ := by
        rw [Matrix.mulVec_mulVec, ← ellipsoidShape, hB]
        simp only [e, single_dotProduct, one_mul]
  have hDiag : (Bᵀ *ᵥ e) ⬝ᵥ (Bᵀ *ᵥ e) = Q i i := by
    rw [← ellipsoid_shape_quadratic, hB]
    exact unit_direction_quadratic Q i
  have hV : (Bᵀ *ᵥ v) ⬝ᵥ (Bᵀ *ᵥ v) = v ⬝ᵥ (Q *ᵥ v) := by
    rw [← ellipsoid_shape_quadratic, hB]
  simpa only [hEntry, hDiag, hV] using dotProduct_cauchy_sq (Bᵀ *ᵥ e) (Bᵀ *ᵥ v)

private theorem EllipsoidShapeBounds.diagonal_nonneg {n outer step : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : EllipsoidShapeBounds Q outer step) (i : Fin n) : 0 ≤ Q i i := by
  simpa only [unit_direction_quadratic] using hQ.quadratic_nonneg (Pi.single i 1)

private theorem EllipsoidShapeBounds.diagonal_le {n outer step : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : EllipsoidShapeBounds Q outer step) (i : Fin n) :
    Q i i ≤ ellipsoidShapeUpper outer step := by
  simpa only [unit_direction_quadratic, unit_direction_dot_one, mul_one] using hQ.upper (Pi.single i 1)

private theorem EllipsoidShapeBounds.entry_abs_le {n outer step : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : EllipsoidShapeBounds Q outer step) (i j : Fin n) :
    |Q i j| ≤ ellipsoidShapeUpper outer step := by
  apply abs_le_of_sq_le_sq _ (by unfold ellipsoidShapeUpper; positivity)
  calc
    (Q i j) ^ 2 ≤ Q i i * Q j j := by
      simpa only [Matrix.mulVec_single_one Q j, Matrix.col_apply, single_dotProduct, one_mul] using
        shape_mulVec_coordinate_sq_le Q hQ (Pi.single j 1) i
    _ ≤ ellipsoidShapeUpper outer step ^ 2 := by
      rw [pow_two]
      exact mul_le_mul (hQ.diagonal_le i) (hQ.diagonal_le j) (hQ.diagonal_nonneg j)
        (by unfold ellipsoidShapeUpper; positivity)

private theorem dyadic_cut_center_displacement_le {n outer step : ℕ} (k : ℕ)
    (c : Fin n → ℚ) (Q : Matrix (Fin n) (Fin n) ℚ) (g : Fin n → ℚ) (hg : g ≠ 0)
    (hQ : EllipsoidShapeBounds (Q.map (Rat.cast : ℚ → ℝ)) outer step) (i : Fin n) :
    |dyadicCutCenter k c Q g i - c i| ≤ 2 * (2 : ℚ) ^ (outer + step) := by
  let Qr := Q.map (Rat.cast : ℚ → ℝ)
  let gr := fun j => (g j : ℝ)
  let v := Q *ᵥ g
  let lam := g ⬝ᵥ v
  let a := v i / ((n : ℚ) + 1)
  let R : ℝ := (2 : ℝ) ^ (outer + step)
  have hgR : gr ≠ 0 := by
    intro h
    apply hg
    funext j
    have hj : (g j : ℝ) = 0 := congrFun h j
    exact_mod_cast hj
  have hNormPos : 0 < gr ⬝ᵥ gr := by
    apply lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    exact fun h => hgR (dotProduct_self_eq_zero.mp h.symm)
  have hlamCast : (lam : ℝ) = gr ⬝ᵥ (Qr *ᵥ gr) := rational_dot_mulVec_cast Q g
  have hlam : 0 < (lam : ℝ) := by
    rw [hlamCast]
    exact (mul_pos (inverse_dyadic_pos _) hNormPos).trans_le (hQ.lower gr)
  have hlamQ : 0 < lam := by exact_mod_cast hlam
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hUpper : ellipsoidShapeUpper outer step = R ^ 2 := by
    dsimp only [ellipsoidShapeUpper, R]
    rw [Nat.mul_comm 2, pow_mul]
  have hV : (v i : ℝ) = (Qr *ᵥ gr) i := RingHom.map_mulVec (Rat.castHom ℝ) Q g i
  have hSq : (v i : ℝ) ^ 2 ≤ R ^ 2 * (lam : ℝ) := by
    rw [hV, hlamCast]
    exact (shape_mulVec_coordinate_sq_le Qr hQ gr i).trans
      (mul_le_mul_of_nonneg_right ((hQ.diagonal_le i).trans_eq hUpper) (hQ.quadratic_nonneg gr))
  have hSqrt := Real.sqrt_pos.mpr hlam
  have hVBound : |(v i : ℝ)| ≤ R * Real.sqrt (lam : ℝ) := by
    apply abs_le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans hR) hSqrt.le)
    rw [mul_pow, Real.sq_sqrt hlam.le]
    exact hSq
  have hA : |(a : ℝ)| ≤ |(v i : ℝ)| := by
    dsimp only [a]
    rw [Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, abs_div,
      abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity)]
    exact div_le_self (abs_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hExact : |(a : ℝ) / Real.sqrt (lam : ℝ)| ≤ R := by
    rw [abs_div, abs_of_pos hSqrt, div_le_iff₀ hSqrt]
    exact hA.trans hVBound
  have hErr := dyadic_sqrt_quotient_error k a lam hlamQ
  have hE : ((dyadicGrid k : ℚ) : ℝ)⁻¹ ≤ 1 := by
    rw [dyadic_grid_inv_cast]
    have h := inverse_dyadic_antitone (Nat.zero_le k)
    simpa only [inverseDyadic, pow_zero, inv_one] using h
  have hRounded : |(dyadicSqrtQuotient k a lam : ℝ)| ≤ 2 * R := by
    calc
      _ = |((dyadicSqrtQuotient k a lam : ℝ) - (a : ℝ) / Real.sqrt (lam : ℝ)) +
          (a : ℝ) / Real.sqrt (lam : ℝ)| := by rw [sub_add_cancel]
      _ ≤ |(dyadicSqrtQuotient k a lam : ℝ) - (a : ℝ) / Real.sqrt (lam : ℝ)| +
          |(a : ℝ) / Real.sqrt (lam : ℝ)| := abs_add_le _ _
      _ ≤ 1 + R := add_le_add (hErr.trans hE) hExact
      _ ≤ 2 * R := by linarith
  have hCenter : dyadicCutCenter k c Q g i - c i = -dyadicSqrtQuotient k a lam := by
    change c i - dyadicSqrtQuotient k a lam - c i = _
    ring
  rw [hCenter, abs_neg]
  dsimp only [R] at hRounded
  exact_mod_cast hRounded

private structure EllipsoidWireBounds {n : ℕ} (s : RationalEllipsoidState n) (outer step grid : ℕ) : Prop where
  shape : EllipsoidShapeBounds s.realShape outer step
  center_abs_le : ∀ i, |s.center i| ≤ (2 : ℚ) ^ (outer + step + 1)
  center_on_grid : ∀ i, OnEllipsoidGrid grid (s.center i)
  shape_on_grid : ∀ i j, OnEllipsoidGrid grid (s.shape i j)

private theorem EllipsoidWireBounds.unchanged_succ {n outer step grid : ℕ} {s t : RationalEllipsoidState n}
    (h : EllipsoidWireBounds s outer step grid) (hc : t.center = s.center) (hQ : t.shape = s.shape) :
    EllipsoidWireBounds t outer (step + 1) grid := by
  have hQr : t.realShape = s.realShape := congrArg (fun Q => Q.map (Rat.cast : ℚ → ℝ)) hQ
  constructor
  · rw [hQr]
    refine ⟨h.shape.symmetric, ?_, ?_⟩
    · intro x
      have hLo : ellipsoidShapeLower (step + 1) ≤ ellipsoidShapeLower step :=
        inverse_dyadic_antitone (by omega)
      exact (mul_le_mul_of_nonneg_right hLo (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).trans (h.shape.lower x)
    · intro x
      have hHi : ellipsoidShapeUpper outer step ≤ ellipsoidShapeUpper outer (step + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      exact (h.shape.upper x).trans
        (mul_le_mul_of_nonneg_right hHi (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
  · rw [hc]
    exact fun i => (h.center_abs_le i).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · rw [hc]
    exact h.center_on_grid
  · rw [hQ]
    exact h.shape_on_grid

private theorem EllipsoidWireBounds.cut_succ {n outer step steps : ℕ} {s : RationalEllipsoidState n}
    (h : EllipsoidWireBounds s outer step (ellipsoidGridExponent n steps))
    (hn : 2 ≤ n) (hj : step ≤ steps) (g : Fin n → ℚ) (hg : g ≠ 0) :
    let grid := ellipsoidGridExponent n steps
    EllipsoidWireBounds
      (⟨dyadicCutCenter grid s.center s.shape g,
        dyadicRoundedCutShape grid (ellipsoidInflation n) s.shape g, none⟩ : RationalEllipsoidState n)
      outer (step + 1) grid := by
  let grid := ellipsoidGridExponent n steps
  have hShape := (fixed_grid_cut_correct hn outer steps step hj s.center s.shape g hg h.shape).1
  refine ⟨hShape, ?_, dyadic_cut_center_on_grid grid _ _ _ h.center_on_grid,
    dyadic_rounded_cut_shape_on_grid grid _ _ _⟩
  intro i
  change |dyadicCutCenter grid s.center s.shape g i| ≤ (2 : ℚ) ^ (outer + (step + 1) + 1)
  let R : ℚ := (2 : ℚ) ^ (outer + step)
  have hR : (2 : ℚ) ^ (outer + step + 1) = 2 * R := pow_succ' _ _
  calc
    _ = |(dyadicCutCenter grid s.center s.shape g i - s.center i) + s.center i| := by
      rw [sub_add_cancel]
    _ ≤ |dyadicCutCenter grid s.center s.shape g i - s.center i| + |s.center i| := abs_add_le _ _
    _ ≤ 2 * R + (2 : ℚ) ^ (outer + step + 1) :=
      add_le_add (dyadic_cut_center_displacement_le grid s.center s.shape g hg h.shape i) (h.center_abs_le i)
    _ = _ := by
      rw [show outer + (step + 1) + 1 = outer + step + 1 + 1 by omega, pow_succ' _ (outer + step + 1), hR]
      ring

/-- Every completed state has the same denominator grid and exponential
magnitude bounds with linear exponents in the cut count and start radius. -/
private theorem rational_ellipsoid_run_wire_bounds {m n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (L steps j : ℕ) (hj : j ≤ steps) :
    EllipsoidWireBounds (rationalEllipsoidRun A b L steps j)
      (lpEllipsoidOuterExponent L n) j (ellipsoidGridExponent n steps) := by
  let outer := lpEllipsoidOuterExponent L n
  let grid := ellipsoidGridExponent n steps
  induction j with
  | zero =>
    refine ⟨initial_rational_ellipsoid_shape_bounds L n, ?_, ?_, ?_⟩
    · intro i
      change |(0 : ℚ)| ≤ 2 ^ (outer + 0 + 1)
      rw [abs_zero]
      positivity
    · intro i
      exact integer_on_ellipsoid_grid grid 0
    · intro i j
      change OnEllipsoidGrid grid (initialLPEllipsoidShape (K := ℚ) L n i j)
      by_cases hij : i = j
      · have hDiag : initialLPEllipsoidShape (K := ℚ) L n i j = (((2 : ℤ) ^ outer) ^ 2 : ℤ) := by
          simp [initialLPEllipsoidShape, outer, hij]
        rw [hDiag]
        exact integer_on_ellipsoid_grid grid _
      · have hOff : initialLPEllipsoidShape (K := ℚ) L n i j = 0 := by
          simp [initialLPEllipsoidShape, hij]
        rw [hOff]
        exact integer_on_ellipsoid_grid grid 0
  | succ j ih =>
    let s := rationalEllipsoidRun A b L steps j
    have hPrev : EllipsoidWireBounds s outer j grid := ih (Nat.le_of_succ_le hj)
    rw [rationalEllipsoidRun]
    change EllipsoidWireBounds (rationalEllipsoidStep A b L steps s) outer (j + 1) grid
    unfold rationalEllipsoidStep
    cases hAnswer : s.answer with
    | some a => exact hPrev.unchanged_succ rfl rfl
    | none =>
      cases hQuery : rationalLPRegionQuery A b L s.center with
      | inside => exact hPrev.unchanged_succ rfl rfl
      | empty => exact hPrev.unchanged_succ rfl rfl
      | cut g =>
        have hCut := rational_lp_region_query_correct A b L s.center
        dsimp only at hCut
        rw [hQuery] at hCut
        exact hPrev.cut_succ hn (Nat.le_of_succ_le hj) g hCut.1

private def scaledEllipsoidInteger (k : ℕ) (q : ℚ) : ℤ := ⌊dyadicGrid k * q⌋

private theorem scaled_ellipsoid_integer_eq {k : ℕ} {q : ℚ} {z : ℤ}
    (h : q = (z : ℚ) / dyadicGrid k) : scaledEllipsoidInteger k q = z := by
  rw [scaledEllipsoidInteger, h, mul_comm, div_mul_cancel₀ _ (dyadic_grid_pos k).ne', Int.floor_intCast]

private theorem scaled_ellipsoid_integer_decodes (k : ℕ) (q : ℚ) (h : OnEllipsoidGrid k q) :
    (scaledEllipsoidInteger k q : ℚ) / dyadicGrid k = q := by
  obtain ⟨z, hz⟩ := h
  rw [scaled_ellipsoid_integer_eq hz, ← hz]

private theorem scaled_ellipsoid_integer_size_le (k p width : ℕ) (q : ℚ) (h : OnEllipsoidGrid k q)
    (hq : |q| ≤ (2 : ℚ) ^ p) (hWidth : p + k < width) :
    (scaledEllipsoidInteger k q).natAbs.size ≤ width := by
  obtain ⟨z, hz, hBound⟩ := ellipsoid_grid_integer_abs_bound k p q h hq
  rw [scaled_ellipsoid_integer_eq hz, Nat.size_le]
  exact hBound.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) hWidth)

private def ellipsoidSlotWidth (grid outer steps : ℕ) : ℕ := grid + 2 * (outer + steps) + 2

private def ellipsoidFixedIntWord (width : ℕ) (z : ℤ) : Word :=
  decide (z < 0) :: (Computability.encodeNat z.natAbs ++ List.replicate (width - z.natAbs.size) false)

private def decodeEllipsoidFixedInt : Word → ℤ := signedBinaryWordValue

private theorem ellipsoid_fixed_int_word_length (width : ℕ) (z : ℤ) (hz : z.natAbs.size ≤ width) :
    (ellipsoidFixedIntWord width z).length = width + 1 := by
  simp only [ellipsoidFixedIntWord, List.length_cons, List.length_append, encode_nat_length,
    List.length_replicate, Nat.add_sub_of_le hz]

private theorem decode_ellipsoid_fixed_int_word (width : ℕ) (z : ℤ) :
    decodeEllipsoidFixedInt (ellipsoidFixedIntWord width z) = z := by
  simp only [decodeEllipsoidFixedInt, signedBinaryWordValue, ellipsoidFixedIntWord, binary_word_value_padding,
    binary_word_value_encode, decide_eq_true_eq]
  by_cases hz : z < 0
  · rw [ite_eq_left hz, Int.ofNat_natAbs_of_nonpos hz.le, neg_neg]
  · rw [ite_eq_right hz, Int.ofNat_natAbs_of_nonneg (le_of_not_gt hz)]

private theorem ellipsoid_cell_roundtrip (grid width : ℕ) (q : ℚ) (hq : OnEllipsoidGrid grid q) :
    (decodeEllipsoidFixedInt (ellipsoidFixedIntWord width (scaledEllipsoidInteger grid q)) : ℚ) /
      dyadicGrid grid = q := by
  rw [decode_ellipsoid_fixed_int_word]
  exact scaled_ellipsoid_integer_decodes grid q hq

private def rationalEllipsoidStateWord {n : ℕ} (grid width : ℕ) (s : RationalEllipsoidState n) : Word :=
  let cell := fun q => ellipsoidFixedIntWord width (scaledEllipsoidInteger grid q)
  [s.answer.isSome, s.answer.getD false] ++
    (List.finRange n).flatMap (fun i => cell (s.center i)) ++
    (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j => cell (s.shape i j)))

private theorem ellipsoid_wire_center_slot_fits {n outer step grid : ℕ} {s : RationalEllipsoidState n}
    (h : EllipsoidWireBounds s outer step grid) {steps : ℕ} (hj : step ≤ steps) (i : Fin n) :
    (scaledEllipsoidInteger grid (s.center i)).natAbs.size ≤ ellipsoidSlotWidth grid outer steps :=
  scaled_ellipsoid_integer_size_le grid (outer + step + 1) _ _
    (h.center_on_grid i) (h.center_abs_le i) (by unfold ellipsoidSlotWidth; omega)

private theorem ellipsoid_wire_shape_slot_fits {n outer step grid : ℕ} {s : RationalEllipsoidState n}
    (h : EllipsoidWireBounds s outer step grid) {steps : ℕ} (hj : step ≤ steps) (i j : Fin n) :
    (scaledEllipsoidInteger grid (s.shape i j)).natAbs.size ≤ ellipsoidSlotWidth grid outer steps := by
  have hEntry := h.shape.entry_abs_le i j
  change |(s.shape i j : ℝ)| ≤ (2 : ℝ) ^ (2 * (outer + step)) at hEntry
  exact scaled_ellipsoid_integer_size_le grid (2 * (outer + step)) _ _
    (h.shape_on_grid i j) (by exact_mod_cast hEntry) (by unfold ellipsoidSlotWidth; omega)

/-- The wire size is identical at each iteration, including terminal
states that are retained by the fold. -/
private theorem ellipsoid_state_word_length {n outer step grid : ℕ} {s : RationalEllipsoidState n}
    (h : EllipsoidWireBounds s outer step grid) {steps : ℕ} (hj : step ≤ steps) :
    (rationalEllipsoidStateWord grid (ellipsoidSlotWidth grid outer steps) s).length =
      2 + (n + n * n) * (ellipsoidSlotWidth grid outer steps + 1) := by
  let width := ellipsoidSlotWidth grid outer steps
  let cell := fun q => ellipsoidFixedIntWord width (scaledEllipsoidInteger grid q)
  have hCenter : ((List.finRange n).flatMap (fun i => cell (s.center i))).length = n * (width + 1) := by
    rw [flat_map_constant_length _ _ (width + 1), List.length_finRange]
    intro i _
    exact ellipsoid_fixed_int_word_length _ _ (ellipsoid_wire_center_slot_fits h hj i)
  have hRow (i : Fin n) : ((List.finRange n).flatMap (fun j => cell (s.shape i j))).length = n * (width + 1) := by
    rw [flat_map_constant_length _ _ (width + 1), List.length_finRange]
    intro j _
    exact ellipsoid_fixed_int_word_length _ _ (ellipsoid_wire_shape_slot_fits h hj i j)
  have hShape :
      ((List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j => cell (s.shape i j)))).length =
        n * (n * (width + 1)) := by
    rw [flat_map_constant_length _ _ (n * (width + 1)), List.length_finRange]
    exact fun i _ => hRow i
  change ([s.answer.isSome, s.answer.getD false] ++
    (List.finRange n).flatMap (fun i => cell (s.center i)) ++
    (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j => cell (s.shape i j)))).length = _
  rw [List.length_append, List.length_append, hCenter, hShape]
  change 2 + n * (width + 1) + n * (n * (width + 1)) = 2 + (n + n * n) * (width + 1)
  ring

/-- A machine implementing one encoded update can use the existing
width-preserving word fold to carry the state through the full cut budget. -/
private theorem ellipsoid_state_word_fold_computes {n : ℕ} (outer steps grid : ℕ)
    (run : ℕ → RationalEllipsoidState n) (hBounds : ∀ j ≤ steps, EllipsoidWireBounds (run j) outer j grid)
    (update : PolyMachine) (parameters : Word) :
    let wire := fun j => rationalEllipsoidStateWord grid (ellipsoidSlotWidth grid outer steps) (run j)
    (∀ j < steps, update.computes (slackContextWord (wire j) parameters) (wire (j + 1))) →
    (wordFoldMachine update).computes (slackContextWord (wire 0) (wordBatch (List.replicate steps parameters)))
      (wire steps) := by
  let width := ellipsoidSlotWidth grid outer steps
  let wire := fun j => rationalEllipsoidStateWord grid width (run j)
  dsimp only
  change (∀ j < steps, update.computes (slackContextWord (wire j) parameters) (wire (j + 1))) → _
  intro hUpdate
  have hWidth (j : ℕ) (hj : j ≤ steps) : (wire j).length = 2 + (n + n * n) * (width + 1) :=
    ellipsoid_state_word_length (hBounds j hj) hj
  have hTrace (fuel j : ℕ) (hj : j + fuel ≤ steps) :
      WidthPreservingWordFold update (wire j) (List.replicate fuel parameters) (wire (j + fuel)) := by
    induction fuel generalizing j with
    | zero => exact .nil _
    | succ fuel ih =>
      rw [List.replicate_succ, show j + (fuel + 1) = j + 1 + fuel by omega]
      have hj' : j < steps := by omega
      apply WordFoldTrace.cons (hUpdate j hj')
      · rw [hWidth j hj'.le, hWidth (j + 1) hj']
      · exact ih (j + 1) (by omega)
  have hAll := hTrace steps 0 (by omega)
  rw [Nat.zero_add] at hAll
  exact word_fold_machine_computes update _ _ _ hAll

private theorem ellipsoid_word_fold_computes {m n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (L steps : ℕ)
    (update : PolyMachine) (parameters : Word) :
    let outer := lpEllipsoidOuterExponent L n
    let grid := ellipsoidGridExponent n steps
    let wire := fun j => rationalEllipsoidStateWord grid (ellipsoidSlotWidth grid outer steps)
      (rationalEllipsoidRun A b L steps j)
    (∀ j < steps, update.computes (slackContextWord (wire j) parameters) (wire (j + 1))) →
    (wordFoldMachine update).computes (slackContextWord (wire 0) (wordBatch (List.replicate steps parameters)))
      (wire steps) :=
  ellipsoid_state_word_fold_computes _ _ _ _ (fun j hj => rational_ellipsoid_run_wire_bounds hn A b L steps j hj)
    update parameters

private theorem listed_lp_dimension_le_wire (lp : ListedRationalLP) :
    lp.1.length ≤ (listedLPWord lp).length := by
  have h := rational_list_encoding_length lp.1
  simp only [listedLPWord, List.length_append]
  omega

private theorem ellipsoid_slot_width_polynomially_bounded :
    ∃ bound : Polynomial ℕ, ∀ lp : ListedRationalLP,
      let L := (listedLPWord lp).length
      let n := lp.1.length
      let steps := lpEllipsoidCutCount L n
      ellipsoidSlotWidth (ellipsoidGridExponent n steps) (lpEllipsoidOuterExponent L n) steps ≤ bound.eval L := by
  obtain ⟨cut, hCut⟩ := lp_ellipsoid_cut_count_polynomially_bounded
  obtain ⟨grid, hGrid⟩ := lp_ellipsoid_grid_exponent_polynomially_bounded
  let X : Polynomial ℕ := Polynomial.X
  let outer := Polynomial.C 2 * X ^ 3 + Polynomial.C 6 * X ^ 2 + X + 1
  refine ⟨grid + Polynomial.C 2 * (outer + cut) + Polynomial.C 2, fun lp => ?_⟩
  dsimp only
  simp only [ellipsoidSlotWidth, lpEllipsoidOuterExponent, listedLPPrecision, outer, X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one]
  have hDim := listed_lp_dimension_le_wire lp
  have hC := hCut lp
  have hG := hGrid lp
  omega

private theorem ellipsoid_loop_state_word_polynomially_bounded :
    ∃ bound : Polynomial ℕ, ∀ (lp : ListedRationalLP) (hr : ListedLPRectangular lp),
      2 ≤ lp.1.length → ∀ j : ℕ,
      let L := (listedLPWord lp).length
      let n := lp.1.length
      let steps := lpEllipsoidCutCount L n
      j ≤ steps →
      let s := rationalEllipsoidRun (listedLPCoefficients lp hr) (listedLPRhs lp) L steps j
      (rationalEllipsoidStateWord (ellipsoidGridExponent n steps)
        (ellipsoidSlotWidth (ellipsoidGridExponent n steps) (lpEllipsoidOuterExponent L n) steps) s).length ≤
        bound.eval L := by
  obtain ⟨B, hB⟩ := ellipsoid_slot_width_polynomially_bounded
  let X : Polynomial ℕ := Polynomial.X
  refine ⟨Polynomial.C 2 + (X + X * X) * (B + 1), fun lp hr hn j hj => ?_⟩
  let L := (listedLPWord lp).length
  let n := lp.1.length
  let steps := lpEllipsoidCutCount L n
  let grid := ellipsoidGridExponent n steps
  let width := ellipsoidSlotWidth grid (lpEllipsoidOuterExponent L n) steps
  let s := rationalEllipsoidRun (listedLPCoefficients lp hr) (listedLPRhs lp) L steps j
  have hs : EllipsoidWireBounds s (lpEllipsoidOuterExponent L n) j grid :=
    rational_ellipsoid_run_wire_bounds hn _ _ L steps j hj
  change (rationalEllipsoidStateWord grid width s).length ≤ _
  rw [ellipsoid_state_word_length hs hj]
  simp only [X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  have hDim : n ≤ L := listed_lp_dimension_le_wire lp
  have hWidth : width ≤ B.eval L := hB lp
  apply Nat.add_le_add_left
  exact Nat.mul_le_mul (Nat.add_le_add hDim (Nat.mul_le_mul hDim hDim)) (Nat.add_le_add_right hWidth 1)

end BoundedWeights.ExactLP
