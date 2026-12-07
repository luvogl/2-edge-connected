module

public import Solution.Optimization.ExactLP.Slack.EllipsoidPrecision
public import Solution.Optimization.ExactLP.Slack.EllipsoidProgress
public import Solution.Optimization.ExactLP.Slack.ListedLPZeroCoordinate
public import Solution.Optimization.ExactLP.Slack.RationalLPRegionQuery
import all Solution.Optimization.ExactLP.Slack.EllipsoidPrecision
import all Solution.Optimization.ExactLP.Slack.EllipsoidProgress
import all Solution.Optimization.ExactLP.Slack.ListedLPZeroCoordinate
import all Solution.Optimization.ExactLP.Slack.RationalLPRegionQuery
import Solution.Optimization.ExactLP.Imports

/-! # Executable rational ellipsoid feasibility and its correctness -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open scoped Matrix

private structure RationalEllipsoidState (n : ℕ) where
  center : Fin n → ℚ
  shape : Matrix (Fin n) (Fin n) ℚ
  answer : Option Bool

private noncomputable def RationalEllipsoidState.realCenter {n : ℕ}
    (s : RationalEllipsoidState n) : Fin n → ℝ := fun j => s.center j

private noncomputable def RationalEllipsoidState.realShape {n : ℕ}
    (s : RationalEllipsoidState n) : Matrix (Fin n) (Fin n) ℝ := s.shape.map (Rat.cast : ℚ → ℝ)

private def rationalEllipsoidStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (L steps : ℕ) (s : RationalEllipsoidState n) : RationalEllipsoidState n :=
  match s.answer with
  | some _ => s
  | none =>
    match rationalLPRegionQuery A b L s.center with
    | .inside => { s with answer := some true }
    | .empty => { s with answer := some false }
    | .cut g =>
      let k := ellipsoidGridExponent n steps
      ⟨dyadicCutCenter k s.center s.shape g, dyadicRoundedCutShape k (ellipsoidInflation n) s.shape g, none⟩

private def rationalEllipsoidRun {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (L steps : ℕ) : ℕ → RationalEllipsoidState n
  | 0 => ⟨0, initialLPEllipsoidShape L n, none⟩
  | j + 1 => rationalEllipsoidStep A b L steps (rationalEllipsoidRun A b L steps j)

private def rationalEllipsoidFinish {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (L steps : ℕ) : ℕ → RationalEllipsoidState n → RationalEllipsoidState n
  | 0, s => s
  | fuel + 1, s =>
    match s.answer with
    | some _ => s
    | none => rationalEllipsoidFinish A b L steps fuel (rationalEllipsoidStep A b L steps s)

private theorem rational_ellipsoid_step_keeps_answer {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (L steps : ℕ)
    (s : RationalEllipsoidState n) (a : Bool) (h : s.answer = some a) :
    rationalEllipsoidStep A b L steps s = s := by simp only [rationalEllipsoidStep, h]

private theorem rational_ellipsoid_run_keeps_answer {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (L steps : ℕ)
    {j k : ℕ} (hjk : j ≤ k) (a : Bool) (h : (rationalEllipsoidRun A b L steps j).answer = some a) :
    rationalEllipsoidRun A b L steps k = rationalEllipsoidRun A b L steps j := by
  induction hjk with
  | refl => rfl
  | @step k _ ih =>
      rw [rationalEllipsoidRun, ih, rational_ellipsoid_step_keeps_answer A b L steps _ a h]

private theorem rational_ellipsoid_finish_eq_run {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (L steps fuel j : ℕ) :
    rationalEllipsoidFinish A b L steps fuel (rationalEllipsoidRun A b L steps j) =
      rationalEllipsoidRun A b L steps (j + fuel) := by
  induction fuel generalizing j with
  | zero => rfl
  | succ fuel ih =>
    rw [rationalEllipsoidFinish]
    cases h : (rationalEllipsoidRun A b L steps j).answer with
    | some a =>
      exact (rational_ellipsoid_run_keeps_answer A b L steps (by omega) a h).symm
    | none =>
      change rationalEllipsoidFinish A b L steps fuel (rationalEllipsoidRun A b L steps (j + 1)) = _
      rw [ih, show j + 1 + fuel = j + (fuel + 1) by omega]

private theorem initial_lp_shape_cast (L n : ℕ) :
    (initialLPEllipsoidShape (K := ℚ) L n).map (Rat.cast : ℚ → ℝ) =
      initialLPEllipsoidShape (K := ℝ) L n := by
  ext i j
  by_cases hij : i = j <;>
    simp [initialLPEllipsoidShape, hij]

private theorem initial_rational_ellipsoid_shape_bounds (L n : ℕ) :
    EllipsoidShapeBounds ((initialLPEllipsoidShape (K := ℚ) L n).map (Rat.cast : ℚ → ℝ))
      (lpEllipsoidOuterExponent L n) 0 := by
  rw [initial_lp_shape_cast, initialLPEllipsoidShape]
  refine ⟨by rw [Matrix.transpose_smul, Matrix.transpose_one], ?_, ?_⟩
  · intro x
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hOne : ellipsoidShapeLower 0 = 1 := by norm_num [ellipsoidShapeLower, inverseDyadic]
    rw [hOne, one_mul]
    exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      (one_le_pow₀ (one_le_pow₀ (by norm_num)))
  · intro x
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      ellipsoidShapeUpper, Nat.add_zero, ← pow_mul, Nat.mul_comm (lpEllipsoidOuterExponent L n)]

private theorem rational_ellipsoid_step_correct {m n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (L steps j : ℕ) (hj : j ≤ steps)
    (s : RationalEllipsoidState n) (hPending : s.answer = none)
    (hBounds : EllipsoidShapeBounds s.realShape (lpEllipsoidOuterExponent L n) j) :
    let region := robustLPRegion A b L
    let next := rationalEllipsoidStep A b L steps s
    match next.answer with
    | some true => region.Nonempty
    | some false => region = ∅
    | none =>
      EllipsoidShapeBounds next.realShape (lpEllipsoidOuterExponent L n) (j + 1) ∧
      region ∩ shapeEllipsoid s.realCenter s.realShape ⊆ shapeEllipsoid next.realCenter next.realShape ∧
      next.realShape.det ≤ Real.exp (-(1 : ℝ) / (2 * ((n : ℝ) + 1))) * s.realShape.det := by
  have hQuery := rational_lp_region_query_correct A b L s.center
  dsimp only at hQuery ⊢
  unfold rationalEllipsoidStep
  rw [hPending]
  cases h : rationalLPRegionQuery A b L s.center with
  | inside =>
    rw [h] at hQuery
    exact ⟨s.realCenter, hQuery⟩
  | empty =>
    rw [h] at hQuery
    exact hQuery
  | cut g =>
    rw [h] at hQuery
    obtain ⟨hg, hSide⟩ := hQuery
    obtain ⟨hNext, hContain, hDrop⟩ := fixed_grid_cut_correct hn (lpEllipsoidOuterExponent L n) steps j hj
      s.center s.shape g hg hBounds
    exact ⟨hNext, fun x hx => hContain ⟨hx.2, hSide x hx.1⟩, hDrop⟩

private theorem rational_ellipsoid_run_correct {m n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (L steps j : ℕ) (hj : j ≤ steps) :
    let region := robustLPRegion A b L
    let state := rationalEllipsoidRun A b L steps j
    match state.answer with
    | some true => region.Nonempty
    | some false => region = ∅
    | none => EllipsoidShapeBounds state.realShape (lpEllipsoidOuterExponent L n) j := by
  dsimp only
  induction j with
  | zero => exact initial_rational_ellipsoid_shape_bounds L n
  | succ j ih =>
    let prev := rationalEllipsoidRun A b L steps j
    have hBefore := ih (Nat.le_of_succ_le hj)
    change (match prev.answer with
      | some true => (robustLPRegion A b L).Nonempty
      | some false => robustLPRegion A b L = ∅
      | none => EllipsoidShapeBounds prev.realShape (lpEllipsoidOuterExponent L n) j) at hBefore
    rw [rationalEllipsoidRun]
    cases hPrev : prev.answer with
    | some a =>
      rw [hPrev] at hBefore
      rw [rational_ellipsoid_step_keeps_answer A b L steps prev a hPrev, hPrev]
      cases a <;> exact hBefore
    | none =>
      rw [hPrev] at hBefore
      have hAfter := rational_ellipsoid_step_correct hn A b L steps j (Nat.le_of_succ_le hj) prev hPrev hBefore
      dsimp only at hAfter
      generalize (rationalEllipsoidStep A b L steps prev).answer = ans at hAfter ⊢
      cases ans with
      | none => exact hAfter.1
      | some a => cases a <;> exact hAfter

private theorem rational_ellipsoid_pending_prefix {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (L steps : ℕ)
    {j k : ℕ} (hjk : j ≤ k) (hEnd : (rationalEllipsoidRun A b L steps k).answer = none) :
    (rationalEllipsoidRun A b L steps j).answer = none := by
  induction hjk with
  | refl => exact hEnd
  | @step k hjk ih =>
    apply ih
    cases hPrev : (rationalEllipsoidRun A b L steps k).answer with
    | none => rfl
    | some a =>
      rw [rationalEllipsoidRun, rational_ellipsoid_step_keeps_answer A b L steps _ a hPrev, hPrev] at hEnd
      contradiction

private def rationalEllipsoidFeasible (lp : ListedRationalLP) (hRect : ListedLPRectangular lp) : Bool :=
  let L := (listedLPWord lp).length
  let steps := lpEllipsoidCutCount L lp.1.length
  let A := listedLPCoefficients lp hRect
  let b := listedLPRhs lp
  let final := rationalEllipsoidFinish A b L steps steps (rationalEllipsoidRun A b L steps 0)
  final.answer.getD false

/-- The rational loop decides exact feasibility of a bounded listed LP
with at least two columns. -/
private theorem rational_ellipsoid_feasible_iff (lp : ListedRationalLP) (hRect : ListedLPRectangular lp)
    (hBounded : ListedLPBounded lp) (hn : 2 ≤ lp.1.length) :
    rationalEllipsoidFeasible lp hRect = true ↔ ∃ values, ListedLPFeasible lp values := by
  let L := (listedLPWord lp).length
  let n := lp.1.length
  let steps := lpEllipsoidCutCount L n
  let A := listedLPCoefficients lp hRect
  let b := listedLPRhs lp
  let run := rationalEllipsoidRun A b L steps
  have hEquiv := bounded_listed_lp_feasible_iff_robust_nonempty lp hRect hBounded
  have hRun := rational_ellipsoid_run_correct hn A b L steps steps le_rfl
  dsimp only at hRun
  unfold rationalEllipsoidFeasible
  dsimp only
  rw [rational_ellipsoid_finish_eq_run, Nat.zero_add]
  change (run steps).answer.getD false = true ↔ _
  change (match (run steps).answer with
    | some true => (robustLPRegion A b L).Nonempty
    | some false => robustLPRegion A b L = ∅
    | none => EllipsoidShapeBounds (run steps).realShape (lpEllipsoidOuterExponent L n) steps) at hRun
  cases hEnd : (run steps).answer with
  | some ans =>
    rw [hEnd] at hRun
    cases ans
    · have hNo : ¬ ∃ values, ListedLPFeasible lp values := by
        intro hYes
        have hNonempty : (robustLPRegion A b L).Nonempty := hEquiv.mp hYes
        rw [show robustLPRegion A b L = ∅ from hRun] at hNonempty
        exact Set.not_nonempty_empty hNonempty
      simp only [Option.getD, Bool.false_eq_true, false_iff]
      exact hNo
    · simp only [Option.getD, true_iff]
      exact hEquiv.mpr hRun
  | none =>
    rw [hEnd] at hRun
    have hPrefix (j : ℕ) (hj : j ≤ steps) : (run j).answer = none :=
      rational_ellipsoid_pending_prefix A b L steps hj hEnd
    have hSteps (j : ℕ) (hj : j < steps) :
        robustLPRegion A b L ∩ shapeEllipsoid (run j).realCenter (run j).realShape ⊆
          shapeEllipsoid (run (j + 1)).realCenter (run (j + 1)).realShape ∧
        (run (j + 1)).realShape.det ≤
          Real.exp (-(1 : ℝ) / (2 * ((n : ℝ) + 1))) * (run j).realShape.det := by
      have hAt := rational_ellipsoid_run_correct hn A b L steps j hj.le
      dsimp only at hAt
      rw [show (rationalEllipsoidRun A b L steps j).answer = none from hPrefix j hj.le] at hAt
      have hStep := rational_ellipsoid_step_correct hn A b L steps j hj.le (run j) (hPrefix j hj.le) hAt
      dsimp only at hStep
      have hNext : rationalEllipsoidStep A b L steps (run j) = run (j + 1) := rfl
      rw [hNext, hPrefix (j + 1) hj] at hStep
      exact hStep.2
    have hFinal : EllipsoidShapeBounds (run steps).realShape (lpEllipsoidOuterExponent L n) steps := hRun
    have hInitial : (run 0).realShape = initialLPEllipsoidShape L n := initial_lp_shape_cast L n
    have hNo := robust_lp_infeasible_after_cut_count lp hRect hBounded (by omega)
      (fun j => (run j).realCenter) (fun j => (run j).realShape) (by funext i; simp [run,
        rationalEllipsoidRun, RationalEllipsoidState.realCenter]) hInitial hSteps
      hFinal.det_ne_zero hFinal.symmetric hFinal.quadratic_nonneg
    simp only [Option.getD, Bool.false_eq_true, false_iff]
    exact hNo

private def ellipsoidPaddedLP (lp : ListedRationalLP) : ListedRationalLP :=
  listedLPZeroCoordinate (listedLPZeroCoordinate lp)

private theorem ellipsoid_padded_lp_rectangular (lp : ListedRationalLP) (hr : ListedLPRectangular lp) :
    ListedLPRectangular (ellipsoidPaddedLP lp) :=
  listed_lp_zero_coordinate_rectangular _ (listed_lp_zero_coordinate_rectangular _ hr)

private def rationalBoundedLPFeasible (lp : ListedRationalLP) (hr : ListedLPRectangular lp) : Bool :=
  rationalEllipsoidFeasible (ellipsoidPaddedLP lp) (ellipsoid_padded_lp_rectangular lp hr)

/-- Two fixed zero coordinates let the same rational checker handle every
bounded listed LP, including systems with zero or one original column. -/
private theorem rational_bounded_lp_feasible_iff (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (hb : ListedLPBounded lp) :
    rationalBoundedLPFeasible lp hr = true ↔ ∃ values, ListedLPFeasible lp values := by
  have hn : 2 ≤ (ellipsoidPaddedLP lp).1.length := by
    simp [ellipsoidPaddedLP, listedLPZeroCoordinate]
  have hp := rational_ellipsoid_feasible_iff (ellipsoidPaddedLP lp)
    (ellipsoid_padded_lp_rectangular lp hr)
    (listed_lp_zero_coordinate_bounded _ (listed_lp_zero_coordinate_bounded _ hb)) hn
  exact hp.trans ((listed_lp_zero_coordinate_nonempty_iff _).trans (listed_lp_zero_coordinate_nonempty_iff lp))

end BoundedWeights.ExactLP
