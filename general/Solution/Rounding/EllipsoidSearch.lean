module

public import Solution.Rounding.CutNormals
public import Solution.Optimization.ExactLP.Slack.EllipsoidWireBounds
public import Mathlib.Data.Matrix.Mul
import all Solution.Rounding.SearchRegion
import all Solution.Optimization.ExactLP.Slack.EllipsoidWireBounds
import all Solution.Optimization.ExactLP.Slack.RationalEllipsoidFeasibility
import all Solution.Optimization.ExactLP.Slack.EllipsoidPrecision
import all Solution.Optimization.ExactLP.Slack.EllipsoidProgress
import Mathlib.Tactic

/-! Central cuts and the best purchase are advanced together. If the
best purchase misses the desired bound, every cut retains the search
region. Volume contraction then contradicts its interior ball. -/

public section
noncomputable section
open Finset
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Rounding
open ExactLP

structure Trial (n : ℕ) (α : Type) where
  normal : Fin n → ℚ
  buy : Option α

structure CutPlan (n : ℕ) (α : Type) where
  feasible : α → Prop
  cost : α → ℝ
  start : α
  start_ok : feasible start
  goal : ℝ
  region : Set (Fin n → ℝ)
  trial : (Fin n → ℚ) → Trial n α
  nonzero : ∀ c,(trial c).normal ≠ 0
  buy_ok : ∀ c,∀ b ∈ (trial c).buy,feasible b
  bad_side : ∀ c,(∀ b ∈ (trial c).buy,goal < cost b) →
    ∀ x ∈ region,(fun i => ((trial c).normal i : ℝ)) ⬝ᵥ x ≤
      (fun i => ((trial c).normal i : ℝ)) ⬝ᵥ (fun i => (c i : ℝ))

namespace CutPlan

variable {n : ℕ} {α : Type} (P : CutPlan n α)

@[expose] def keep (best : α) (next : Option α) : α :=
  next.elim best (fun b => if P.cost b < P.cost best then b else best)

lemma keep_feasible {best : α} {next : Option α} (hb : P.feasible best)
    (hn : ∀ b ∈ next,P.feasible b) : P.feasible (P.keep best next) := by
  cases next with
  | none => exact hb
  | some a =>
    change P.feasible (if P.cost a < P.cost best then a else best)
    split
    · exact hn a rfl
    · exact hb

lemma keep_le (best : α) (next : Option α) : P.cost (P.keep best next) ≤ P.cost best := by
  cases next with
  | none => exact le_rfl
  | some a =>
    change P.cost (if P.cost a < P.cost best then a else best) ≤ P.cost best
    split
    · exact (by assumption : P.cost a < P.cost best).le
    · exact le_rfl

lemma keep_le_new (best : α) {next : Option α} {b : α} (h : b ∈ next) :
    P.cost (P.keep best next) ≤ P.cost b := by
  have he : next = some b := h
  subst next
  change P.cost (if P.cost b < P.cost best then b else best) ≤ P.cost b
  split
  · exact le_rfl
  · exact le_of_not_gt (by assumption)

variable (L : ℕ)

private abbrev steps := lpEllipsoidCutCount L n
private abbrev grid := ellipsoidGridExponent n (lpEllipsoidCutCount L n)
private abbrev outer := lpEllipsoidOuterExponent L n

private def ellipsoid (L : ℕ) (s : RationalEllipsoidState n) (g : Fin n → ℚ) : RationalEllipsoidState n :=
  ⟨dyadicCutCenter (grid (n := n) L) s.center s.shape g,
    dyadicRoundedCutShape (grid (n := n) L) (ellipsoidInflation n) s.shape g,none⟩

private def advance (L : ℕ) (s : RationalEllipsoidState n × α) : RationalEllipsoidState n × α :=
  let a := P.trial s.1.center
  ⟨ellipsoid L s.1 a.normal,P.keep s.2 a.buy⟩

private def run : ℕ → RationalEllipsoidState n × α
  | 0 => (⟨0,initialLPEllipsoidShape L n,none⟩,P.start)
  | j+1 => P.advance L (run j)

private lemma run_feasible (j : ℕ) : P.feasible (P.run L j).2 := by
  induction j with
  | zero => exact P.start_ok
  | succ j ih => exact P.keep_feasible ih (P.buy_ok _)

private lemma run_cost_le {j k : ℕ} (h : j ≤ k) : P.cost (P.run L k).2 ≤ P.cost (P.run L j).2 := by
  induction h with
  | refl => exact le_rfl
  | step h ih => exact (P.keep_le _ _).trans ih

private theorem run_wire (hn : 2 ≤ n) (j : ℕ) (hj : j ≤ steps (n := n) L) :
    EllipsoidWireBounds (P.run L j).1 (outer (n := n) L) j (grid (n := n) L) := by
  induction j with
  | zero =>
    have h := rational_ellipsoid_run_wire_bounds hn (0 : Matrix (Fin 0) (Fin n) ℚ)
      (0 : Fin 0 → ℚ) L (steps (n := n) L) 0 (Nat.zero_le _)
    exact h
  | succ j ih =>
    exact (ih (Nat.le_of_succ_le hj)).cut_succ hn (Nat.le_of_succ_le hj) _ (P.nonzero _)

private theorem region_initial (hBox : ∀ x ∈ P.region,∀ i,x i ∈ Set.Icc (0 : ℝ) 1) :
    P.region ⊆ shapeEllipsoid (P.run L 0).1.realCenter (P.run L 0).1.realShape := by
  intro x hx
  let e := outer (n := n) L
  let r := (2 : ℝ)^e
  have hr : r ≠ 0 := by positivity
  have hCover : (n : ℝ) ≤ r^2 := by
    have h : (n : ℝ) ≤ (2 : ℝ)^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    exact h.trans ((pow_le_pow_right₀ (by norm_num) (show n ≤ e by unfold e outer lpEllipsoidOuterExponent; omega)).trans
      (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)))
  have hSq : x ⬝ᵥ x ≤ r^2 := by
    calc
      _ ≤ ∑ _ : Fin n,(1 : ℝ) := sum_le_sum fun i _ =>
        mul_le_of_le_one_right (hBox x hx i).1 (hBox x hx i).2 |>.trans (hBox x hx i).2
      _ = n := by simp
      _ ≤ _ := hCover
  have hShape : (P.run L 0).1.realShape = r^2 • 1 := initial_lp_shape_cast L n
  have hCenter : (P.run L 0).1.realCenter = 0 := by ext i; simp [run,RationalEllipsoidState.realCenter]
  rw [hCenter,hShape]
  change (x-0) ⬝ᵥ (((r^2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (x-0)) ≤ 1
  have hPos : 0 < r^2 := sq_pos_of_ne_zero hr
  letI : Invertible (r^2) := invertibleOfNonzero hPos.ne'
  have hInv : ((r^2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = (r^2)⁻¹ • 1 := by
    rw [Matrix.inv_smul _ _ (by simp),invOf_eq_inv]
    simp
  rw [sub_zero,hInv,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,smul_eq_mul]
  rw [← div_eq_inv_mul]
  exact (div_le_one hPos).mpr hSq

private theorem search_correct (hn : 2 ≤ n)
    (hBox : ∀ x ∈ P.region,∀ i,x i ∈ Set.Icc (0 : ℝ) 1)
    (hBall : ∃ c,squaredEuclideanBall c (inverseDyadic (lpEllipsoidInnerExponent L n)) ⊆ P.region) :
    let b := (P.run L (steps (n := n) L)).2
    P.feasible b ∧ P.cost b ≤ P.goal := by
  let k := steps (n := n) L
  change P.feasible (P.run L k).2 ∧ _
  refine ⟨P.run_feasible L k,?_⟩
  apply le_of_not_gt
  intro hBad
  let S (j : ℕ) := (P.run L j).1
  have hStep (j : ℕ) (hj : j < k) := fixed_grid_cut_correct hn (outer (n := n) L) k j hj.le
    (S j).center (S j).shape (P.trial (S j).center).normal (P.nonzero _)
    (P.run_wire L hn j hj.le).shape
  have hContain (j : ℕ) (hj : j ≤ k) : P.region ⊆ shapeEllipsoid (S j).realCenter (S j).realShape := by
    induction j with
    | zero => exact P.region_initial L hBox
    | succ j ih =>
      have hj' : j < k := hj
      intro x hx
      have hB (b : α) (hb : b ∈ (P.trial (S j).center).buy) : P.goal < P.cost b :=
        hBad.trans_le ((P.run_cost_le L hj).trans (P.keep_le_new (P.run L j).2 hb))
      exact (hStep j hj').2.1 ⟨ih hj'.le hx,P.bad_side _ hB x hx⟩
  have hStart : (S 0).realShape.det ≤ ((2 : ℝ)^(outer (n := n) L))^(2*n) := by
    have h : (S 0).realShape = initialLPEllipsoidShape L n := initial_lp_shape_cast L n
    rw [h,initial_lp_shape_det]
  have hDet := det_lt_inner_ball_after_cut_count n (outer (n := n) L) (lpEllipsoidInnerExponent L n)
    (by omega) (fun j => (S j).realShape.det) hStart (fun j hj => (hStep j hj).2.2)
  obtain ⟨c,hc⟩ := hBall
  have hs := (P.run_wire L hn k le_rfl).shape
  have hFinal := det_lower_of_containing_ball (S k).realCenter c _
    (inverse_dyadic_pos _) (S k).realShape hs.det_ne_zero hs.symmetric hs.quadratic_nonneg
    (hc.trans (hContain k le_rfl))
  exact hDet.not_ge hFinal

end CutPlan
end WeightedECSS.Rounding
