module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! Averaging a finite geometric grid over its phase samples a nonnegative
price excess at a cost of at most the square of the grid ratio. -/

public section
noncomputable section
open Finset MeasureTheory Set intervalIntegral
open scoped BigOperators
set_option autoImplicit false

namespace WeightedECSS

@[expose] def phaseExcess (f : ℝ → ℝ) (q base : ℝ) (n : ℕ) (phase : ℝ) : ℝ :=
  ∑ i ∈ range n, (phase * (base * q^i) * q) * f (phase * (base * q^i))

theorem exists_small_phase (f : ℝ → ℝ) (hf0 : ∀ t, 0 ≤ f t)
    (hf : ∀ a b, IntervalIntegrable f volume a b) {q base : ℝ} (hq : 1 < q) (hb : 0 < base) (n : ℕ) :
    ∃ θ ∈ Ioo 1 q, phaseExcess f q base n θ ≤
      q^2 * (∫ t in base..base*q^n, f t) / (q-1) := by
  let c (i : ℕ) := base*q^i
  let F (i : ℕ) (s : ℝ) := s*c i*q * f (s*c i)
  let H (i : ℕ) (s : ℝ) := q^2 * c i * f (s*c i)
  have hqp : 0 < q := zero_lt_one.trans hq
  have hc (i : ℕ) : 0 < c i := mul_pos hb (pow_pos hqp _)
  have hnext (i : ℕ) : c (i+1) = c i * q := by simp [c,pow_succ,mul_assoc]
  have hfi (i : ℕ) : IntervalIntegrable (fun s => f (s*c i)) volume 1 q := by
    have hi := (hf (1*c i) (q*c i)).comp_mul_right (c := c i)
    simpa only [mul_div_cancel_right₀ _ (hc i).ne'] using hi
  have hF (i : ℕ) : IntervalIntegrable (F i) volume 1 q :=
    (hfi i).continuousOn_mul (by fun_prop)
  have hH (i : ℕ) : IntervalIntegrable (H i) volume 1 q := (hfi i).const_mul _
  have hvec (i : ℕ) : (∫ s in 1..q, F i s) ≤ q^2 * ∫ t in c i..c (i+1), f t := by
    have hm : (∫ s in 1..q, F i s) ≤ ∫ s in 1..q, H i s := by
      apply integral_mono_on hq.le (hF i) (hH i)
      intro s hs
      unfold F H
      apply mul_le_mul_of_nonneg_right _ (hf0 _)
      have hn := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs.2 (hc i).le) hqp.le
      convert hn using 1
      ring
    apply hm.trans_eq
    unfold H
    rw [intervalIntegral.integral_const_mul,integral_comp_mul_right f (hc i).ne',one_mul,hnext,mul_comm q (c i),smul_eq_mul]
    change (q^2*c i) * ((c i)⁻¹ * (∫ t in c i..c i*q, f t)) = _
    rw [mul_assoc,← mul_assoc (c i),mul_inv_cancel₀ (hc i).ne',one_mul]
  have hsum (n : ℕ) : (∑ i ∈ range n, ∫ t in c i..c (i+1), f t) = ∫ t in base..c n, f t := by
    induction n with
    | zero => simp [c]
    | succ n ih =>
      rw [sum_range_succ,ih,integral_add_adjacent_intervals (hf _ _) (hf _ _)]
  have hInt : IntervalIntegrable (phaseExcess f q base n) volume 1 q := by
    have hfun : phaseExcess f q base n = ∑ i ∈ range n, F i := by
      funext s
      simp only [phaseExcess,F,c,Finset.sum_apply]
    rw [hfun]
    exact IntervalIntegrable.sum (range n) (fun i _ => hF i)
  have hbound : (∫ s in 1..q, phaseExcess f q base n s) ≤ q^2 * (∫ t in base..c n, f t) := by
    unfold phaseExcess
    rw [integral_finsetSum (fun i _ => hF i),← hsum,mul_sum]
    exact sum_le_sum fun i _ => hvec i
  let K := q^2 * (∫ t in base..c n, f t) / (q-1)
  change ∃ θ ∈ Ioo 1 q, phaseExcess f q base n θ ≤ K
  by_contra! h
  have hpos : 0 < ∫ s in 1..q, (phaseExcess f q base n s - K) := by
    exact intervalIntegral_pos_of_pos_on (hInt.sub intervalIntegrable_const)
      (fun s hs => sub_pos.mpr (h s hs)) hq
  rw [integral_sub hInt intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul] at hpos
  have hcancel : (q-1)*K = q^2 * (∫ t in base..c n, f t) := by
    unfold K
    field_simp [sub_ne_zero.mpr hq.ne']
  rw [hcancel] at hpos
  linarith only [hpos,hbound]

end WeightedECSS
