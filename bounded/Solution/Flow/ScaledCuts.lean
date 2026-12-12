module

public import Solution.Flow.FlowEncodingBounds
public import Solution.Flow.RootedCutRounding
public import Solution.Flow.TightCuts
import all Solution.Flow.FlowEncodingBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Work with the remaining capacity and mass of a rooted cut mixture. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.Flow

structure RootedCuts (V E : Type) where
  tail : E → V
  head : E → V
  root : V
  demand : ℤ

abbrev RootedCuts.Row {V E : Type} (N : RootedCuts V E) :=
  (E ⊕ E) ⊕ {U : Finset V // U.Nonempty ∧ N.root ∉ U}

variable {V E : Type} [Fintype E] [DecidableEq V]

/-- The scaled box and cut inequalities are homogeneous in the remaining mass. -/
@[expose] def RootedCuts.slack (N : RootedCuts V E) (w : ℚ) (p : E → ℚ) : N.Row → ℚ
  | .inl (.inl e) => p e
  | .inl (.inr e) => w - p e
  | .inr U => BoundedWeights.directedCutValue N.tail N.head p U.val - (N.demand : ℚ) * w

@[expose] def RootedCuts.scaledFeasible (N : RootedCuts V E) (w : ℚ) (p : E → ℚ) : Prop :=
  0 ≤ w ∧ ∀ i, 0 ≤ N.slack w p i

lemma RootedCuts.scaledFeasible_box {N : RootedCuts V E} {w : ℚ} {p : E → ℚ}
    (h : N.scaledFeasible w p) (e : E) : 0 ≤ p e ∧ p e ≤ w :=
  ⟨h.2 (.inl (.inl e)),sub_nonneg.mp (h.2 (.inl (.inr e)))⟩

lemma RootedCuts.scaledFeasible_cut {N : RootedCuts V E} {w : ℚ} {p : E → ℚ}
    (h : N.scaledFeasible w p) {U : Finset V} (hU : U.Nonempty) (hr : N.root ∉ U) :
    (N.demand : ℚ) * w ≤ BoundedWeights.directedCutValue N.tail N.head p U :=
  sub_nonneg.mp (h.2 (.inr ⟨U,hU,hr⟩))

lemma RootedCuts.scaledFeasible_iff (N : RootedCuts V E) (w : ℚ) (p : E → ℚ) :
    N.scaledFeasible w p ↔ 0 ≤ w ∧ (∀ e, 0 ≤ p e ∧ p e ≤ w) ∧
      ∀ U : Finset V, U.Nonempty → N.root ∉ U → (N.demand : ℚ) * w ≤ BoundedWeights.directedCutValue N.tail N.head p U := by
  refine ⟨fun h => ⟨h.1,RootedCuts.scaledFeasible_box h,fun _ hu hr => RootedCuts.scaledFeasible_cut h hu hr⟩,?_⟩
  rintro ⟨hw,hbox,hcut⟩
  refine ⟨hw,?_⟩
  rintro ((e | e) | ⟨U,hU,hr⟩)
  · exact (hbox e).1
  · exact sub_nonneg.mpr (hbox e).2
  · exact sub_nonneg.mpr (hcut U hU hr)

lemma RootedCuts.slack_sub_scaled (N : RootedCuts V E) (w t : ℚ) (p y : E → ℚ) (i : N.Row) :
    N.slack (w-t) (fun e => p e-t*y e) i = N.slack w p i - t * N.slack 1 y i := by
  rcases i with (e | e) | U
  · rfl
  · simp only [RootedCuts.slack]
    ring
  · simp only [RootedCuts.slack,BoundedWeights.directedCutValue]
    have h : (∑ e, if N.tail e ∉ U.val ∧ N.head e ∈ U.val then p e - t * y e else 0) =
        (∑ e, if N.tail e ∉ U.val ∧ N.head e ∈ U.val then p e else 0) -
        (∑ e, t * if N.tail e ∉ U.val ∧ N.head e ∈ U.val then y e else 0) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun e _ => by split <;> simp_all
    rw [h,← mul_sum,mul_sub,mul_one]
    ring

lemma RootedCuts.slack_normalize (N : RootedCuts V E) (w : ℚ) (p : E → ℚ) (hw : 0 < w) (i : N.Row) :
    N.slack 1 (fun e => p e / w) i = N.slack w p i / w := by
  rcases i with (e | e) | U
  · rfl
  · simp only [RootedCuts.slack]
    field_simp
  · simp only [RootedCuts.slack,BoundedWeights.directedCutValue,sub_div,mul_one]
    have h : (∑ e, if N.tail e ∉ U.val ∧ N.head e ∈ U.val then p e / w else 0) =
        (∑ e, if N.tail e ∉ U.val ∧ N.head e ∈ U.val then p e else 0) / w := by
      simp only [div_eq_mul_inv,sum_mul]
      exact sum_congr rfl fun e _ => by split <;> simp_all
    rw [h,mul_div_cancel_right₀ _ hw.ne']

@[expose] def RootedCuts.inFace (N : RootedCuts V E) (w : ℚ) (p y : E → ℚ) : Prop :=
  N.scaledFeasible 1 y ∧ ∀ i, N.slack w p i = 0 → N.slack 1 y i = 0

lemma RootedCuts.normalize_inFace (N : RootedCuts V E) (w : ℚ) (p : E → ℚ) (hw : 0 < w)
    (hp : N.scaledFeasible w p) : N.inFace w p (fun e => p e / w) := by
  refine ⟨⟨zero_le_one,fun i => ?_⟩,fun i hi => ?_⟩
  · rw [N.slack_normalize w p hw]
    exact div_nonneg (hp.2 i) hw.le
  · rw [N.slack_normalize w p hw,hi,zero_div]

lemma RootedCuts.scaledFeasible_normalize_iff (N : RootedCuts V E) (w : ℚ) (p : E → ℚ) (hw : 0 < w) :
    N.scaledFeasible w p ↔ N.scaledFeasible 1 (fun e => p e / w) := by
  refine ⟨fun h => (N.normalize_inFace w p hw h).1,fun h => ⟨hw.le,?_⟩⟩
  intro i
  have hi := h.2 i
  rw [N.slack_normalize w p hw] at hi
  simpa only [div_mul_cancel₀ _ hw.ne'] using mul_nonneg hi hw.le

private lemma integralAtScale_intMul {D : ℕ} {x : ℚ} (h : integralAtScale D x) (a : ℤ) :
    integralAtScale D ((a : ℚ) * x) := by
  obtain ⟨z,hz⟩ := h
  refine ⟨a*z,?_⟩
  rw [Int.cast_mul,hz]
  ring

lemma integralAtScale_sum {α : Type} {D : ℕ} (x : α → ℚ) (U : Finset α)
    (h : ∀ a ∈ U, integralAtScale D (x a)) : integralAtScale D (∑ a ∈ U, x a) := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa only [sum_empty] using integral_at_scale_zero D
  | @insert u U hu ih =>
    rw [sum_insert hu]
    exact integral_at_scale_add (h u (mem_insert_self _ _)) (ih fun a ha => h a (mem_insert_of_mem ha))

lemma RootedCuts.slack_integralAtScale (N : RootedCuts V E) (D : ℕ) {w : ℚ} {p : E → ℚ}
    (hw : integralAtScale D w) (hp : ∀ e, integralAtScale D (p e)) (i : N.Row) :
    integralAtScale D (N.slack w p i) := by
  rcases i with (e | e) | U
  · exact hp e
  · exact integral_at_scale_sub hw (hp e)
  · apply integral_at_scale_sub _ (integralAtScale_intMul hw N.demand)
    unfold BoundedWeights.directedCutValue
    exact integralAtScale_sum _ univ (fun e _ => by split <;> first | exact hp e | exact integral_at_scale_zero D)

lemma reciprocal_le_of_integralAtScale {D : ℕ} {q : ℚ}
    (hD : 0 < D) (hq : 0 < q) (hi : integralAtScale D q) : 1 / (D : ℚ) ≤ q := by
  obtain ⟨z,hz⟩ := hi
  have hD' : (0:ℚ) < D := by exact_mod_cast hD
  apply (div_le_iff₀ hD').2
  rw [mul_comm q,hz.symm]
  have hq' : (0:ℚ) < z := hz.symm ▸ mul_pos hD' hq
  have hz' : (0:ℤ) < z := by exact_mod_cast hq'
  exact_mod_cast (show (1:ℤ) ≤ z by omega)

lemma RootedCuts.slack_unit_le (N : RootedCuts V E) {y : E → ℚ}
    (hy : N.scaledFeasible 1 y) (i : N.Row) :
    N.slack 1 y i ≤ (Fintype.card E + 1 + N.demand.natAbs : ℕ) := by
  have hbound : (0:ℚ) ≤ (Fintype.card E + N.demand.natAbs : ℕ) := by positivity
  rcases i with (e | e) | U
  · have h := (RootedCuts.scaledFeasible_box hy e).2
    simp only [RootedCuts.slack,Nat.cast_add,Nat.cast_one]
    simp only [Nat.cast_add] at hbound
    linarith
  · have h := (RootedCuts.scaledFeasible_box hy e).1
    simp only [RootedCuts.slack,Nat.cast_add,Nat.cast_one]
    simp only [Nat.cast_add] at hbound
    linarith
  · have hcut : BoundedWeights.directedCutValue N.tail N.head y U.val ≤ Fintype.card E := by
      unfold BoundedWeights.directedCutValue
      calc
        _ ≤ ∑ _ : E, (1:ℚ) := sum_le_sum fun e _ => by
          split <;> first | exact (RootedCuts.scaledFeasible_box hy e).2 | exact zero_le_one
        _ = _ := by simp
    have hInt : -N.demand ≤ (N.demand.natAbs : ℤ) := by
      simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -N.demand))
    have hD : -(N.demand : ℚ) ≤ (N.demand.natAbs : ℚ) := by
      simpa only [Int.cast_neg,Int.cast_natCast] using (Int.cast_le (R := ℚ)).mpr hInt
    simp only [RootedCuts.slack,mul_one,Nat.cast_add,Nat.cast_one]
    linarith

/-- At a sufficiently small positive mass, feasibility of the remainder
characterizes the original tight face. -/
lemma RootedCuts.inFace_iff_remainder (N : RootedCuts V E) (w t : ℚ) (p y : E → ℚ)
    (D : ℕ) (hD : 0 < D) (hp : N.scaledFeasible w p)
    (hwi : integralAtScale D w) (hpi : ∀ e, integralAtScale D (p e))
    (ht : 0 < t) (htw : t ≤ w)
    (hstep : t * (Fintype.card E + 1 + N.demand.natAbs : ℕ) ≤ 1/(D:ℚ)) :
    N.inFace w p y ↔ N.scaledFeasible 1 y ∧ N.scaledFeasible (w-t) (fun e => p e-t*y e) := by
  constructor
  · rintro ⟨hy,hface⟩
    refine ⟨hy,sub_nonneg.mpr htw,fun i => ?_⟩
    rw [N.slack_sub_scaled]
    by_cases hi : N.slack w p i = 0
    · simp only [hi,hface i hi,mul_zero,sub_zero,le_rfl]
    · apply sub_nonneg.mpr
      have hpos := lt_of_le_of_ne (hp.2 i) (Ne.symm hi)
      exact ((mul_le_mul_of_nonneg_left (N.slack_unit_le hy i) ht.le).trans hstep).trans
        (reciprocal_le_of_integralAtScale hD hpos (N.slack_integralAtScale D hwi hpi i))
  · rintro ⟨hy,hremain⟩
    refine ⟨hy,fun i hi => le_antisymm ?_ (hy.2 i)⟩
    have hs := hremain.2 i
    rw [N.slack_sub_scaled,hi,zero_sub,neg_nonneg] at hs
    exact nonpos_of_mul_nonpos_right hs ht

end BoundedWeights.Flow
