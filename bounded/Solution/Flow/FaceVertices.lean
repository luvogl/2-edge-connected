module

public import Solution.Flow.ScaledCuts
import Solution.Flow.LaminarBalances
import Mathlib.Tactic.Linarith

/-! A lexicographically maximal point on a tight rooted cut face is integral. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.Flow

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

omit [Fintype V] in
lemma RootedCuts.slack_translate (N : RootedCuts V E) (w t : ℚ) (p d : E → ℚ) (i : N.Row) :
    N.slack w (fun e => p e + t * d e) i = N.slack w p i + t * N.slack 0 d i := by
  rcases i with (e | e) | U
  · rfl
  · simp only [RootedCuts.slack,zero_sub,mul_neg]
    ring
  · simp only [RootedCuts.slack,directedCutValue_add_scaled,mul_zero,sub_zero]
    ring

lemma RootedCuts.lexFace_integral (N : RootedCuts V E) {w : ℚ} {p y : E → ℚ}
    (hf : N.inFace w p y) (order : E → ℕ)
    (hLex : ∀ z, N.inFace w p z → ∀ e, (∀ f, order f < order e → z f = y f) → z e ≤ y e) :
    ∀ e, y e = 0 ∨ y e = 1 := by
  classical
  by_contra! h
  obtain ⟨a,h0,h1⟩ := h
  have hbox := RootedCuts.scaledFeasible_box hf.1
  have hcut : ∀ U : Finset V, U.Nonempty → N.root ∉ U → (N.demand : ℚ) ≤ BoundedWeights.directedCutValue N.tail N.head y U := by
    intro U hU hr
    simpa only [mul_one] using RootedCuts.scaledFeasible_cut hf.1 hU hr
  have hFrac : ∃ e, 0 < y e ∧ y e < 1 :=
    ⟨a,lt_of_le_of_ne (hbox a).1 h0.symm,lt_of_le_of_ne (hbox a).2 h1⟩
  obtain ⟨d,hdBox,hdNonzero,hdCut⟩ := fractional_rooted_cut_direction N.tail N.head N.root N.demand y hbox hcut hFrac
  let support := univ.filter fun e => d e ≠ 0
  have hSup : support.Nonempty := by
    obtain ⟨e,he⟩ := hdNonzero
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  obtain ⟨first,hFirst,hMin⟩ := exists_min_image support order hSup
  have hdFirst := (mem_filter.mp hFirst).2
  let s : ℚ := if 0 < d first then 1 else -1
  let v (e : E) := s * d e
  have hFirstPos : 0 < v first := by
    by_cases hd : 0 < d first
    · simpa only [v,s,ite_eq_left hd,one_mul] using hd
    · simpa only [v,s,ite_eq_right hd,neg_mul,one_mul,neg_pos] using lt_of_le_of_ne (le_of_not_gt hd) hdFirst
  have hTight (i : N.Row) (hi : N.slack 1 y i = 0) : N.slack 0 v i = 0 := by
    rcases i with (e | e) | ⟨U,hU,hr⟩
    · change y e = 0 at hi
      simp [RootedCuts.slack,v,hdBox e (Or.inl hi)]
    · have h1 : y e = 1 := (sub_eq_zero.mp hi).symm
      simp [RootedCuts.slack,v,hdBox e (Or.inr h1)]
    · have h0 : BoundedWeights.directedCutValue N.tail N.head y U = N.demand := by
        exact (sub_eq_zero.mp hi).trans (mul_one _)
      have hEq := hdCut U hU hr h0
      have hScale : BoundedWeights.directedCutValue N.tail N.head v U = s * BoundedWeights.directedCutValue N.tail N.head d U := by
        unfold BoundedWeights.directedCutValue
        rw [mul_sum]
        exact sum_congr rfl fun e _ => by split <;> simp_all [v]
      simp [RootedCuts.slack,hScale,hEq]
  have hneg : ∃ i : N.Row, N.slack 0 v i < 0 := by
    exact ⟨.inl (.inr first),sub_neg.mpr hFirstPos⟩
  obtain ⟨t,ht,hNonneg,hKeep,_⟩ := finite_slack_step (N.slack 1 y) (N.slack 0 v) hf.1.2 hTight hneg
  let z (e : E) := y e + t * v e
  have hz : N.inFace w p z := by
    refine ⟨⟨zero_le_one,?_⟩,?_⟩
    · intro i
      simpa only [z,N.slack_translate] using hNonneg i
    · intro i hi
      simpa only [z,N.slack_translate] using hKeep i (hf.2 i hi)
  have hearly (e : E) (he : order e < order first) : z e = y e := by
    have hzero : d e = 0 := by
      by_contra hzero
      exact (not_le_of_gt he) (hMin e (mem_filter.mpr ⟨mem_univ _,hzero⟩))
    simp [z,v,hzero]
  have hBound := hLex z hz first hearly
  change y first + t * v first ≤ y first at hBound
  linarith only [hBound,mul_pos ht hFirstPos]

/-- The face remains feasible at its normalized point. Primitive cut
integrality then supplies a zero-one point in the same face. -/
lemma RootedCuts.exists_integral_face (N : RootedCuts V E) (w : ℚ) (p : E → ℚ) (hw : 0 < w)
    (hp : N.scaledFeasible w p) : ∃ y, N.inFace w p y ∧ ∀ e, y e = 0 ∨ y e = 1 := by
  let x (e : E) := p e / w
  have hx := N.normalize_inFace w p hw hp
  have hCut (U : Finset V) (hU : U.Nonempty) (hr : N.root ∉ U) :
      (N.demand : ℚ) ≤ BoundedWeights.directedCutValue N.tail N.head x U := by
    simpa only [mul_one] using RootedCuts.scaledFeasible_cut hx.1 hU hr
  obtain ⟨y,hy,hb,hyCut,hyFace,_⟩ := integral_rooted_cut_point_in_face N.tail N.head N.root N.demand x
    (fun _ => 0) (RootedCuts.scaledFeasible_box hx.1) hCut
  refine ⟨y,⟨(N.scaledFeasible_iff 1 y).mpr ⟨zero_le_one,?_,?_⟩,?_⟩,hy⟩
  · intro e
    rcases hy e with he | he <;> simp [he]
  · simpa only [mul_one] using hyCut
  · intro i hi
    have hx0 := hx.2 i hi
    rcases i with (e | e) | ⟨U,hU,hr⟩
    · exact (hb e (Or.inl hx0)).trans hx0
    · have h1 : x e = 1 := (sub_eq_zero.mp hx0).symm
      exact sub_eq_zero.mpr ((hb e (Or.inr h1)).trans h1).symm
    · have h0 : BoundedWeights.directedCutValue N.tail N.head x U = N.demand := (sub_eq_zero.mp hx0).trans (mul_one _)
      exact sub_eq_zero.mpr ((hyFace U hU hr h0).trans (mul_one _).symm)

end BoundedWeights.Flow
