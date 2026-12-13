module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic

/-! A lexicographic maximizer over the generators is a vertex of their convex hull. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

private theorem lex_support_eq {n : ℕ} {S : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hlex : ∀ z ∈ S, ∀ e, (∀ f : Fin n, f.val < e.val → z f = x f) → z e ≤ x e)
    {ι : Type} [Fintype ι] (w : ι → ℝ) (z : ι → Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i,w i = 1) (hz : ∀ i, z i ∈ S) (hx : ∑ i,w i • z i = x) :
    ∀ i, 0 < w i → z i = x := by
  classical
  have H (k : ℕ) : ∀ i, 0 < w i → ∀ e : Fin n, e.val < k → z i e = x e := by
    induction k with
    | zero => intro i _ e he; exact (Nat.not_lt_zero e.val he).elim
    | succ k ih =>
      intro i hi e he
      by_cases he' : e.val < k
      · exact ih i hi e he'
      have hek : e.val = k := by omega
      have hAll (j : ι) (hj : 0 < w j) : z j e ≤ x e :=
        hlex (z j) (hz j) e (fun f hf => ih j hj f (hek ▸ hf))
      have hweak (j : ι) : w j * z j e ≤ w j * x e := by
        by_cases hj : 0 < w j
        · exact mul_le_mul_of_nonneg_left (hAll j hj) (hw j)
        · simp only [le_antisymm (le_of_not_gt hj) (hw j),zero_mul,le_rfl]
      have hsum : ∑ j,w j*z j e = ∑ j,w j*x e := by
        rw [← sum_mul,hs,one_mul]
        have h := congrFun hx e
        simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h
      by_contra hn
      have hStrict := mul_lt_mul_of_pos_left (lt_of_le_of_ne (hAll i hi) hn) hi
      have h := sum_lt_sum (fun j (_ : j ∈ (univ : Finset ι)) => hweak j) ⟨i,mem_univ _,hStrict⟩
      exact h.ne hsum
  intro i hi
  funext e
  exact H n i hi e e.isLt

theorem extreme_of_lex_generators {n : ℕ} {S : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : x ∈ convexHull ℝ S)
    (hlex : ∀ z ∈ S, ∀ e, (∀ f : Fin n, f.val < e.val → z f = x f) → z e ≤ x e) :
    x ∈ (convexHull ℝ S).extremePoints ℝ := by
  classical
  refine mem_extremePoints.mpr ⟨hx,?_⟩
  intro p hp q hq hseg
  obtain ⟨ι,_,u,y,hu,hu₁,hy,hp⟩ := mem_convexHull_iff_exists_fintype.mp hp
  obtain ⟨κ,_,v,z,hv,hv₁,hz,hq⟩ := mem_convexHull_iff_exists_fintype.mp hq
  obtain ⟨a,b,ha,hb,hab,hx'⟩ := hseg
  let w : ι ⊕ κ → ℝ := Sum.elim (fun i => a*u i) (fun j => b*v j)
  let t : ι ⊕ κ → Fin n → ℝ := Sum.elim y z
  have hw (i : ι ⊕ κ) : 0 ≤ w i := by
    cases i with
    | inl i => exact mul_nonneg ha.le (hu i)
    | inr i => exact mul_nonneg hb.le (hv i)
  have ht (i : ι ⊕ κ) : t i ∈ S := by cases i <;> first | exact hy _ | exact hz _
  have hs : ∑ i,w i = 1 := by
    rw [Fintype.sum_sum_type]
    simp only [w,Sum.elim_inl,Sum.elim_inr,← mul_sum,hu₁,hv₁,mul_one,hab]
  have hwx : ∑ i,w i • t i = x := by
    rw [Fintype.sum_sum_type]
    simp only [w,t,Sum.elim_inl,Sum.elim_inr,mul_smul,← smul_sum,hp,hq,hx']
  have he := lex_support_eq hlex w t hw hs ht hwx
  have hpu (i : ι) (hi : 0 < u i) : y i = x := he (.inl i) (mul_pos ha hi)
  have hqv (i : κ) (hi : 0 < v i) : z i = x := he (.inr i) (mul_pos hb hi)
  have hb (s : Type) [Fintype s] (f : s → ℝ) (p : s → Fin n → ℝ)
      (hf : ∀ i, 0 ≤ f i) (hf₁ : ∑ i,f i = 1) (hp : ∀ i, 0 < f i → p i = x) :
      ∑ i,f i • p i = x := by
    calc
      _ = ∑ i,f i • x := sum_congr rfl fun i _ => by
        by_cases hi : 0 < f i
        · rw [hp i hi]
        · rw [le_antisymm (le_of_not_gt hi) (hf i),zero_smul,zero_smul]
      _ = _ := by rw [← sum_smul,hf₁,one_smul]
  exact ⟨hp.symm.trans (hb ι u y hu hu₁ hpu),hq.symm.trans (hb κ v z hv hv₁ hqv)⟩

end WeightedECSS
