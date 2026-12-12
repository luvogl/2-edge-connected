module

public import Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Bisection with binary integers for the interval endpoints. -/

public section
set_option autoImplicit false

namespace BoundedWeights

structure DyadicInterval where
  lower : ℕ
  scale : ℕ

namespace DyadicInterval

@[expose] def start : DyadicInterval := ⟨0,1⟩

@[expose] def midpoint (s : DyadicInterval) : ℚ := ((s.lower : ℚ) + 1) / s.scale

@[expose] def upper (s : DyadicInterval) : ℚ := ((s.lower : ℚ) + 2) / s.scale

@[expose] def contains (s : DyadicInterval) (x : ℚ) : Prop :=
  (s.lower : ℚ) / s.scale ≤ x ∧ x < s.upper

@[expose] def step (s : DyadicInterval) (below : Bool) : DyadicInterval :=
  ⟨2 * s.lower + if below then 0 else 2, 2 * s.scale⟩

@[expose] def search (x : ℚ) : ℕ → DyadicInterval
  | 0 => start
  | k+1 => let s := search x k; s.step (decide (x < s.midpoint))

theorem step_contains (s : DyadicInterval) (hs : 0 < s.scale) (x : ℚ) (hx : s.contains x) :
    (s.step (decide (x < s.midpoint))).contains x := by
  have hn : (s.scale : ℚ) ≠ 0 := by exact_mod_cast hs.ne'
  by_cases h : x < s.midpoint
  · simp only [step,decide_eq_true h,ite_true,add_zero,contains,upper,Nat.cast_mul,Nat.cast_ofNat]
    have hl : 2 * (s.lower : ℚ) / (2 * s.scale) = (s.lower : ℚ) / s.scale := by field_simp
    have hu : (2 * (s.lower : ℚ) + 2) / (2 * s.scale) = s.midpoint := by
      unfold midpoint
      field_simp
    rw [hl,hu]
    exact ⟨hx.1,h⟩
  · simp only [step,decide_eq_false h,Bool.false_eq_true,ite_false,contains,upper,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    have hl : (2 * (s.lower : ℚ) + 2) / (2 * s.scale) = s.midpoint := by
      unfold midpoint
      field_simp
    have hu : (2 * (s.lower : ℚ) + 2 + 2) / (2 * s.scale) = s.upper := by
      unfold upper
      field_simp
      ring
    rw [hl,hu]
    exact ⟨le_of_not_gt h,hx.2⟩

lemma search_scale (x : ℚ) (k : ℕ) : (search x k).scale = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [search,step,ih,pow_succ']

theorem search_contains (x : ℚ) (hx : 0 ≤ x ∧ x < 2) (k : ℕ) : (search x k).contains x := by
  induction k with
  | zero => simpa only [search,start,contains,upper,Nat.cast_zero,Nat.cast_one,zero_div,div_one,zero_add] using hx
  | succ k ih => exact step_contains _ (by rw [search_scale]; positivity) _ ih

theorem search_upper (x : ℚ) (hx : 0 ≤ x ∧ x < 2) (k : ℕ) :
    x < (search x k).upper ∧ (search x k).upper ≤ x + 2 / (2:ℚ)^k := by
  let s := search x k
  have h := search_contains x hx k
  have hn : (s.scale : ℚ) = (2:ℚ)^k := by exact_mod_cast search_scale x k
  refine ⟨h.2,?_⟩
  change s.upper ≤ x + 2 / (2:ℚ)^k
  rw [upper,add_div,← hn]
  exact add_le_add_left h.1 _

end DyadicInterval
end BoundedWeights
