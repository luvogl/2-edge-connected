module

public import Model
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Sum the local purchase bounds over the open chains and closed cycles. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

universe u
variable {ι : Type u} [DecidableEq ι]

theorem cycleSize_budget (Z : Finset ι) (length : ι → ℕ) (hl : ∀ i ∈ Z, 2 ≤ length i) :
    let v₂ := 2 * (Z.filter (fun i => length i = 2)).card
    let q := ∑ i ∈ Z.filter (fun i => length i ≠ 2), length i
    (∑ i ∈ Z, ((length i : ℝ) + 2)) ≤ 2 * (v₂ : ℕ) + (5 / 3 : ℝ) * (q : ℕ) := by
  let Z₂ := Z.filter (fun i => length i = 2)
  let Z₃ := Z.filter (fun i => length i ≠ 2)
  have heq : Z = Z₂ ∪ Z₃ := by
    ext i
    simp only [Z₂,Z₃,mem_union,mem_filter]
    tauto
  have hd : Disjoint Z₂ Z₃ := disjoint_left.mpr fun _ h h' => (mem_filter.mp h').2 (mem_filter.mp h).2
  have h₂ : (∑ i ∈ Z₂, ((length i : ℝ) + 2)) = 4 * (Z₂.card : ℝ) := by
    calc
      _ = ∑ _i ∈ Z₂, (4 : ℝ) := sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]; norm_num
      _ = _ := by simp [mul_comm]
  have h₃ : (∑ i ∈ Z₃, ((length i : ℝ) + 2)) ≤ (5 / 3 : ℝ) * (∑ i ∈ Z₃, length i : ℕ) := by
    push_cast
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have hb := mem_filter.mp hi
    have h : 3 ≤ length i := by have := hl i hb.1; omega
    have hr : (3 : ℝ) ≤ length i := by exact_mod_cast h
    linarith
  change (∑ i ∈ Z, ((length i : ℝ) + 2)) ≤ 2 * ((2 * Z₂.card : ℕ) : ℝ) + (5 / 3 : ℝ) * (∑ i ∈ Z₃, length i : ℕ)
  have hsum : (∑ i ∈ Z, ((length i : ℝ) + 2)) = (∑ i ∈ Z₂, ((length i : ℝ) + 2)) + ∑ i ∈ Z₃, ((length i : ℝ) + 2) := by
    rw [← sum_union hd,← heq]
  rw [hsum,h₂]
  push_cast at h₃ ⊢
  linarith

theorem paths_cost_sum (k p o q v₂ : ℕ) (Q ordinary saving : ℝ) (hp : k ≤ o+q+v₂+p)
    (hk : o+q+v₂ ≤ k) (ho : ordinary ≤ 2*(o : ℝ) + (5/3 : ℝ)*q + 2*v₂ + 6*p)
    (hs : saving ≤ (19/10 : ℝ)*o + (5/3 : ℝ)*q + 2*v₂ + 14*p + Q/tinyT) :
    ordinary ≤ 2*(k : ℝ) + 14*p ∧ saving ≤ 2*(k : ℝ) - ((k : ℝ)-v₂)/10 + 15*p + Q/tinyT := by
  have hpr : (k : ℝ) ≤ o+q+v₂+p := by exact_mod_cast hp
  have hkr : (o : ℝ)+q+v₂ ≤ k := by exact_mod_cast hk
  have hp0 : 0 ≤ (p : ℝ) := by positivity
  have hq0 : 0 ≤ (q : ℝ) := by positivity
  constructor <;> linarith

end WeightedECSS
