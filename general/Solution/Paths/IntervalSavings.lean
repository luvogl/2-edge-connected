module

public import Solution.Paths.IntervalCover
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-! A dense minimal cover of the alternating chain contains many intervals of length three. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

universe u
variable {ι : Type u} [DecidableEq ι]

private theorem telescoping_two (s : ℕ → ℤ) (k : ℕ) :
    ∑ i ∈ range k, (s (i+2) - s i) = s k + s (k+1) - s 0 - s 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; ring

theorem minimalIntervals.long_count {lo hi : ι → ℕ} {Y : Finset ι} (hY : minimalIntervals lo hi Y)
    (n : ℕ) (hN : Y.card ≤ n) (hlen : ∀ a ∈ Y, 3 ≤ hi a - lo a) (hEnd : ∀ a ∈ Y, hi a ≤ 2*n - 1) :
    (Y.filter fun a => 3 < hi a - lo a).card ≤ 4*(n-Y.card) + 8 := by
  classical
  let long := Y.filter fun a => 3 < hi a - lo a
  by_cases hsmall : Y.card ≤ 2
  · have hc : long.card ≤ Y.card := card_le_card (filter_subset _ _)
    change long.card ≤ _
    omega
  let _ : LinearOrder Y := LinearOrder.lift' (fun a : Y => lo a.val) (by
    intro a b h
    exact Subtype.ext (hY.lo_injective a.property b.property h))
  let o := (univ : Finset Y).orderEmbOfFin (show (univ : Finset Y).card = Y.card by simp)
  let s (i : ℕ) : ℤ := if h : i < Y.card then lo (o ⟨i,h⟩).val else 0
  let L (a : Y) : ℤ := if 3 < hi a.val - lo a.val then 1 else 0
  let count (i : ℕ) : ℤ := if h : i < Y.card then L (o ⟨i,h⟩) else 0
  let k := Y.card - 2
  have hk : k+2 = Y.card := by omega
  have hs₀ (i : ℕ) : 0 ≤ s i := by unfold s; split <;> positivity
  have hs₁ (i : ℕ) : s i ≤ (2*n - 1 : ℤ) := by
    have hn : 1 ≤ n := by omega
    unfold s
    split
    · rename_i h
      have ha := (o ⟨i,h⟩).property
      have ht := hY.lo_lt_hi ha
      have hE := hEnd _ ha
      omega
    · omega
  have hc₁ (i : ℕ) : count i ≤ 1 := by unfold count L; split <;> first | split <;> omega | omega
  have hcount : (∑ i ∈ range Y.card, count i) = (long.card : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    have heq : ∀ i : Fin Y.card, count i.val = L (o i) := fun i => by simp [count,i.isLt]
    simp only [heq]
    have hmap : (univ : Finset (Fin Y.card)).image o = (univ : Finset Y) := by
      ext a
      simp only [mem_image,mem_univ,true_and,iff_true]
      obtain ⟨i,hi⟩ := ((univ : Finset Y).orderIsoOfFin (show (univ : Finset Y).card = Y.card by simp)).surjective
        ⟨a,mem_univ a⟩
      exact ⟨i,congrArg Subtype.val hi⟩
    rw [← sum_image o.injective.injOn, hmap]
    unfold L
    rw [sum_coe_sort Y (fun a => if 3 < hi a-lo a then (1:ℤ) else 0), ← sum_filter]
    simp [long]
  have hgap (i : ℕ) (hi' : i ∈ range k) : count i + 4 ≤ s (i+2) - s i := by
    have hh := mem_range.mp hi'
    have h₀ : i < Y.card := by omega
    have h₁ : i+1 < Y.card := by omega
    have h₂ : i+2 < Y.card := by omega
    let a := o ⟨i,h₀⟩
    let b := o ⟨i+1,h₁⟩
    let c := o ⟨i+2,h₂⟩
    have hlt : lo a.val < lo b.val := o.strictMono (show (⟨i,h₀⟩ : Fin Y.card) < ⟨i+1,h₁⟩ by simp)
    have hlt' : lo b.val < lo c.val := o.strictMono (show (⟨i+1,h₁⟩ : Fin Y.card) < ⟨i+2,h₂⟩ by simp)
    have hg := hY.gap a.property b.property c.property hlt hlt'
    have hlen' := hlen _ a.property
    simp only [count,s,dite_eq_left h₀,dite_eq_left h₂]
    change L a + 4 ≤ (lo c.val : ℤ) - (lo a.val : ℤ)
    by_cases h : 3 < hi a.val - lo a.val <;> simp only [L,h,ite_true,ite_false] <;> omega
  have hsum : (∑ i ∈ range k, count i) + 4*k ≤ 2 * (2*n - 1 : ℤ) := by
    calc
      _ = ∑ i ∈ range k, (count i + 4) := by rw [sum_add_distrib, sum_const]; simp [mul_comm]
      _ ≤ ∑ i ∈ range k, (s (i+2) - s i) := sum_le_sum hgap
      _ ≤ _ := by rw [telescoping_two]; linarith [hs₁ k,hs₁ (k+1),hs₀ 0,hs₀ 1]
  have htotal : (∑ i ∈ range k, count i) + count k + count (k+1) = (long.card : ℤ) := by
    rw [← hcount, ← hk,show k+2 = (k+1)+1 by omega,sum_range_succ,sum_range_succ]
  have hbound : (long.card : ℤ) ≤ 4*((n : ℤ)-Y.card) + 8 := by
    have hk' : (k : ℤ)+2 = Y.card := by exact_mod_cast hk
    linarith [hc₁ k,hc₁ (k+1)]
  change long.card ≤ _
  exact_mod_cast (show (long.card : ℤ) ≤ ((4*(n-Y.card)+8 : ℕ) : ℤ) by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hN,Nat.cast_ofNat] using hbound)

end WeightedECSS
