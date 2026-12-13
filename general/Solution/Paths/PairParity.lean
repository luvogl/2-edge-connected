module

public import Solution.Paths.ConsecutivePairs
import Mathlib.Tactic

/-! A selected pair starts after an even number of preceding occupied positions in its run. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

@[expose] def appendPairParity (b : Bool) (occupied : Bool) : Bool := if occupied then !b else false

@[expose] def prefixPairParity (S : Finset ℕ) (i k : ℕ) : Bool :=
  ((List.range' i (k-i)).map fun p => decide (p ∈ S)).foldl appendPairParity false

private theorem prefixPairParity_skip_one {S : Finset ℕ} {i k : ℕ} (hk : i+1 ≤ k) (hi : i ∉ S) :
    prefixPairParity S i k = prefixPairParity S (i+1) k := by
  unfold prefixPairParity
  rw [show k-i = k-(i+1)+1 by omega,List.range'_succ]
  simp [hi,appendPairParity]

private theorem prefixPairParity_skip_two {S : Finset ℕ} {i k : ℕ} (hk : i+2 ≤ k)
    (hi : i+1 ∉ S ∨ (i ∈ S ∧ i+1 ∈ S)) :
    prefixPairParity S i k = prefixPairParity S (i+2) k := by
  unfold prefixPairParity
  rw [show k-i = (k-(i+2)+1)+1 by omega,List.range'_succ,List.map_cons,List.foldl_cons,
    List.range'_succ,List.map_cons,List.foldl_cons]
  rcases hi with h | ⟨hl,hr⟩
  · simp [appendPairParity,h,Nat.add_assoc]
  · simp [appendPairParity,hl,hr,Nat.add_assoc]

theorem mem_pairStarts_iff (S : Finset ℕ) (i n k : ℕ) :
    k ∈ pairStarts S i n ↔ i ≤ k ∧ k+1 < i+n ∧ k ∈ S ∧ k+1 ∈ S ∧ prefixPairParity S i k = false := by
  induction n using Nat.strong_induction_on generalizing i
  rename_i n ih
  match n with
  | 0 => simp only [pairStarts,notMem_empty,false_iff]; omega
  | 1 => simp only [pairStarts,notMem_empty,false_iff]; omega
  | n+2 =>
    by_cases h : i ∈ S ∧ i+1 ∈ S
    · simp only [pairStarts,ite_eq_left h,mem_insert,ih n (show n < n+2 by omega) (i+2)]
      by_cases hlt : k < i+2
      · have hb : k < i ∨ k = i ∨ k = i+1 := by omega
        rcases hb with hh | hh | hh
        · have hs : ¬ i ≤ k := by omega
          have hs' : ¬ i+2 ≤ k := by omega
          simp [hh.ne,hs,hs']
        · subst k
          simp [h,prefixPairParity,show i+1 < i+(n+2) by omega]
        · subst k
          have hx : ¬ i+2 ≤ i+1 := by omega
          simp [hx,h,prefixPairParity,show i+1-i=1 by omega,List.range'_succ,appendPairParity]
      · rw [prefixPairParity_skip_two (by omega) (Or.inr h)]
        have hne : k ≠ i := by omega
        simp only [hne,false_or,show i+2 ≤ k by omega,show i ≤ k by omega,true_and,
          show i+2+n = i+(n+2) by omega]
    · simp only [pairStarts,ite_eq_right h,ih (n+1) (show n+1 < n+2 by omega) (i+1)]
      by_cases hlt : k < i+1
      · have hh : k ≤ i := by omega
        rcases lt_or_eq_of_le hh with hh | hh
        · simp [show ¬ i ≤ k by omega,show ¬ i+1 ≤ k by omega]
        · subst k
          simp [show ¬ i+1 ≤ i by omega,prefixPairParity]
          exact fun hl hr => h ⟨hl,hr⟩
      · have hlow : i+1 ≤ k := by omega
        have hp (hk : k ∈ S) : prefixPairParity S i k = prefixPairParity S (i+1) k := by
          by_cases hi : i ∈ S
          · have hn : i+1 ∉ S := fun hs => h ⟨hi,hs⟩
            have hne : k ≠ i+1 := fun hh => hn (hh ▸ hk)
            exact (prefixPairParity_skip_two (by omega) (Or.inl hn)).trans
              (prefixPairParity_skip_one (by omega : (i+1)+1 ≤ k) hn).symm
          · exact prefixPairParity_skip_one hlow hi
        by_cases hk : k ∈ S
        · simp only [hp hk, hlow,show i ≤ k by omega,true_and, show i+1+(n+1) = i+(n+2) by omega]
        · simp [hk]

end WeightedECSS
