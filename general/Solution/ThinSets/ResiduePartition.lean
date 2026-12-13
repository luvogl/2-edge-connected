module

public import Model
import Solution.ThinSets.Ratio
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Choose the cheapest residue class of exceptional up-links. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace WeightedECSS

open Graph

/-- Given the candidate partitions from the dependency graph, averaging pays for the exceptions. -/
theorem decomposition_of_residue_partitions (G : Graph) (K : ℚ) (hK : 0 < K) (hK' : K ≤ 1/100) (T : Edges G)
    (U W : Finset (Edges G))
    (label : Edges G → Fin (thinness K)) (parts : Fin (thinness K) → Finset (Finset (Edges G)))
    (hparts : ∀ i, (parts i).biUnion id = W ∧
      (∀ C ∈ parts i, C.Nonempty ∧ G.thin T (thinness K) C) ∧
      (∀ C ∈ parts i, ∀ D ∈ parts i, C ≠ D → Disjoint C D) ∧
      ∀ P ∈ U, label P ≠ i → P ∈ (parts i).biUnion (G.drop U)) :
    ∃ blocks : Finset (Finset (Edges G)), blocks.biUnion id = W ∧
      (∀ C ∈ blocks, C.Nonempty ∧ G.thin T (thinness K) C) ∧
      (∀ C ∈ blocks, ∀ D ∈ blocks, C ≠ D → Disjoint C D) ∧
      G.familyPrice T (U \ blocks.biUnion (G.drop U)) ≤ alpha K * G.familyPrice T U := by
  classical
  let b := thinness K
  let price (i : Fin b) := G.familyPrice T (U.filter (fun P => label P = i))
  have hb : 0 < b := thinness_pos hK hK'
  have hn : (univ : Finset (Fin b)).Nonempty := ⟨⟨0,hb⟩,mem_univ _⟩
  obtain ⟨i,_,hmin⟩ := exists_min_image (univ : Finset (Fin b)) price hn
  have hprice : (∑ j : Fin b, price j) = G.familyPrice T U :=
    sum_fiberwise _ label (G.shadowPrice T)
  have hsum : (b : ℚ) * price i ≤ G.familyPrice T U := by
    have h : (∑ _ : Fin b, price i) ≤ ∑ j : Fin b, price j := sum_le_sum hmin
    simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,hprice] using h
  have hη : 0 < alpha K := alpha_pos hK hK'
  have hmult : 1 ≤ (b : ℚ)*alpha K := (div_le_iff₀ hη).mp (Nat.le_ceil (1/alpha K))
  have hpos : 0 ≤ price i := familyPrice_nonneg G T _
  have hbound : price i ≤ alpha K * G.familyPrice T U := by
    calc
      _ = 1*price i := by rw [one_mul]
      _ ≤ ((b : ℚ)*alpha K)*price i := mul_le_mul_of_nonneg_right hmult hpos
      _ = alpha K*((b : ℚ)*price i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum hη.le
  obtain ⟨hc,hthin,hdisj,hkeep⟩ := hparts i
  refine ⟨parts i,hc,hthin,hdisj,(familyPrice_mono G ?_).trans hbound⟩
  intro P hP
  obtain ⟨hU,hnot⟩ := mem_sdiff.mp hP
  exact mem_filter.mpr ⟨hU,by by_contra h; exact hnot (hkeep P hU h)⟩

end WeightedECSS
