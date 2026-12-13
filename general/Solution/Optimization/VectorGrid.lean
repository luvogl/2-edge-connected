module

public import Solution.Flow.FlowEncodingBounds
public import Solution.Optimization.VectorArithmetic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Bound the common denominator of a vector by its encoded length. -/

public section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace WeightedECSS

open Flow

lemma capacityScale_le_vectorWord {m : ℕ} (p : Fin m → ℚ) :
    capacityScale p ≤ 2^((vectorWord p).length) := by
  simp only [capacityScale,vectorWord,List.length_flatMap,List.map_ofFn,Function.comp_def,List.sum_ofFn]
  rw [← prod_pow_eq_pow_sum]
  apply prod_le_prod
  intro e _
  apply (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [rat_word_length]
  omega

end WeightedECSS
