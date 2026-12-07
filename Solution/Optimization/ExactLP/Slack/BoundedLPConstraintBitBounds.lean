module

public import Solution.Optimization.ExactLP.Slack.BoundedLPBitBounds
import all Solution.Optimization.ExactLP.Slack.BoundedLPBitBounds
import all Solution.Optimization.ExactLP.Slack.BoundedLPVertices
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # Bit bounds independent of the number of LP constraints -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open scoped Matrix

/-- A spanning family of at most one row per column retains the solution
and the trivial kernel of a determining system. -/
private theorem restrict_determining_system {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) (x : Fin n → ℚ)
    (hx : (M.map (Int.cast : ℤ → ℚ)) *ᵥ x = fun i => (b i : ℚ))
    (hKer : ∀ d : Fin n → ℚ, (M.map (Int.cast : ℤ → ℚ)) *ᵥ d = 0 → d = 0) :
    ∃ (k : ℕ) (index : Fin k → Fin m), k ≤ n ∧
      let selected : Matrix (Fin k) (Fin n) ℚ := Matrix.of fun i j => (M (index i) j : ℚ)
      selected *ᵥ x = (fun i => (b (index i) : ℚ)) ∧
      ∀ d : Fin n → ℚ, selected *ᵥ d = 0 → d = 0 := by
  let row (i : Fin m) : Fin n → ℚ := (M.map (Int.cast : ℤ → ℚ)) i
  obtain ⟨κ, a, ha, hSpan, hLin⟩ := exists_linearIndependent' ℚ row
  let : Finite κ := Finite.of_injective a ha
  let := Fintype.ofFinite κ
  let index := a ∘ (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ, index, ?_, ?_, ?_⟩
  · simpa only [Module.finrank_pi, Fintype.card_fin] using hLin.fintype_card_le_finrank
  · funext i
    exact congrFun hx (index i)
  · intro d hd
    apply hKer d
    funext i
    change row i ⬝ᵥ d = 0
    have hMem : row i ∈ Submodule.span ℚ (Set.range (row ∘ a)) := by
      rw [hSpan]
      exact Submodule.subset_span (Set.mem_range_self i)
    refine Submodule.span_induction (p := fun v _ => v ⬝ᵥ d = 0) ?_ ?_ ?_ ?_ hMem
    · rintro _ ⟨j, rfl⟩
      have hRow : row (index ((Fintype.equivFin κ) j)) ⬝ᵥ d = 0 :=
        congrFun hd ((Fintype.equivFin κ) j)
      simpa only [index, Function.comp_apply, Equiv.symm_apply_apply] using hRow
    · exact zero_dotProduct d
    · intro v w _ _ hv hw
      rw [add_dotProduct, hv, hw, add_zero]
    · intro c v _ hv
      rw [smul_dotProduct, hv, smul_zero]

/-- The bit length of a determined point depends on the number of variables
and on the bits of each row. The row count may be exponentially large. -/
private theorem matrix_lp_determined_fraction_bounds_of_entry_bound {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (x : Fin n → ℚ)
    (hx : matrixLPDetermined A b x) (L : ℕ) (hn : n ≤ L)
    (hA : ∀ i j, (A i j).den ≤ 2 ^ L ∧ (A i j).num.natAbs ≤ 2 ^ L)
    (hb : ∀ i, (b i).den ≤ 2 ^ L ∧ (b i).num.natAbs ≤ 2 ^ L) :
    ∀ j, (x j).den ≤ 2 ^ listedLPPrecision L ∧ (x j).num.natAbs ≤ 2 ^ listedLPPrecision L := by
  obtain ⟨M, rhs, hM, hRhs, hEq, hKer⟩ := tight_integer_lp_system A b x hx (2 ^ L) hA hb
  obtain ⟨k, index, hk, hSelected, hSelectedKer⟩ := restrict_determining_system M rhs x hEq hKer
  let selected : Matrix (Fin k) (Fin n) ℤ := Matrix.of fun i j => M (index i) j
  have hBounds := determined_int_system_fraction_bounds selected (fun i => rhs (index i)) x
    ((2 ^ L) ^ (n + 2)) (fun i j => hM (index i) j) (fun i => hRhs (index i)) hSelected hSelectedKer
  have hDet := determinant_bound_le_power_of_wire_length k n L (hk.trans hn) hn
  exact fun j => ⟨(hBounds j).1.trans hDet, (hBounds j).2.trans hDet⟩

end BoundedWeights.ExactLP
