module

public import Solution.Optimization.ExactLP.Imports

/-! # A dimension bound for greedy subtraction in a rational cone -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private def coneTightSpace {R M : Type*} [AddCommGroup M] [Module ℚ M]
    (rows : R → M →ₗ[ℚ] ℚ) (point : M) : Submodule ℚ M :=
  ⨅ r : {r // rows r point = 0}, LinearMap.ker (rows r.val)

private theorem mem_cone_tight_space {R M : Type*} [AddCommGroup M] [Module ℚ M]
    (rows : R → M →ₗ[ℚ] ℚ) (point direction : M) :
    direction ∈ coneTightSpace rows point ↔ ∀ r, rows r point = 0 → rows r direction = 0 := by
  rw [coneTightSpace, Submodule.mem_iInf]
  exact ⟨fun h r hr => h ⟨r, hr⟩, fun h r => h r.val r.property⟩

private theorem cone_tight_space_lt {R M : Type*} [AddCommGroup M] [Module ℚ M]
    (rows : R → M →ₗ[ℚ] ℚ) (initial next : M)
    (hKeep : ∀ r, rows r initial = 0 → rows r next = 0)
    (hNew : ∃ r, rows r initial ≠ 0 ∧ rows r next = 0) :
    coneTightSpace rows next < coneTightSpace rows initial := by
  have hLe : coneTightSpace rows next ≤ coneTightSpace rows initial := by
    intro direction hd
    exact (mem_cone_tight_space _ _ _).mpr fun r hr =>
      (mem_cone_tight_space _ _ _).mp hd r (hKeep r hr)
  refine lt_of_le_of_ne hLe fun hEq => ?_
  obtain ⟨r, hr, hNext⟩ := hNew
  have hInitial : initial ∈ coneTightSpace rows initial :=
    (mem_cone_tight_space _ _ _).mpr fun _ h => h
  rw [← hEq] at hInitial
  exact hr ((mem_cone_tight_space _ _ _).mp hInitial r hNext)

/-- Subtract a supported ray until the first new row becomes tight. The
coefficient is an exact ratio of that row's two evaluations. -/
private theorem cone_peel_maximum {R M : Type*} [Fintype R] [AddCommGroup M] [Module ℚ M]
    (rows : R → M →ₗ[ℚ] ℚ) (point direction : M)
    (hx : ∀ r, 0 ≤ rows r point) (hd : ∀ r, 0 ≤ rows r direction)
    (hFace : direction ∈ coneTightSpace rows point)
    (hLimit : ∃ r, 0 < rows r direction) :
    ∃ (t : ℚ) (hit : R), 0 < t ∧ 0 < rows hit direction ∧
      t = rows hit point / rows hit direction ∧
      (∀ s : ℚ, (∀ r, 0 ≤ rows r (point - s • direction)) ↔ s ≤ t) ∧
      coneTightSpace rows (point - t • direction) < coneTightSpace rows point := by
  classical
  let limiting := univ.filter fun r => 0 < rows r direction
  let ratio (r : R) := rows r point / rows r direction
  have hNonempty : limiting.Nonempty := by
    obtain ⟨r, hr⟩ := hLimit
    exact ⟨r, mem_filter.mpr ⟨mem_univ _, hr⟩⟩
  obtain ⟨hit, hh, hMin⟩ := exists_min_image limiting ratio hNonempty
  let t := ratio hit
  have hdHit : 0 < rows hit direction := (mem_filter.mp hh).2
  have hxHit : 0 < rows hit point := (hx hit).lt_of_ne fun he =>
    hdHit.ne' ((mem_cone_tight_space _ _ _).mp hFace hit he.symm)
  have hPos : 0 < t := div_pos hxHit hdHit
  have hEval (s : ℚ) (r : R) : rows r (point - s • direction) = rows r point - s * rows r direction := by
    rw [map_sub, map_smul, smul_eq_mul]
  have hTight : rows hit (point - t • direction) = 0 := by
    rw [hEval]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hdHit.ne').symm
  refine ⟨t, hit, hPos, hdHit, rfl, ?_, ?_⟩
  · intro s
    constructor
    · intro h
      have hs := h hit
      rw [hEval, sub_nonneg] at hs
      exact (le_div_iff₀ hdHit).mpr hs
    · intro hs r
      rw [hEval, sub_nonneg]
      by_cases hr : 0 < rows r direction
      · exact (le_div_iff₀ hr).mp (hs.trans (hMin r (mem_filter.mpr ⟨mem_univ _, hr⟩)))
      · rw [le_antisymm (not_lt.mp hr) (hd r), mul_zero]
        exact hx r
  · refine cone_tight_space_lt rows point _ (fun r hr => ?_) ⟨hit, hxHit.ne', hTight⟩
    rw [hEval, hr, (mem_cone_tight_space _ _ _).mp hFace r hr, mul_zero, sub_self]

end BoundedWeights.ExactLP
