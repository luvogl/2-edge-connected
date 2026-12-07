module

public import Solution.Optimization.ExactLP.TerminalCover.MatchingTightDirections
import all Solution.Optimization.ExactLP.TerminalCover.MatchingPeelBounds
import all Solution.Optimization.ExactLP.TerminalCover.MatchingTightDirections
import all Solution.Optimization.ExactLP.WordEncoding
import Solution.Optimization.ExactLP.Imports

/-! # The first boundary reached by a tight matching direction -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

noncomputable section
open Classical

private theorem matching_direction_has_negative_edge {V E : Type*} [Fintype E] (ends : E → V × V)
    (hn : ∀ e, (ends e).1 ≠ (ends e).2) (d : Option E → ℚ) (hd : MatchingDegreeDirection ends d)
    (hNonzero : d ≠ 0) : ∃ e, d (some e) < 0 := by
  by_contra! h
  apply hNonzero
  funext i
  cases i with
  | none => exact hd.1
  | some e =>
    have hMem : e ∈ matchingCut ends {(ends e).1} :=
      (matchingCut_singleton_mem ends hn _ _).mpr (Or.inl rfl)
    exact (sum_eq_zero_iff_of_nonneg (fun i _ => h i)).mp (hd.2 (ends e).1) e hMem

private theorem matching_direction_row_eval {V E : Type*} [Fintype E] (ends : E → V × V)
    (z d : Option E → ℚ) (r : MatchingConeRow V E) (s : ℚ) :
    matchingConeRows ends r (z + s • d) = matchingConeRows ends r z - s * (-matchingConeRows ends r d) := by
  rw [map_add, map_smul, smul_eq_mul]
  ring

private theorem matching_direction_keeps_tight_rows {V E : Type*} [Fintype E] (ends : E → V × V)
    (z d : Option E → ℚ) (hTight : d ∈ coneTightSpace (matchingConeRows ends) z) (s : ℚ) :
    ∀ r, matchingConeRows ends r z = 0 → matchingConeRows ends r (z + s • d) = 0 := by
  intro r hr
  rw [matching_direction_row_eval, hr, (mem_cone_tight_space _ _ _).mp hTight r hr, neg_zero, mul_zero, sub_self]

private structure MatchingDirectionBoundary {V E : Type*} [Fintype E] (ends : E → V × V)
    (z d : Option E → ℚ) (t : ℚ) : Prop where
  positive : 0 < t
  maximal : ∀ s : ℚ, 0 ≤ s → (ScaledPerfectMatching ends (z + s • d) ↔ s ≤ t)
  limiting : ∃ r, matchingConeRows ends r d < 0 ∧
    t = matchingConeRows ends r z / (-matchingConeRows ends r d)

private theorem matching_direction_reaches_boundary {V E : Type*} [Fintype V] [Fintype E]
    (ends : E → V × V) (hn : ∀ e, (ends e).1 ≠ (ends e).2)
    (z d : Option E → ℚ) (hz : ScaledPerfectMatching ends z) (hd : MatchingDegreeDirection ends d)
    (hNonzero : d ≠ 0) (hTight : d ∈ coneTightSpace (matchingConeRows ends) z) :
    ∃ t : ℚ, MatchingDirectionBoundary ends z d t := by
  let _ : Fintype (MatchingConeRow V E) := Fintype.ofFinite _
  let limiting := univ.filter fun r => matchingConeRows ends r d < 0
  let ratio (r : MatchingConeRow V E) := matchingConeRows ends r z / (-matchingConeRows ends r d)
  obtain ⟨e, he⟩ := matching_direction_has_negative_edge ends hn d hd hNonzero
  have hNonempty : limiting.Nonempty := ⟨some (.inl e), mem_filter.mpr ⟨mem_univ _, he⟩⟩
  obtain ⟨hit, hh, hMin⟩ := exists_min_image limiting ratio hNonempty
  let t := ratio hit
  have hdHit : matchingConeRows ends hit d < 0 := (mem_filter.mp hh).2
  have hDen : 0 < -matchingConeRows ends hit d := neg_pos.mpr hdHit
  have hzHit : 0 < matchingConeRows ends hit z := (hz.nonneg hit).lt_of_ne fun h =>
    hdHit.ne ((mem_cone_tight_space _ _ _).mp hTight hit h.symm)
  refine ⟨t, div_pos hzHit hDen, ?_, ⟨hit, hdHit, rfl⟩⟩
  intro s hs
  constructor
  · intro h
    have hHit := h.nonneg hit
    rw [matching_direction_row_eval, sub_nonneg] at hHit
    exact (le_div_iff₀ hDen).mpr hHit
  · intro h
    refine ⟨fun r => ?_, matching_direction_preserves_degree ends z d hz.degree hd s⟩
    rw [matching_direction_row_eval, sub_nonneg]
    by_cases hSlope : matchingConeRows ends r d < 0
    · exact (le_div_iff₀ (neg_pos.mpr hSlope)).mp
        (h.trans (hMin r (mem_filter.mpr ⟨mem_univ _, hSlope⟩)))
    · exact (mul_nonpos_of_nonneg_of_nonpos hs (neg_nonpos.mpr (not_lt.mp hSlope))).trans (hz.nonneg r)

private theorem matching_direction_positive_ratio_grid {V E : Type*} [Fintype E]
    (ends : E → V × V) (z d : Option E → ℚ) (D K : ℕ)
    (hGrid : ∀ i, OnRationalGrid D (z i)) (hDGrid : ∀ i, OnRationalGrid K (d i))
    (r : MatchingConeRow V E) (hSlope : matchingConeRows ends r d < 0) (hK : 0 < K) :
    ∃ (a : ℤ) (b : ℕ), 0 < b ∧
      (a : ℚ) = (D : ℚ) * matchingConeRows ends r z ∧
      (b : ℚ) = (K : ℚ) * (-matchingConeRows ends r d) ∧
      (a : ℚ) * (K : ℚ) = (D : ℚ) * (b : ℚ) *
        (matchingConeRows ends r z / (-matchingConeRows ends r d)) := by
  obtain ⟨a, ha⟩ := matching_cone_row_on_grid ends z D hGrid r
  obtain ⟨k, hk⟩ := matching_cone_row_on_grid ends d K hDGrid r
  let b := k.natAbs
  have hSign : k < 0 := by
    exact_mod_cast show (k : ℚ) < 0 by
      rw [hk]
      exact mul_neg_of_pos_of_neg (by exact_mod_cast hK) hSlope
  have hb : 0 < b := Int.natAbs_pos.mpr hSign.ne
  have hAbs : (b : ℤ) = -k := by
    dsimp [b]
    omega
  have hbQ : (b : ℚ) = (K : ℚ) * (-matchingConeRows ends r d) := by
    rw [← Int.cast_natCast, hAbs, Int.cast_neg, hk, mul_neg]
  refine ⟨a, b, hb, ha, hbQ, ?_⟩
  rw [ha, hbQ]
  field_simp [hSlope.ne]

/-- Clearing an integral slope denominator in a boundary move introduces
only the integer slope factor of the limiting row into the new grid. -/
private theorem matching_direction_boundary_on_grid {V E : Type*} [Fintype E]
    (ends : E → V × V) (z d : Option E → ℚ) (D K : ℕ)
    (hGrid : ∀ i, OnRationalGrid D (z i)) (hDGrid : ∀ i, OnRationalGrid K (d i))
    (r : MatchingConeRow V E) (hSlope : matchingConeRows ends r d < 0) (hK : 0 < K)
    (t : ℚ) (ht : t = matchingConeRows ends r z / (-matchingConeRows ends r d)) :
    ∃ b : ℕ, 0 < b ∧ (b : ℚ) = (K : ℚ) * (-matchingConeRows ends r d) ∧
      OnRationalGrid (D * b) t ∧ ∀ i, OnRationalGrid (D * b) ((z + t • d) i) := by
  obtain ⟨a, b, hb, _, hbQ, hRatio⟩ := matching_direction_positive_ratio_grid ends z d D K hGrid hDGrid r hSlope hK
  rw [← ht] at hRatio
  have htGrid : OnRationalGrid (D * b) t := ⟨a * (K : ℤ), by rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul]; exact hRatio⟩
  refine ⟨b, hb, hbQ, htGrid, fun i => ?_⟩
  obtain ⟨u, hu⟩ := hGrid i
  obtain ⟨v, hv⟩ := hDGrid i
  refine ⟨(b : ℤ) * u + a * v, ?_⟩
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, hu, hv, Nat.cast_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc
    _ = (b : ℚ) * ((D : ℚ) * z i) + ((a : ℚ) * (K : ℚ)) * d i := by ring
    _ = _ := by rw [hRatio]; ring

end

end BoundedWeights.ExactLP
