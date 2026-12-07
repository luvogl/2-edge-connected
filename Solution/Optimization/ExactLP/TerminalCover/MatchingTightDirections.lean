module

public import Solution.Optimization.ExactLP.TerminalCover.MatchingPeelBounds
public import Solution.Optimization.ExactLP.TerminalCover.MatchingResidualSeparation
import all Solution.Optimization.ExactLP.TerminalCover.MatchingPeelBounds
import all Solution.Optimization.ExactLP.TerminalCover.MatchingPeeling
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualSeparation
import Solution.Optimization.ExactLP.Imports

/-! # Identifying tight matching constraints with two exact probes -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

noncomputable section
open Classical

private def matchingKnownDirections {V E : Type*} [Fintype E] (ends : E → V × V)
    (known : List (MatchingConeRow V E)) : Submodule ℚ (Option E → ℚ) :=
  ⨅ r : {r // r ∈ known}, LinearMap.ker (matchingConeRows ends r.val)

private theorem mem_matching_known_directions {V E : Type*} [Fintype E] (ends : E → V × V)
    (known : List (MatchingConeRow V E)) (d : Option E → ℚ) :
    d ∈ matchingKnownDirections ends known ↔ ∀ r ∈ known, matchingConeRows ends r d = 0 := by
  rw [matchingKnownDirections, Submodule.mem_iInf]
  exact ⟨fun h r hr => h ⟨r, hr⟩, fun h r => h r.val r.property⟩

private theorem matching_known_directions_strict {V E : Type*} [Fintype E] (ends : E → V × V)
    (known : List (MatchingConeRow V E)) (row : MatchingConeRow V E) (d : Option E → ℚ)
    (hd : d ∈ matchingKnownDirections ends known) (hRow : matchingConeRows ends row d ≠ 0) :
    matchingKnownDirections ends (row :: known) < matchingKnownDirections ends known := by
  have hLe : matchingKnownDirections ends (row :: known) ≤ matchingKnownDirections ends known := by
    intro e he
    exact (mem_matching_known_directions _ _ _).mpr fun r hr =>
      (mem_matching_known_directions _ _ _).mp he r (List.mem_cons_of_mem _ hr)
  refine lt_of_le_of_ne hLe fun hEq => ?_
  have hin : d ∈ matchingKnownDirections ends (row :: known) := hEq.symm ▸ hd
  exact hRow ((mem_matching_known_directions _ _ _).mp hin row List.mem_cons_self)

private def MatchingDegreeDirection {V E : Type*} [Fintype E] (ends : E → V × V) (d : Option E → ℚ) : Prop :=
  d none = 0 ∧ ∀ v, ∑ e ∈ matchingCut ends {v}, d (some e) = 0

private theorem matching_direction_preserves_degree {V E : Type*} [Fintype E] (ends : E → V × V)
    (z d : Option E → ℚ) (hz : ∀ v, ∑ e ∈ matchingCut ends {v}, z (some e) = z none)
    (hd : MatchingDegreeDirection ends d) (s : ℚ) :
    ∀ v, ∑ e ∈ matchingCut ends {v}, (z + s • d) (some e) = (z + s • d) none := by
  intro v
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hz v, hd.1, hd.2 v]

private def matchingDirectionSize {E : Type*} [Fintype E] (d : Option E → ℚ) : ℚ :=
  ∑ i, |d i|

private theorem matching_cone_row_abs_le_direction_size {V E : Type*} [Fintype E] (ends : E → V × V)
    (d : Option E → ℚ) (row : MatchingConeRow V E) :
    |matchingConeRows ends row d| ≤ matchingDirectionSize d := by
  rcases row with _ | (e | ⟨U, hU⟩)
  · exact single_le_sum (f := fun i : Option E => |d i|) (fun _ _ => abs_nonneg _) (mem_univ none)
  · exact single_le_sum (f := fun i : Option E => |d i|) (fun _ _ => abs_nonneg _) (mem_univ (some e))
  · rw [matching_cone_odd_row, matchingDirectionSize, Fintype.sum_option]
    calc
      |(∑ e ∈ matchingCut ends U, d (some e)) - d none| ≤
          |∑ e ∈ matchingCut ends U, d (some e)| + |d none| := abs_sub _ _
      _ ≤ (∑ e ∈ matchingCut ends U, |d (some e)|) + |d none| :=
        add_le_add (abs_sum_le_sum_abs (fun e : E => d (some e)) (matchingCut ends U)) (le_refl |d none|)
      _ ≤ (∑ e, |d (some e)|) + |d none| :=
        add_le_add (sum_le_sum_of_subset_of_nonneg (f := fun e : E => |d (some e)|)
          (subset_univ (matchingCut ends U)) (fun _ _ _ => abs_nonneg _)) (le_refl |d none|)
      _ = _ := add_comm _ _

private theorem matching_probe_violation_is_tight {V E : Type*} [Fintype E] (ends : E → V × V)
    (z d : Option E → ℚ) (hz : ScaledPerfectMatching ends z) (D : ℕ) (hD : 0 < D)
    (hGrid : ∀ i, OnRationalGrid D (z i)) (s : ℚ)
    (hSmall : |s| * matchingDirectionSize d < 1 / (D : ℚ))
    (row : MatchingConeRow V E) (hBad : matchingConeRows ends row (z + s • d) < 0) :
    matchingConeRows ends row z = 0 ∧ matchingConeRows ends row d ≠ 0 := by
  have hEval : matchingConeRows ends row (z + s • d) =
      matchingConeRows ends row z + s * matchingConeRows ends row d := by rw [map_add, map_smul, smul_eq_mul]
  rw [hEval] at hBad
  have hDir : matchingConeRows ends row d ≠ 0 := by
    intro hd
    simp only [hd, mul_zero, add_zero] at hBad
    exact hBad.not_ge (hz.nonneg row)
  refine ⟨(hz.nonneg row).antisymm' ?_, hDir⟩
  by_contra! hPositive
  obtain ⟨a, ha⟩ := matching_cone_row_on_grid ends z D hGrid row
  have hDq : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
  have hNat : 0 < a := by
    exact_mod_cast show (0 : ℚ) < (a : ℚ) by rw [ha]; exact mul_pos hDq hPositive
  have hOne : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast (show (1 : ℤ) ≤ a by omega)
  have hSlack : 1 / (D : ℚ) ≤ matchingConeRows ends row z :=
    (div_le_iff₀ hDq).mpr (by rw [mul_comm, ← ha]; exact hOne)
  have hChange : |s * matchingConeRows ends row d| < 1 / (D : ℚ) := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (matching_cone_row_abs_le_direction_size ends d row) (abs_nonneg _)).trans_lt hSmall
  have hLower := (abs_le.mp hChange.le).1
  linarith

private def MatchingProbeCertificate {V E : Type*} [Fintype E] (ends : E → V × V)
    (z d : Option E → ℚ) (known : List (MatchingConeRow V E)) : Option (MatchingConeRow V E) → Prop
  | none => d ∈ coneTightSpace (matchingConeRows ends) z
  | some row => matchingConeRows ends row z = 0 ∧
      matchingKnownDirections ends (row :: known) < matchingKnownDirections ends known

/-- On a common rational grid, either both small signed probes succeed and
the direction preserves every tight row, or a reported violation adds an
independent tight equation to the recorded system. -/
private theorem matching_signed_probes_certify_direction {V E : Type*} [Fintype E] (ends : E → V × V)
    (z d : Option E → ℚ) (hz : ScaledPerfectMatching ends z) (D : ℕ) (hD : 0 < D)
    (hGrid : ∀ i, OnRationalGrid D (z i)) (known : List (MatchingConeRow V E))
    (hd : d ∈ matchingKnownDirections ends known) (eps : ℚ) (hPos : 0 < eps)
    (hSmall : eps * matchingDirectionSize d < 1 / (D : ℚ)) (plus minus : Option (MatchingConeRow V E))
    (hPlus : MatchingSeparationReply ends (z + eps • d) plus)
    (hMinus : MatchingSeparationReply ends (z + (-eps) • d) minus) :
    MatchingProbeCertificate ends z d known (plus.or minus) := by
  have hReject (row : MatchingConeRow V E) (s : ℚ) (hs : |s| = eps)
      (h : matchingConeRows ends row (z + s • d) < 0) :
      matchingConeRows ends row z = 0 ∧
        matchingKnownDirections ends (row :: known) < matchingKnownDirections ends known := by
    obtain ⟨hTight, hSlope⟩ := matching_probe_violation_is_tight ends z d hz D hD hGrid s
      (hs.symm ▸ hSmall) row h
    exact ⟨hTight, matching_known_directions_strict ends known row d hd hSlope⟩
  cases plus with
  | some row => exact hReject row eps (abs_of_pos hPos) hPlus
  | none =>
    cases minus with
    | some row => exact hReject row (-eps) (by rw [abs_neg, abs_of_pos hPos]) hMinus
    | none =>
      refine (mem_cone_tight_space _ _ _).mpr (fun row hr => ?_)
      have hP := hPlus.nonneg row
      have hM := hMinus.nonneg row
      simp only [map_add, map_smul, smul_eq_mul, hr, zero_add, neg_mul] at hP hM
      have hLo := (mul_nonneg_iff_of_pos_left hPos).mp hP
      have hHi : matchingConeRows ends row d ≤ 0 := le_of_not_gt fun h =>
        (neg_nonneg.mp hM).not_gt (mul_pos hPos h)
      exact hHi.antisymm hLo

/-- Once the known tight rows and the degree equations leave no direction,
the normalized point is the incidence vector of a tight perfect matching. -/
private theorem matching_determined_point_is_integral {V E : Type*} [Fintype V] [Fintype E]
    (ends : E → V × V) (hn : ∀ e, (ends e).1 ≠ (ends e).2) (z : Option E → ℚ)
    (hz : ScaledPerfectMatching ends z) (hMass : z none = 1) (known : List (MatchingConeRow V E))
    (hKnown : ∀ r ∈ known, matchingConeRows ends r z = 0)
    (hUnique : ∀ d ∈ matchingKnownDirections ends known, MatchingDegreeDirection ends d → d = 0) :
    ∃ J, LabelPerfectMatching ends J ∧ z = matchingResidualAtom J := by
  obtain ⟨J, hJ, hTight⟩ := scaled_perfect_matching_exists_tight_atom ends hn z hz (hMass.symm ▸ zero_lt_one)
  have hAtom := scaled_perfect_matching_atom ends hn J hJ
  let d := matchingResidualAtom J - z
  have hd : d ∈ matchingKnownDirections ends known := (mem_matching_known_directions _ _ _).mpr fun r hr => by
    have hZero := hKnown r hr
    change matchingConeRows ends r (matchingResidualAtom J - z) = 0
    rw [map_sub, hZero, (mem_cone_tight_space _ _ _).mp hTight r hZero, sub_zero]
  have hDegree : MatchingDegreeDirection ends d := by
    have hMass' : matchingResidualAtom J none = z none := hMass.symm
    exact ⟨sub_eq_zero.mpr hMass', fun v => by
      simp only [d, Pi.sub_apply, sum_sub_distrib, hAtom.degree v, hz.degree v, hMass', sub_self]⟩
  exact ⟨J, hJ, (sub_eq_zero.mp (hUnique d hd hDegree)).symm⟩

end

end BoundedWeights.ExactLP
