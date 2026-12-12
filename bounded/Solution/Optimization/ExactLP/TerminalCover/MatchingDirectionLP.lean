module

public import Solution.Optimization.ExactLP.Slack.BinaryLPAssignment
public import Solution.Optimization.ExactLP.TerminalCover.MatchingTightDirections
import all Solution.Optimization.ExactLP.Slack.BinaryLPAssignment
import all Solution.Optimization.ExactLP.Slack.PotentialNormalization
import all Solution.Optimization.ExactLP.TerminalCover.MatchingTightDirections
import Solution.Optimization.ExactLP.Imports

/-! # Finding a direction from the recorded matching constraints -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset
open scoped Matrix

noncomputable section
open Classical

private def matchingDirectionCutCoefficients {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (U : Finset (Fin n)) : List ℚ :=
  List.ofFn fun e => if e ∈ matchingCut ends U then 1 else 0

private theorem matching_direction_cut_dot {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (U : Finset (Fin n)) (x : Fin m → ℚ) :
    listedDot (matchingDirectionCutCoefficients ends U) (List.ofFn x) = ∑ e ∈ matchingCut ends U, x e := by
  rw [matchingDirectionCutCoefficients, listed_dot_of_fn]
  simp only [dotProduct, ite_mul, one_mul, zero_mul, ← sum_filter]
  rw [filter_mem_eq_inter, univ_inter]

private def matchingDirectionRowCoefficients {n m : ℕ} (ends : Fin m → Fin n × Fin n) :
    MatchingConeRow (Fin n) (Fin m) → List ℚ
  | none => List.replicate m 0
  | some (.inl e) => coordinateLPObjective e
  | some (.inr U) => matchingDirectionCutCoefficients ends U.val

private theorem matching_direction_row_dot {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (r : MatchingConeRow (Fin n) (Fin m)) (x : Fin m → ℚ) :
    listedDot (matchingDirectionRowCoefficients ends r) (List.ofFn x) =
      matchingConeRows ends r (matchingResidual 0 x) := by
  rcases r with _ | (e | ⟨U, hU⟩)
  · exact listed_dot_zero_coefficients m _
  · exact coordinate_lp_objective_dot e x
  · rw [matching_cone_odd_row]
    change listedDot (matchingDirectionCutCoefficients ends U) (List.ofFn x) = (∑ e ∈ matchingCut ends U, x e) - 0
    rw [sub_zero, matching_direction_cut_dot]

private def matchingDirectionBoxRows (m : ℕ) : List (ℚ × List ℚ) :=
  List.ofFn (fun e : Fin m => (-1, coordinateLPObjective e)) ++
    List.ofFn (fun e : Fin m => (-1, (coordinateLPObjective e).map Neg.neg))

private def matchingDirectionEquationRows {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (known : List (MatchingConeRow (Fin n) (Fin m))) : List (List ℚ) :=
  List.ofFn (fun v : Fin n => matchingDirectionCutCoefficients ends {v}) ++
    known.map (matchingDirectionRowCoefficients ends)

private def matchingDirectionLP {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (known : List (MatchingConeRow (Fin n) (Fin m))) : ListedRationalLP :=
  let eqs := matchingDirectionEquationRows ends known
  (List.replicate m 0, matchingDirectionBoxRows m ++
    eqs.map (fun c => (0, c)) ++ eqs.map (fun c => (0, c.map Neg.neg)))

private theorem matching_direction_equation_width {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (known : List (MatchingConeRow (Fin n) (Fin m))) (c : List ℚ)
    (hc : c ∈ matchingDirectionEquationRows ends known) : c.length = m := by
  simp only [matchingDirectionEquationRows, List.mem_append, List.mem_ofFn, List.mem_map] at hc
  rcases hc with ⟨v, rfl⟩ | ⟨r, _, rfl⟩
  · exact List.length_ofFn
  · rcases r with _ | (_ | _) <;>
      simp only [matchingDirectionRowCoefficients, matchingDirectionCutCoefficients, coordinateLPObjective,
        List.length_ofFn, List.length_replicate]

private theorem matching_direction_lp_rectangular {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (known : List (MatchingConeRow (Fin n) (Fin m))) : ListedLPRectangular (matchingDirectionLP ends known) := by
  intro row hr
  simp only [matchingDirectionLP, matchingDirectionBoxRows, List.mem_append, List.mem_ofFn, List.mem_map] at hr
  rcases hr with ((⟨e, rfl⟩ | ⟨e, rfl⟩) | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩ <;>
    simp only [matchingDirectionLP, coordinateLPObjective, List.length_ofFn, List.length_map, List.length_replicate]
  all_goals exact matching_direction_equation_width ends known c hc

private theorem matching_direction_equations_iff {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (known : List (MatchingConeRow (Fin n) (Fin m))) (x : Fin m → ℚ) :
    (∀ c ∈ matchingDirectionEquationRows ends known, listedDot c (List.ofFn x) = 0) ↔
      MatchingDegreeDirection ends (matchingResidual 0 x) ∧
      matchingResidual 0 x ∈ matchingKnownDirections ends known := by
  rw [mem_matching_known_directions]
  constructor
  · intro h
    refine ⟨⟨rfl, fun v => ?_⟩, fun r hr => ?_⟩
    · change (∑ e ∈ matchingCut ends {v}, x e) = 0
      rw [← matching_direction_cut_dot ends {v} x]
      exact h _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨v, rfl⟩))
    · rw [← matching_direction_row_dot]
      exact h _ (List.mem_append_right _ (List.mem_map_of_mem hr))
  · rintro ⟨hd, hKnown⟩ c hc
    simp only [matchingDirectionEquationRows, List.mem_append, List.mem_ofFn, List.mem_map] at hc
    rcases hc with ⟨v, rfl⟩ | ⟨r, hr, rfl⟩
    · rw [matching_direction_cut_dot]
      exact hd.2 v
    · rw [matching_direction_row_dot]
      exact hKnown r hr

private theorem matching_direction_lp_feasible_iff {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (known : List (MatchingConeRow (Fin n) (Fin m))) (x : Fin m → ℚ) :
    ListedLPFeasible (matchingDirectionLP ends known) (List.ofFn x) ↔
      (∀ e, |x e| ≤ 1) ∧ MatchingDegreeDirection ends (matchingResidual 0 x) ∧
      matchingResidual 0 x ∈ matchingKnownDirections ends known := by
  rw [← matching_direction_equations_iff]
  let eqs := matchingDirectionEquationRows ends known
  let box := matchingDirectionBoxRows m
  let positive := eqs.map fun c => ((0 : ℚ), c)
  let negative := eqs.map fun c => ((0 : ℚ), c.map Neg.neg)
  have hLower (e : Fin m) : (-1, coordinateLPObjective e) ∈ box ++ positive ++ negative :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨e, rfl⟩)))
  have hUpper (e : Fin m) : (-1, (coordinateLPObjective e).map Neg.neg) ∈ box ++ positive ++ negative :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨e, rfl⟩)))
  constructor
  · intro h
    refine ⟨fun e => ?_, fun c hc => ?_⟩
    · have hp := h.2 _ (hLower e)
      have hn := h.2 _ (hUpper e)
      simp only [coordinate_lp_objective_dot] at hp
      simp only [listed_dot_negated_coefficients, coordinate_lp_objective_dot] at hn
      exact abs_le.mpr ⟨hp, neg_le_neg_iff.mp hn⟩
    · have hp := h.2 _ (List.mem_append_left negative (List.mem_append_right box
          (List.mem_map_of_mem (f := fun c => ((0 : ℚ), c)) hc)))
      have hn := h.2 _ (List.mem_append_right (box ++ positive)
          (List.mem_map_of_mem (f := fun c => ((0 : ℚ), c.map Neg.neg)) hc))
      simp only [listed_dot_negated_coefficients, neg_nonneg] at hn
      exact le_antisymm hn hp
  · rintro ⟨hBox, hEq⟩
    refine ⟨by simp [matchingDirectionLP], fun row hr => ?_⟩
    simp only [matchingDirectionLP, matchingDirectionBoxRows, List.mem_append, List.mem_ofFn, List.mem_map] at hr
    rcases hr with ((⟨e, rfl⟩ | ⟨e, rfl⟩) | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩
    · exact (coordinate_lp_objective_dot e x) ▸ (abs_le.mp (hBox e)).1
    · simp only [listed_dot_negated_coefficients, coordinate_lp_objective_dot]
      exact le_neg.mpr (abs_le.mp (hBox e)).2
    · exact (hEq c hc).ge
    · simp only [listed_dot_negated_coefficients, hEq c hc, neg_zero, le_refl]

private theorem matching_direction_lp_vectorize {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (known : List (MatchingConeRow (Fin n) (Fin m))) (values : List ℚ)
    (hf : ListedLPFeasible (matchingDirectionLP ends known) values) :
    ∃ x : Fin m → ℚ, values = List.ofFn x := by
  have hWidth : values.length = m := by simpa only [matchingDirectionLP, List.length_replicate] using hf.1
  let x (e : Fin m) := values[e.val]'(hWidth.symm ▸ e.isLt)
  exact ⟨x, List.ext_getElem (by rw [List.length_ofFn, hWidth]) (by intros; simp [x])⟩

private theorem matching_direction_lp_bounded {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (known : List (MatchingConeRow (Fin n) (Fin m))) : ListedLPBounded (matchingDirectionLP ends known) := by
  refine ⟨1, fun values hv q hq => ?_⟩
  obtain ⟨x, rfl⟩ := matching_direction_lp_vectorize ends known values hv
  obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hq
  exact (matching_direction_lp_feasible_iff ends known x).mp hv |>.1 e

private theorem matching_direction_lp_scaled_box {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (known : List (MatchingConeRow (Fin n) (Fin m))) (d : Option (Fin m) → ℚ)
    (hKnown : d ∈ matchingKnownDirections ends known) (hd : MatchingDegreeDirection ends d)
    (c : ℚ) (hBox : ∀ e, |c * d (some e)| ≤ 1) :
    ListedLPFeasible (matchingDirectionLP ends known) (List.ofFn (fun e => c * d (some e))) := by
  have hDir : matchingResidual 0 (fun e => c * d (some e)) = c • d := by
    funext i
    cases i <;> simp [matchingResidual, hd.1, Pi.smul_apply, smul_eq_mul]
  apply (matching_direction_lp_feasible_iff ends known _).mpr
  refine ⟨hBox, ?_⟩
  rw [hDir]
  exact ⟨⟨by simp [hd.1], fun v => by simp [Pi.smul_apply, smul_eq_mul, ← mul_sum, hd.2 v]⟩,
    (matchingKnownDirections ends known).smul_mem c hKnown⟩

/-- The origin is a vertex of the symmetric box section exactly when the
homogeneous matching equations have no nonzero solution. -/
private theorem matching_direction_lp_zero_vertex_unique {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (known : List (MatchingConeRow (Fin n) (Fin m)))
    (hVertex : ListedLPVertex (matchingDirectionLP ends known) (List.ofFn (0 : Fin m → ℚ))) :
    ∀ d ∈ matchingKnownDirections ends known, MatchingDegreeDirection ends d → d = 0 := by
  intro d hKnown hd
  let B := 1 + matchingDirectionSize d
  have hPos : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => abs_nonneg _)
  have hBound (e : Fin m) : |d (some e)| ≤ B := by
    have h := single_le_sum (f := fun i : Option (Fin m) => |d i|) (fun _ _ => abs_nonneg _) (mem_univ (some e))
    exact h.trans (le_add_of_nonneg_left zero_lt_one.le)
  let x (e : Fin m) := B⁻¹ * d (some e)
  let y (e : Fin m) := (-B⁻¹) * d (some e)
  have hxBox (e : Fin m) : |B⁻¹ * d (some e)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hPos), ← div_eq_inv_mul, div_le_iff₀ hPos, one_mul]
    exact hBound e
  have hyBox (e : Fin m) : |(-B⁻¹) * d (some e)| ≤ 1 := by rw [neg_mul, abs_neg]; exact hxBox e
  have hx := matching_direction_lp_scaled_box ends known d hKnown hd B⁻¹ hxBox
  have hy := matching_direction_lp_scaled_box ends known d hKnown hd (-B⁻¹) hyBox
  have hMid : listedLPMidpoint (List.ofFn x) (List.ofFn y) = List.ofFn (0 : Fin m → ℚ) := by
    rw [listed_lp_midpoint_of_fn]
    congr 1
    funext e
    simp [lpMidpoint, x, y, neg_mul]
  have hZero := List.ofFn_injective (hVertex.2 _ _ hx hy hMid)
  funext i
  cases i with
  | none => exact hd.1
  | some e =>
    have he : B⁻¹ * d (some e) = 0 := congrFun hZero e
    exact (mul_eq_zero.mp he).resolve_left (inv_pos.mpr hPos).ne'

/-- A single vertex computation either returns a nonzero direction or
certifies that the recorded equations determine the matching point. -/
private theorem matching_direction_lp_assignment_computes {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (known : List (MatchingConeRow (Fin n) (Fin m))) :
    ∃ x : Fin m → ℚ,
      lpFeasibleAssignmentMachine.computes (listedLPWord (matchingDirectionLP ends known)) ((List.ofFn x).flatMap ratWord) ∧
      MatchingDegreeDirection ends (matchingResidual 0 x) ∧
      matchingResidual 0 x ∈ matchingKnownDirections ends known ∧
      (x = 0 → ∀ d ∈ matchingKnownDirections ends known, MatchingDegreeDirection ends d → d = 0) := by
  have hZero : ListedLPFeasible (matchingDirectionLP ends known) (List.ofFn (0 : Fin m → ℚ)) := by
    have hZeroResidual : matchingResidual 0 (0 : Fin m → ℚ) = 0 := by
      funext e
      cases e <;> rfl
    apply (matching_direction_lp_feasible_iff ends known _).mpr
    rw [hZeroResidual]
    exact ⟨by simp, ⟨rfl, by simp⟩, Submodule.zero_mem _⟩
  obtain ⟨values, hv, hRun⟩ := lp_feasible_assignment_vertex_machine_computes (matchingDirectionLP ends known)
    (matching_direction_lp_rectangular ends known) (matching_direction_lp_bounded ends known) ⟨_, hZero⟩
  obtain ⟨x, rfl⟩ := matching_direction_lp_vectorize ends known values hv.1
  obtain ⟨_, hd, hKnown⟩ := (matching_direction_lp_feasible_iff ends known x).mp hv.1
  exact ⟨x, hRun, hd, hKnown, fun hx => matching_direction_lp_zero_vertex_unique ends known (hx ▸ hv)⟩

end

end BoundedWeights.ExactLP
