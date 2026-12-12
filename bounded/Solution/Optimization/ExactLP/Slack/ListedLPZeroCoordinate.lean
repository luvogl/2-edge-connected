module

public import Solution.Optimization.ExactLP.Slack.OptimizationReduction
import all Solution.Optimization.ExactLP.Slack.OptimizationReduction
import Solution.Optimization.ExactLP.Imports

/-! # Padding a listed LP with a coordinate fixed at zero -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def listedLPZeroCoordinate (lp : ListedRationalLP) : ListedRationalLP :=
  let zeros := List.replicate lp.1.length (0 : ℚ)
  (0 :: lp.1, (0, 1 :: zeros) :: (0, -1 :: zeros) :: lp.2.map (fun r => (r.1, 0 :: r.2)))

private theorem listed_lp_zero_coordinate_rectangular (lp : ListedRationalLP) (hr : ListedLPRectangular lp) :
    ListedLPRectangular (listedLPZeroCoordinate lp) := by
  intro r h
  simp only [listedLPZeroCoordinate, List.mem_cons, List.mem_map] at h
  rcases h with (rfl | rfl | ⟨r, hrMem, rfl⟩)
  · simp only [listedLPZeroCoordinate, List.length_cons, List.length_replicate]
  · simp only [listedLPZeroCoordinate, List.length_cons, List.length_replicate]
  · simp only [listedLPZeroCoordinate, List.length_cons, hr r hrMem]

private theorem listed_lp_zero_coordinate_feasible (lp : ListedRationalLP) (q : ℚ) (values : List ℚ) :
    ListedLPFeasible (listedLPZeroCoordinate lp) (q :: values) ↔ q = 0 ∧ ListedLPFeasible lp values := by
  constructor
  · intro h
    have hLo := h.2 _ List.mem_cons_self
    have hHi := h.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [listed_dot_cons, listed_dot_zero_coefficients, one_mul, neg_one_mul, add_zero] at hLo hHi
    have hq : q = 0 := by linarith only [hLo, hHi]
    refine ⟨hq, Nat.succ.inj h.1, fun r hr => ?_⟩
    have hRow := h.2 (r.1, 0 :: r.2) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hr)))
    simpa only [listed_dot_cons, zero_mul, zero_add] using hRow
  · rintro ⟨rfl, h⟩
    refine ⟨congrArg Nat.succ h.1, fun r hr => ?_⟩
    simp only [listedLPZeroCoordinate, List.mem_cons, List.mem_map] at hr
    rcases hr with (rfl | rfl | ⟨r, hr, rfl⟩)
    · simp only [listed_dot_cons, listed_dot_zero_coefficients, mul_zero, add_zero, le_refl]
    · simp only [listed_dot_cons, listed_dot_zero_coefficients, mul_zero, add_zero, le_refl]
    · simpa only [listed_dot_cons, zero_mul, zero_add] using h.2 r hr

private theorem listed_lp_zero_coordinate_nonempty_iff (lp : ListedRationalLP) :
    (∃ values, ListedLPFeasible (listedLPZeroCoordinate lp) values) ↔ ∃ values, ListedLPFeasible lp values := by
  constructor
  · rintro ⟨values, hv⟩
    cases values with
    | nil =>
      have hLength := hv.1
      simp [listedLPZeroCoordinate] at hLength
    | cons q values => exact ⟨values, ((listed_lp_zero_coordinate_feasible lp q values).mp hv).2⟩
  · rintro ⟨values, hv⟩
    exact ⟨0 :: values, (listed_lp_zero_coordinate_feasible lp 0 values).mpr ⟨rfl, hv⟩⟩

private theorem listed_lp_zero_coordinate_bounded (lp : ListedRationalLP) (hb : ListedLPBounded lp) :
    ListedLPBounded (listedLPZeroCoordinate lp) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨max 0 B, fun values hf a ha => ?_⟩
  cases values with
  | nil => simp at ha
  | cons q values =>
    obtain ⟨rfl, h⟩ := (listed_lp_zero_coordinate_feasible lp q values).mp hf
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [abs_zero]
      exact le_max_left _ _
    · exact (hB values h a ha).trans (le_max_right _ _)

end BoundedWeights.ExactLP
