module

public import Solution.Optimization.ExactLP.Slack.LPCertificate
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Slack.LPCertificate

/-! # Normalized split potentials in the least-slack LP -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private def NormalizedSlackAssignment (G : Instance) (X : SlackFlowColumn G → ℚ) : Prop :=
  ∀ v, 0 ≤ X (.inl (v, false)) ∧ 0 ≤ X (.inl (v, true)) ∧
    (X (.inl (v, false)) = 0 ∨ X (.inl (v, true)) = 0)

private def slackSplitMass (G : Instance) (X : SlackFlowColumn G → ℚ) : ℚ :=
  ∑ v, (X (.inl (v, false)) + X (.inl (v, true)))

private def slackNormalizationObjective {G : Instance} : SlackFlowColumn G → ℚ
  | .inl _ => -1
  | .inr _ => 0

private theorem slack_normalization_dot_eq (G : Instance) (X : SlackFlowColumn G → ℚ) :
    listedDot ((slackLPColumnOrder G).map slackNormalizationObjective) ((slackLPColumnOrder G).map X) =
      -slackSplitMass G X := by
  rw [listed_dot_in_column_order, Fintype.sum_sum_type]
  simp only [slackNormalizationObjective, zero_mul, sum_const_zero, add_zero, neg_one_mul, sum_neg_distrib]
  congr 1
  rw [Fintype.sum_prod_type]
  simp only [slackSplitMass, Fintype.sum_bool, add_comm]

/-- Fix the optimal value of the first LP with one extra inequality, then
maximize the negative sum of the split potential coordinates. -/
private def slackNormalizationLP (G : Instance) (x : Point G) (Z : Shore G) (value : ℚ) : ListedRationalLP :=
  let lp := listedBoxedSlackLP G x Z
  ((slackLPColumnOrder G).map slackNormalizationObjective, (value, lp.1) :: lp.2)

private theorem slack_normalization_feasible_iff (G : Instance) (x : Point G) (Z : Shore G)
    (value : ℚ) (values : List ℚ) :
    ListedLPFeasible (slackNormalizationLP G x Z value) values ↔
      ListedLPFeasible (listedBoxedSlackLP G x Z) values ∧ value ≤ listedDot (listedBoxedSlackLP G x Z).1 values := by
  let lp := listedBoxedSlackLP G x Z
  have hLength : ((slackLPColumnOrder G).map slackNormalizationObjective).length = lp.1.length := by
    simp only [lp, listedBoxedSlackLP, List.length_map]
  simp only [ListedLPFeasible, slackNormalizationLP, lp, List.forall_mem_cons, hLength]
  tauto

private theorem slack_normalization_feasible (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (Z : Shore G) (value : ℚ) (hValue : value = G.leastSlack x Z) :
    ∃ values, ListedLPFeasible (slackNormalizationLP G x Z value) values := by
  obtain ⟨values, hFeas, hOpt, _⟩ := listed_slack_lp_optimum_exists G x hx Z
  exact ⟨values, (slack_normalization_feasible_iff G x Z value values).mpr ⟨hFeas, by rw [hValue, hOpt]⟩⟩

private theorem split_mass_at_difference (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max 0 (a - b) + max 0 (-(a - b)) ≤ a + b := by
  rcases le_total b a with h | h
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (neg_nonpos.mpr (sub_nonneg.mpr h))]
    linarith
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (neg_nonneg.mpr (sub_nonpos.mpr h))]
    linarith

private theorem split_mass_at_difference_lt (a b : ℚ) (ha : 0 < a) (hb : 0 < b) :
    max 0 (a - b) + max 0 (-(a - b)) < a + b := by
  rcases le_total b a with h | h
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (neg_nonpos.mpr (sub_nonneg.mpr h))]
    linarith
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (neg_nonneg.mpr (sub_nonpos.mpr h))]
    linarith

/-- Every optimum of the second LP supplies an optimum of the original LP
with at least one zero in each signed pair of potential columns. -/
private theorem slack_normalization_optimum (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (Z : Shore G) (value : ℚ) (hValue : value = G.leastSlack x Z) (values : List ℚ)
    (hFeas : ListedLPFeasible (slackNormalizationLP G x Z value) values)
    (hOpt : ∀ other, ListedLPFeasible (slackNormalizationLP G x Z value) other →
      listedDot (slackNormalizationLP G x Z value).1 other ≤ listedDot (slackNormalizationLP G x Z value).1 values) :
    ListedLPFeasible (listedBoxedSlackLP G x Z) values ∧
      (∀ other, ListedLPFeasible (listedBoxedSlackLP G x Z) other →
        listedDot (listedBoxedSlackLP G x Z).1 other ≤ listedDot (listedBoxedSlackLP G x Z).1 values) ∧
      NormalizedSlackAssignment G (slackLPAssignmentFromList G values) := by
  let lp := listedBoxedSlackLP G x Z
  let cols := slackLPColumnOrder G
  let X := slackLPAssignmentFromList G values
  let p := slackPotentialFromAssignment G X
  obtain ⟨hX, hPrimary⟩ := (slack_normalization_feasible_iff G x Z value values).mp hFeas
  obtain ⟨opt, _, hVal, hMax⟩ := listed_slack_lp_optimum_exists G x hx Z
  have hPrimaryOpt (other : List ℚ) (hOther : ListedLPFeasible lp other) : listedDot lp.1 other ≤ listedDot lp.1 values :=
    calc
      _ ≤ listedDot lp.1 opt := hMax other hOther
      _ = value := hVal.trans hValue.symm
      _ ≤ _ := hPrimary
  refine ⟨hX, hPrimaryOpt, ?_⟩
  have hWidth : values.length = cols.length := hX.1.trans (List.length_map _)
  have hEncode : cols.map X = values := slack_lp_ordered_map_from_assignment G values hWidth
  have hXRows := (listed_lp_feasibility_matches G x Z X).mp (hEncode.symm ▸ hX)
  have hNonneg (v : Fin G.n) (sign : Bool) : 0 ≤ X (.inl (v, sign)) :=
    (((boxed_slack_lp_rows_exact G x X).mp hXRows).2 _).1
  have hPot : G.slackPotential x p := (least_slack_from_ordered_lp_optimum G x hx Z values hX hPrimaryOpt).2.2.2.1
  obtain ⟨Y, hRows, hBox, hSplit⟩ := slack_matrix_feasible_box_lift_split G x hx p hPot
  have hY := (listed_lp_feasibility_matches G x Z Y).mpr ((boxed_slack_lp_rows_exact G x Y).mpr ⟨hRows, hBox⟩)
  have hSame : listedDot lp.1 (cols.map Y) = listedDot lp.1 values := by
    rw [← hEncode]
    change listedDot (cols.map (slackLPObjectiveVector G Z)) (cols.map Y) =
      listedDot (cols.map (slackLPObjectiveVector G Z)) (cols.map X)
    rw [listed_dot_in_column_order, listed_dot_in_column_order, slack_lp_dot_objective_eq,
      slack_lp_dot_objective_eq]
    apply sum_congr rfl
    intro v _
    rw [(hSplit v).1, (hSplit v).2, positive_minus_negative]
    rfl
  have hYFeas := (slack_normalization_feasible_iff G x Z value (cols.map Y)).mpr ⟨hY, hSame.symm ▸ hPrimary⟩
  have hChosen := hOpt (cols.map Y) hYFeas
  rw [← hEncode] at hChosen
  change listedDot (cols.map slackNormalizationObjective) (cols.map Y) ≤
    listedDot (cols.map slackNormalizationObjective) (cols.map X) at hChosen
  rw [slack_normalization_dot_eq, slack_normalization_dot_eq, neg_le_neg_iff] at hChosen
  intro v
  refine ⟨hNonneg v false, hNonneg v true, ?_⟩
  by_contra h
  push Not at h
  have hSmaller : slackSplitMass G Y < slackSplitMass G X := by
    apply sum_lt_sum
    · intro w _
      rw [(hSplit w).1, (hSplit w).2]
      exact split_mass_at_difference _ _ (hNonneg w false) (hNonneg w true)
    · refine ⟨v, mem_univ _, ?_⟩
      rw [(hSplit v).1, (hSplit v).2]
      exact split_mass_at_difference_lt _ _ (lt_of_le_of_ne (hNonneg v false) h.1.symm)
        (lt_of_le_of_ne (hNonneg v true) h.2.symm)
  exact (not_lt_of_ge hChosen) hSmaller

/-- An objective coordinate makes the optimum value available as one output
word of an ordinary LP solver. Its two linking rows impose equality. -/
private def listedObjectiveCoordinateLP (lp : ListedRationalLP) : ListedRationalLP :=
  (1 :: List.replicate lp.1.length 0,
    (0, (-1) :: lp.1) :: (0, 1 :: lp.1.map Neg.neg) :: lp.2.map (fun r => (r.1, 0 :: r.2)))

private theorem listed_dot_cons (a b : ℚ) (as bs : List ℚ) :
    listedDot (a :: as) (b :: bs) = a * b + listedDot as bs := by
  simp only [listedDot, List.zipWith_cons_cons, List.sum_cons]

private theorem listed_dot_negated_coefficients (as bs : List ℚ) :
    listedDot (as.map Neg.neg) bs = -listedDot as bs := by
  induction as generalizing bs with
  | nil => simp [listedDot]
  | cons a as ih =>
    cases bs with
    | nil => simp [listedDot]
    | cons b bs =>
      simp only [List.map_cons, listed_dot_cons, neg_mul, ih, neg_add_rev, add_comm]

private theorem listed_dot_zero_coefficients (n : ℕ) (bs : List ℚ) :
    listedDot (List.replicate n 0) bs = 0 := by
  induction n generalizing bs with
  | zero => simp [listedDot]
  | succ n ih =>
    cases bs with
    | nil => simp [listedDot]
    | cons b bs => simp only [List.replicate_succ, listed_dot_cons, zero_mul, ih, zero_add]

private theorem listed_objective_coordinate_feasible_iff (lp : ListedRationalLP) (t : ℚ) (xs : List ℚ) :
    ListedLPFeasible (listedObjectiveCoordinateLP lp) (t :: xs) ↔
      ListedLPFeasible lp xs ∧ t = listedDot lp.1 xs := by
  constructor
  · intro h
    have hlo := h.2 _ List.mem_cons_self
    have hhi := h.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    change 0 ≤ listedDot (-1 :: lp.1) (t :: xs) at hlo
    change 0 ≤ listedDot (1 :: lp.1.map Neg.neg) (t :: xs) at hhi
    rw [listed_dot_cons, neg_one_mul] at hlo
    rw [listed_dot_cons, one_mul, listed_dot_negated_coefficients] at hhi
    refine ⟨⟨by simpa only [listedObjectiveCoordinateLP, List.length_cons, List.length_replicate,
      Nat.succ_inj] using h.1, ?_⟩, by linarith⟩
    intro r hr
    have hh := h.2 (r.1, 0 :: r.2) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hr)))
    simpa only [listed_dot_cons, zero_mul, zero_add] using hh
  · rintro ⟨h, rfl⟩
    refine ⟨by simp only [listedObjectiveCoordinateLP, List.length_cons, List.length_replicate, h.1],
      fun r hr => ?_⟩
    simp only [listedObjectiveCoordinateLP, List.mem_cons, List.mem_map] at hr
    rcases hr with (rfl | rfl | ⟨r, hr, rfl⟩)
    · simp only [listed_dot_cons, neg_one_mul, neg_add_cancel, le_refl]
    · simp only [listed_dot_cons, one_mul, listed_dot_negated_coefficients, add_neg_cancel, le_refl]
    · simpa only [listed_dot_cons, zero_mul, zero_add] using h.2 r hr

private theorem listed_objective_coordinate_dot (lp : ListedRationalLP) (t : ℚ) (xs : List ℚ) :
    listedDot (listedObjectiveCoordinateLP lp).1 (t :: xs) = t := by
  simp only [listedObjectiveCoordinateLP, listed_dot_cons, one_mul, listed_dot_zero_coefficients, add_zero]

private theorem slack_objective_coordinate_optimum (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (Z : Shore G) (ys : List ℚ)
    (hFeas : ListedLPFeasible (listedObjectiveCoordinateLP (listedBoxedSlackLP G x Z)) ys)
    (hOpt : ∀ other, ListedLPFeasible (listedObjectiveCoordinateLP (listedBoxedSlackLP G x Z)) other →
      listedDot (listedObjectiveCoordinateLP (listedBoxedSlackLP G x Z)).1 other ≤
        listedDot (listedObjectiveCoordinateLP (listedBoxedSlackLP G x Z)).1 ys) :
    ∃ xs, ys = G.leastSlack x Z :: xs ∧ ListedLPFeasible (listedBoxedSlackLP G x Z) xs := by
  let lp := listedBoxedSlackLP G x Z
  cases ys with
  | nil => simp [ListedLPFeasible, listedObjectiveCoordinateLP] at hFeas
  | cons t xs =>
    obtain ⟨hX, ht⟩ := (listed_objective_coordinate_feasible_iff lp t xs).mp hFeas
    obtain ⟨opt, hBase, hValue, hMax⟩ := listed_slack_lp_optimum_exists G x hx Z
    have hY := (listed_objective_coordinate_feasible_iff lp (G.leastSlack x Z) opt).mpr ⟨hBase, hValue.symm⟩
    have h := hOpt _ hY
    rw [listed_objective_coordinate_dot, listed_objective_coordinate_dot] at h
    have hUpper : t ≤ G.leastSlack x Z := ht.le.trans ((hMax xs hX).trans_eq hValue)
    exact ⟨xs, congrArg (· :: xs) (le_antisymm hUpper h), hX⟩

end BoundedWeights.ExactLP
