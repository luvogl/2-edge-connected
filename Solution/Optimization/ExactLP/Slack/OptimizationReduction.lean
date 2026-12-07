module

public import Solution.Optimization.ExactLP.Slack.MachineStages
public import Solution.Optimization.ExactLP.Slack.PotentialReport
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Slack.MachineStages
import all Solution.Optimization.ExactLP.Slack.PotentialReport

/-! # Least slack from ordinary bounded rational LP optimization -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def listedLPWord (lp : ListedRationalLP) : Word :=
  natWord lp.1.length ++ natWord lp.2.length ++ lp.1.flatMap ratWord ++ lp.2.flatMap encodeListedLPRow

private def ListedLPRectangular (lp : ListedRationalLP) : Prop :=
  ∀ row ∈ lp.2, row.2.length = lp.1.length

private def ListedLPBounded (lp : ListedRationalLP) : Prop :=
  ∃ bound : ℚ, ∀ values, ListedLPFeasible lp values → ∀ q ∈ values, |q| ≤ bound

private def ListedLPOptimal (lp : ListedRationalLP) (values : List ℚ) : Prop :=
  ListedLPFeasible lp values ∧
    ∀ other, ListedLPFeasible lp other → listedDot lp.1 other ≤ listedDot lp.1 values

private def ComputesBoundedListedLPs (solve : PolyMachine) : Prop :=
  ∀ lp, ListedLPRectangular lp → ListedLPBounded lp → (∃ values, ListedLPFeasible lp values) →
    ∃ values, ListedLPOptimal lp values ∧ solve.computes (listedLPWord lp) (values.flatMap ratWord)

private theorem boxed_slack_lp_rectangular (G : Instance) (x : Point G) (Z : Shore G) :
    ListedLPRectangular (listedBoxedSlackLP G x Z) := by
  intro row hRow
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hRow
  simp only [listedBoxedSlackLP, List.length_map]

private theorem objective_coordinate_lp_rectangular (lp : ListedRationalLP) (h : ListedLPRectangular lp) :
    ListedLPRectangular (listedObjectiveCoordinateLP lp) := by
  intro row hr
  simp only [listedObjectiveCoordinateLP, List.mem_cons, List.mem_map] at hr
  rcases hr with (rfl | rfl | ⟨r, hr, rfl⟩)
  · simp only [listedObjectiveCoordinateLP, List.length_cons, List.length_replicate]
  · simp only [listedObjectiveCoordinateLP, List.length_cons, List.length_replicate, List.length_map]
  · simp only [listedObjectiveCoordinateLP, List.length_cons, List.length_replicate, h r hr]

private theorem slack_normalization_lp_rectangular (G : Instance) (x : Point G) (Z : Shore G) (t : ℚ) :
    ListedLPRectangular (slackNormalizationLP G x Z t) := by
  intro row hr
  change row ∈ (t, (listedBoxedSlackLP G x Z).1) :: (listedBoxedSlackLP G x Z).2 at hr
  have hWidth : (slackNormalizationLP G x Z t).1.length = (listedBoxedSlackLP G x Z).1.length := by
    simp only [slackNormalizationLP, listedBoxedSlackLP, List.length_map]
  rw [hWidth]
  rcases List.mem_cons.mp hr with rfl | hr
  · rfl
  · exact boxed_slack_lp_rectangular G x Z row hr

private theorem boxed_slack_lp_bounded (G : Instance) (x : Point G) (Z : Shore G) :
    ListedLPBounded (listedBoxedSlackLP G x Z) := by
  refine ⟨slackLPBoxUpper G, ?_⟩
  intro values hFeas q hq
  let X := slackLPAssignmentFromList G values
  have hWidth : values.length = (slackLPColumnOrder G).length := hFeas.1.trans (List.length_map _)
  have hWord := slack_lp_ordered_map_from_assignment G values hWidth
  rw [← hWord] at hFeas hq
  have hRows := (listed_lp_feasibility_matches G x Z X).mp hFeas
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hq
  obtain ⟨hNonneg, hBound⟩ := ((boxed_slack_lp_rows_exact G x X).mp hRows).2 a
  rw [abs_of_nonneg hNonneg]
  exact hBound

private theorem listed_dot_abs_le (cs values : List ℚ) {bound : ℚ} (hb : 0 ≤ bound)
    (hValues : ∀ q ∈ values, |q| ≤ bound) :
    |listedDot cs values| ≤ (cs.map abs).sum * bound := by
  induction cs generalizing values with
  | nil => simp [listedDot]
  | cons c cs ih =>
    cases values with
    | nil =>
      have hsum : 0 ≤ (cs.map abs).sum := by
        apply List.sum_nonneg
        intro x hx
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        exact abs_nonneg y
      simpa only [listedDot, List.zipWith_nil_right, List.sum_nil, abs_zero, List.map_cons, List.sum_cons] using
        mul_nonneg (add_nonneg (abs_nonneg c) hsum) hb
    | cons v values =>
      rw [listed_dot_cons, List.map_cons, List.sum_cons, add_mul]
      exact (abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hValues v List.mem_cons_self) (abs_nonneg c))
        (ih values (fun q hq => hValues q (List.mem_cons_of_mem _ hq))))

private theorem objective_coordinate_lp_bounded (lp : ListedRationalLP) (hBound : ListedLPBounded lp) :
    ListedLPBounded (listedObjectiveCoordinateLP lp) := by
  obtain ⟨bound, hBound⟩ := hBound
  let nonnegBound := max 0 bound
  refine ⟨max nonnegBound ((lp.1.map abs).sum * nonnegBound), ?_⟩
  intro values hFeas q hq
  cases values with
  | nil => cases hq
  | cons t values =>
    obtain ⟨hValues, ht⟩ := (listed_objective_coordinate_feasible_iff lp t values).mp hFeas
    rcases List.mem_cons.mp hq with rfl | hq
    · rw [ht]
      exact (listed_dot_abs_le lp.1 values (le_max_left _ _) (fun w hw => (hBound values hValues w hw).trans
        (le_max_right _ _))).trans (le_max_right _ _)
    · exact (hBound values hValues q hq).trans ((le_max_right _ _).trans (le_max_left _ _))

private theorem slack_objective_coordinate_feasible (G : Instance) (x : Point G) (hx : G.BaseFeasible x) (Z : Shore G) :
    ∃ values, ListedLPFeasible (listedObjectiveCoordinateLP (listedBoxedSlackLP G x Z)) values := by
  obtain ⟨values, hFeas, hValue, _⟩ := listed_slack_lp_optimum_exists G x hx Z
  exact ⟨G.leastSlack x Z :: values, (listed_objective_coordinate_feasible_iff _ _ _).mpr ⟨hFeas, hValue.symm⟩⟩

private theorem slack_normalization_lp_bounded (G : Instance) (x : Point G) (Z : Shore G) (t : ℚ) :
    ListedLPBounded (slackNormalizationLP G x Z t) := by
  obtain ⟨bound, h⟩ := boxed_slack_lp_bounded G x Z
  exact ⟨bound, fun values hFeas =>
    h values ((slack_normalization_feasible_iff G x Z t values).mp hFeas).1⟩

private noncomputable def solveNormalizedSlackMachine (lift normalize optimize : PolyMachine) : PolyMachine :=
  let first := composePolyMachines takeFramePayloadMachine (composePolyMachines lift optimize)
  let second := composePolyMachines (framePolyMachine first false) (composePolyMachines normalize optimize)
  pairOutputMachine keepFrameContextMachine second

/-- Two applications of the same bounded rational LP optimizer suffice.
The first returns the optimal value in a dedicated column, and the second
finds a normalized optimum with that value. -/
private theorem solve_normalized_slack_machine_computes (lift normalize optimize : PolyMachine)
    (hOptimize : ComputesBoundedListedLPs optimize) (G : Instance) (x : Point G) (Z : Shore G) (hx : G.BaseFeasible x)
    (hLift : lift.computes (boxedSlackLPWord G x Z) (listedLPWord (listedObjectiveCoordinateLP (listedBoxedSlackLP G x Z))))
    (hNormalize : ∀ rest : List ℚ,
      normalize.computes
        (slackContextWord (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) (boxedSlackLPWord G x Z))
          ((G.leastSlack x Z :: rest).flatMap ratWord))
        (listedLPWord (slackNormalizationLP G x Z (G.leastSlack x Z)))) :
    ∃ values, ListedLPOptimal (listedBoxedSlackLP G x Z) values ∧
      NormalizedSlackAssignment G (slackLPAssignmentFromList G values) ∧
      (solveNormalizedSlackMachine lift normalize optimize).computes
        (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) (boxedSlackLPWord G x Z))
        (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) (values.flatMap ratWord)) := by
  let lp := listedBoxedSlackLP G x Z
  let wire := graphWord G ++ pointWord x ++ shoreWord Z
  let lpWord := boxedSlackLPWord G x Z
  let lifted := listedObjectiveCoordinateLP lp
  have hLiftRectangular := objective_coordinate_lp_rectangular lp (boxed_slack_lp_rectangular G x Z)
  have hLiftBounded := objective_coordinate_lp_bounded lp (boxed_slack_lp_bounded G x Z)
  obtain ⟨first, hFirstOpt, hFirst⟩ := hOptimize lifted hLiftRectangular hLiftBounded
    (slack_objective_coordinate_feasible G x hx Z)
  obtain ⟨rest, hFirstValues, _⟩ :=
    slack_objective_coordinate_optimum G x hx Z first hFirstOpt.1 hFirstOpt.2
  rw [hFirstValues] at hFirst
  let value := G.leastSlack x Z
  let normalized := slackNormalizationLP G x Z value
  obtain ⟨values, hSecondOpt, hSecond⟩ := hOptimize normalized (slack_normalization_lp_rectangular G x Z value)
    (slack_normalization_lp_bounded G x Z value) (slack_normalization_feasible G x hx Z value rfl)
  obtain ⟨hFeas, hOpt, hNorm⟩ := slack_normalization_optimum G x hx Z value rfl values hSecondOpt.1 hSecondOpt.2
  refine ⟨values, ⟨hFeas, hOpt⟩, hNorm, ?_⟩
  have hGet := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes wire lpWord)
    (compose_poly_machines_computes _ _ _ _ _ hLift hFirst)
  have hFirstFramed := frame_machine_retains_input _ (slackContextWord wire lpWord)
    ((value :: rest).flatMap ratWord) hGet
  have hSecondRun := compose_poly_machines_computes _ _ _ _ _ hFirstFramed
    (compose_poly_machines_computes _ _ _ _ _ (hNormalize rest) hSecond)
  exact pair_output_machine_computes _ _ _ _ _ (keep_frame_context_machine_computes wire lpWord) hSecondRun

private theorem least_slack_from_bounded_lp_optimizer (prepare lift normalize optimize : PolyMachine)
    (hPrepare : ∀ (G : Instance) (x : Point G) (Z : Shore G), G.BaseFeasible x →
      prepare.computes (graphWord G ++ pointWord x ++ shoreWord Z) (boxedSlackLPWord G x Z))
    (hLift : ∀ (G : Instance) (x : Point G) (Z : Shore G),
      lift.computes (boxedSlackLPWord G x Z) (listedLPWord (listedObjectiveCoordinateLP (listedBoxedSlackLP G x Z))))
    (hNormalize : ∀ (G : Instance) (x : Point G) (Z : Shore G) (value : ℚ) (rest : List ℚ),
      normalize.computes
        (slackContextWord (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) (boxedSlackLPWord G x Z))
          ((value :: rest).flatMap ratWord))
        (listedLPWord (slackNormalizationLP G x Z value)))
    (hOptimize : ComputesBoundedListedLPs optimize) :
    ∃ machine : PolyMachine, ∀ (G : Instance) (x : Point G), G.BaseFeasible x →
      ∀ U : Shore G, ∃ (p : Fin G.n → ℚ) (D : List (Shore G)),
        D.Nodup ∧ G.admissibleFamily D.toFinset ∧ G.sameCutParity D.toFinset U ∧
        G.slackPotential x p ∧ (∑ v ∈ U, p v) = G.leastSlack x U ∧
        G.familySlack x D.toFinset = G.leastSlack x U ∧
        machine.computes (graphWord G ++ pointWord x ++ shoreWord (G := G) U)
          ((List.ofFn p).flatMap ratWord ++ shoreListWord (G := G) D) := by
  obtain ⟨finish, hFinish⟩ := slack_certificate_for_normalized_lp_exists
  refine least_slack_from_machine_stages prepare (solveNormalizedSlackMachine lift normalize optimize) finish
    (fun G values => NormalizedSlackAssignment G (slackLPAssignmentFromList G values)) hPrepare ?_ hFinish
  intro G x Z hx
  obtain ⟨values, ⟨hFeas, hOpt⟩, hValid, hSolve⟩ :=
    solve_normalized_slack_machine_computes lift normalize optimize hOptimize G x Z hx (hLift G x Z)
      (hNormalize G x Z (G.leastSlack x Z))
  exact ⟨values, hFeas, hOpt, hValid, hSolve⟩

end BoundedWeights.ExactLP
