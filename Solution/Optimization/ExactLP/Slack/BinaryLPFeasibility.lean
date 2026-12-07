module

public import Solution.Optimization.ExactLP.Slack.BinaryLPEllipsoidInitial
public import Solution.Optimization.ExactLP.Slack.BinaryLPEllipsoidRun
public import Solution.Optimization.ExactLP.Slack.ListedLPZeroCoordinateEncoding
import all Solution.Optimization.ExactLP.Slack.BinaryLPEllipsoidInitial
import all Solution.Optimization.ExactLP.Slack.BinaryLPEllipsoidRun
import all Solution.Optimization.ExactLP.Slack.ListedLPZeroCoordinateEncoding
import Solution.Optimization.ExactLP.Imports

/-! # Exact polynomial-time feasibility of a bounded listed rational LP -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private noncomputable def binaryLPEllipsoidFeasibleMachine : PolyMachine :=
  let initial := pairOutputMachine binaryLPEllipsoidInitialMachine ellipsoidLoopParametersMachine
  composePolyMachines (composePolyMachines initial binaryLPEllipsoidRunMachine) binarySecondBitMachine

private theorem binary_lp_ellipsoid_feasible_machine_computes (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (hn : 2 ≤ lp.1.length) :
    binaryLPEllipsoidFeasibleMachine.computes (listedLPWord lp) [rationalEllipsoidFeasible lp hr] := by
  let L := (listedLPWord lp).length
  let n := lp.1.length
  let steps := lpEllipsoidCutCount L n
  let grid := ellipsoidGridExponent n steps
  let outer := lpEllipsoidOuterExponent L n
  let width := ellipsoidSlotWidth grid outer steps
  let A := listedLPCoefficients lp hr
  let b := listedLPRhs lp
  let final := rationalEllipsoidRun A b L steps steps
  let raw := rationalEllipsoidStateWord grid width final
  let slots := raw.drop 2
  have hInitial := pair_output_machine_computes _ _ _ _ _
    (binary_lp_ellipsoid_initial_machine_computes lp hr) (ellipsoid_loop_parameters_machine_computes lp)
  have hRun := compose_poly_machines_computes _ _ _ _ _ hInitial (binary_lp_ellipsoid_run_machine_computes lp hr hn)
  have hRead : binarySecondBitMachine.computes raw [final.answer.getD false] :=
    compose_poly_machines_computes _ _ _ _ _
      (drop_head_machine_computes (final.answer.isSome :: final.answer.getD false :: slots))
      (head_bit_machine_computes (final.answer.getD false) slots)
  have hAnswer : rationalEllipsoidFeasible lp hr = final.answer.getD false := by
    unfold rationalEllipsoidFeasible
    dsimp only
    rw [rational_ellipsoid_finish_eq_run, Nat.zero_add]
  rw [hAnswer]
  exact compose_poly_machines_computes _ _ _ _ _ hRun hRead

private noncomputable def binaryBoundedLPFeasibleMachine : PolyMachine :=
  let pad := composePolyMachines listedLPZeroCoordinateEncoder listedLPZeroCoordinateEncoder
  composePolyMachines pad binaryLPEllipsoidFeasibleMachine

private theorem binary_bounded_lp_feasible_machine_computes (lp : ListedRationalLP) (hr : ListedLPRectangular lp) :
    binaryBoundedLPFeasibleMachine.computes (listedLPWord lp) [rationalBoundedLPFeasible lp hr] := by
  let padded := ellipsoidPaddedLP lp
  have hPad := compose_poly_machines_computes _ _ _ _ _ (listed_lp_zero_coordinate_encoder_computes lp hr)
    (listed_lp_zero_coordinate_encoder_computes (listedLPZeroCoordinate lp) (listed_lp_zero_coordinate_rectangular lp hr))
  have hn : 2 ≤ padded.1.length := by simp [padded, ellipsoidPaddedLP, listedLPZeroCoordinate]
  exact compose_poly_machines_computes _ _ _ _ _ hPad
    (binary_lp_ellipsoid_feasible_machine_computes padded (ellipsoid_padded_lp_rectangular lp hr) hn)

/-- Decide feasibility from the original encoded LP, including zero-column
and one-column systems. -/
private theorem binary_bounded_lp_feasible_machine_correct (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (hb : ListedLPBounded lp) :
    ∃ answer : Bool, (answer = true ↔ ∃ values, ListedLPFeasible lp values) ∧
      binaryBoundedLPFeasibleMachine.computes (listedLPWord lp) [answer] :=
  ⟨rationalBoundedLPFeasible lp hr, rational_bounded_lp_feasible_iff lp hr hb,
    binary_bounded_lp_feasible_machine_computes lp hr⟩

end BoundedWeights.ExactLP
