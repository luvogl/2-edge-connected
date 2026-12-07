module

public import Solution.Optimization.ExactLP.Separation.PairCutLPBalance
public import Solution.Optimization.ExactLP.Separation.PairCutLPHeader
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Separation.GreedyCutPotential
import all Solution.Optimization.ExactLP.Separation.OddCuts
import all Solution.Optimization.ExactLP.Separation.PairCutLPBalance
import all Solution.Optimization.ExactLP.Separation.PairCutLPHeader
import all Solution.Optimization.ExactLP.Separation.PairCutLPMatrix
import all Solution.Optimization.ExactLP.Separation.PairCutLPObjective
import all Solution.Optimization.ExactLP.Separation.PairCutLPSolver
import all Solution.Optimization.ExactLP.Separation.PairCutSparseLPEncoding
import all Solution.Optimization.ExactLP.Slack.BinaryLPAssignment
import all Solution.Optimization.ExactLP.Slack.LPCertificate
import all Solution.Optimization.ExactLP.Slack.LPOptimalFaceEncoding
import all Solution.Optimization.ExactLP.Slack.OptimizationReduction
import all Solution.Optimization.ExactLP.Slack.PotentialReport

/-! # The complete encoder and optimizer for a pair-cut request -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private noncomputable def pairCutLPEncoder : PolyMachine :=
  concatenateOutputsMachine pairCutLPHeaderMachine
    (concatenateOutputsMachine pairCutLPObjectiveMachine
      (concatenateOutputsMachine pairCutSparseLPRowsMachine pairCutLPBalanceRowsMachine))

private theorem pair_cut_lp_encoder_computes (G : Instance) (x : Point G)
    (s t : G.GadgetVertex) (blocks : List (Finset G.GadgetVertex)) :
    pairCutLPEncoder.computes (pairCutRequestWord G x s t blocks)
      (listedLPWord (listedPairCutLP G x blocks s t)) := by
  have h := concatenate_outputs_machine_computes (pair_cut_lp_header_machine_computes G x s t blocks)
    (concatenate_outputs_machine_computes (pair_cut_lp_objective_machine_computes G x s t blocks)
      (concatenate_outputs_machine_computes (pair_cut_sparse_lp_rows_machine_computes G x s t blocks)
        (pair_cut_lp_balance_rows_machine_computes G x s t blocks)))
  simpa only [pairCutLPEncoder, listedLPWord, listedPairCutLP, List.length_map, pair_cut_split_row_order,
    List.flatMap_map, List.flatMap_append, Function.comp_def, List.append_assoc] using h

private noncomputable def pairCutLPOptimizer : PolyMachine :=
  let face := composePolyMachines pairCutLPEncoder lpOptimalFaceAndValueMachine
  let cost := composePolyMachines takeFramePayloadMachine negateRationalWordMachine
  let assignment := composePolyMachines keepFrameContextMachine lpFeasibleAssignmentMachine
  composePolyMachines face (pairOutputMachine cost assignment)

/-- Keep the negated optimum value alongside the optimal assignment. -/
private theorem pair_cut_lp_optimizer_computes (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (s t : G.GadgetVertex) (blocks : List (Finset G.GadgetVertex))
    (hs : ∀ B ∈ blocks, s ∉ B) (hst : s ≠ t) :
    ∃ values : List ℚ, ListedLPOptimal (listedPairCutLP G x blocks s t) values ∧
      pairCutLPOptimizer.computes (pairCutRequestWord G x s t blocks)
        (slackContextWord (ratWord (-listedDot (listedPairCutLP G x blocks s t).1 values))
          (values.flatMap ratWord)) := by
  let lp := listedPairCutLP G x blocks s t
  have hRect := listed_pair_cut_lp_rectangular G x blocks s t
  have hBounded := listed_pair_cut_lp_bounded G x blocks s t
  obtain ⟨optimal, hOptimal, hFace⟩ := lp_optimal_face_and_value_machine_computes lp hRect hBounded
    (listed_pair_cut_lp_has_point G x hx blocks s t hs hst)
  let value := listedDot lp.1 optimal
  let face := listedLPObjectiveFloor lp value
  have hFaceFeasible : ListedLPFeasible face optimal :=
    (listed_lp_optimal_face_feasible lp optimal optimal hOptimal).mpr hOptimal
  obtain ⟨values, hAssignment, hAssignmentRun⟩ := lp_feasible_assignment_machine_computes face
    (listed_lp_objective_floor_rectangular lp value hRect)
    (listed_lp_objective_floor_bounded lp value hBounded) ⟨optimal, hFaceFeasible⟩
  have hOpt := (listed_lp_optimal_face_feasible lp optimal values hOptimal).mp hAssignment
  have hValue : value = listedDot lp.1 values :=
    (hOpt.2 optimal hOptimal.1).antisymm (hOptimal.2 values hOpt.1)
  have hCost := compose_poly_machines_computes _ _ _ _ _
    (take_frame_payload_computes (listedLPWord face) (ratWord value))
    (negate_rational_word_machine_computes value)
  have hAssignmentOut := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (listedLPWord face) (ratWord value)) hAssignmentRun
  have hCostAndAssignment := pair_output_machine_computes _ _ _ _ _ hCost hAssignmentOut
  have hRun := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (pair_cut_lp_encoder_computes G x s t blocks) hFace)
    hCostAndAssignment
  change pairCutLPOptimizer.computes (pairCutRequestWord G x s t blocks)
    (slackContextWord (ratWord (-value)) (values.flatMap ratWord)) at hRun
  rw [hValue] at hRun
  exact ⟨values, hOpt, hRun⟩

end BoundedWeights.ExactLP
