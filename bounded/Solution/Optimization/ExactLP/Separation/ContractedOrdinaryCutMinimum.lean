module

public import Solution.Optimization.ExactLP.Separation.ContractedOrdinaryCutLPEncoding
public import Solution.Optimization.ExactLP.Separation.OrdinaryCutMinimum
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Separation.ContractedOrdinaryCutLP
import all Solution.Optimization.ExactLP.Separation.ContractedOrdinaryCutLPEncoding
import all Solution.Optimization.ExactLP.Separation.GreedyCutPotential
import all Solution.Optimization.ExactLP.Separation.OddCuts
import all Solution.Optimization.ExactLP.Separation.OrdinaryCutLP
import all Solution.Optimization.ExactLP.Separation.OrdinaryCutMinimum
import all Solution.Optimization.ExactLP.Separation.OrdinaryCutRelaxation
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.LPCertificate

/-! # Exact minimum ordinary cuts respecting contracted blocks -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private noncomputable def ordinaryContractedPairMinimumMachine : PolyMachine :=
  let width := composePolyMachines ordinaryContractedDimensionsMachine keepFrameContextMachine
  let solution := composePolyMachines ordinaryContractedCutLPEncoder solveCutLPMachine
  composePolyMachines (pairOutputMachine width solution) ordinaryReadOptimumMachine

/-- Find a cheapest separating shore without splitting any designated block. -/
private theorem ordinary_contracted_pair_minimum_machine_computes (G : Instance) (x : Point G)
    (hx : ∀ e, 0 ≤ x e) (s t : Fin G.n) (hne : s ≠ t) (blocks : List (Shore G))
    (hs : ∀ B ∈ blocks, s ∉ B) :
    ∃ U : Shore G, MinimumPairCut blocks (ordinaryCutValue G x) s t U ∧
      ordinaryContractedPairMinimumMachine.computes (ordinaryContractedCutRequestWord G x s t blocks)
        (slackContextWord (ratWord (ordinaryCutValue G x U)) (shoreWord U)) := by
  let lp := ordinaryContractedCutLP G x s t blocks
  obtain ⟨values, hOpt, hRun⟩ := solve_cut_lp_machine_computes lp
    (ordinary_contracted_cut_rectangular G x s t blocks)
    (ordinary_contracted_cut_bounded G x s t blocks)
    (ordinary_contracted_cut_feasible G x s t hne blocks hs)
  let U := cutLevel (ordinaryAssignmentVertex G values) univ 1
  obtain ⟨hCut, hValue⟩ := ordinary_contracted_cut_optimal_shore G x hx s t blocks values hOpt
  change ordinaryCutValue G x U = -listedDot lp.1 values at hValue
  rw [← hValue] at hRun
  have hSolution := compose_poly_machines_computes _ _ _ _ _
    (ordinary_contracted_cut_lp_encoder_computes G x s t blocks) hRun
  let request := ordinaryCutRequestWord G x s t
  let rest := slackContextWord (unaryNatWord blocks.length) (wordBatch (blocks.map (ordinaryBlockMaskWord G)))
  have hDim := compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes request rest)
    (ordinary_request_dimensions_machine_computes G x s t)
  have hWidth := compose_poly_machines_computes _ _ _ _ _ hDim
    (keep_frame_context_machine_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord (G.f + G.m)) []))
  have hLength : G.n ≤ values.length := by
    rw [hOpt.1.1]
    simp only [lp, ordinaryContractedCutLP, ordinaryCutLP, ordinaryCutObjective, List.length_append,
      List.length_replicate, List.length_ofFn, Nat.le_add_right]
  exact ⟨U, hCut, compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hWidth hSolution)
    (ordinary_read_optimum_machine_computes G values hLength (ordinaryCutValue G x U))⟩

end BoundedWeights.ExactLP
