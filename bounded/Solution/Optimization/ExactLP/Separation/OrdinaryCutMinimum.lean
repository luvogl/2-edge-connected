module

public import Solution.Optimization.ExactLP.Separation.OrdinaryCutLPEncoding
public import Solution.Optimization.ExactLP.Separation.PairCutThresholdMasks
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Separation.GreedyCutPotential
import all Solution.Optimization.ExactLP.Separation.OrdinaryCutLP
import all Solution.Optimization.ExactLP.Separation.OrdinaryCutLPEncoding
import all Solution.Optimization.ExactLP.Separation.OrdinaryCutRelaxation
import all Solution.Optimization.ExactLP.Separation.PairCutThresholdMasks
import all Solution.Optimization.ExactLP.Slack.BinaryLPAssignment
import all Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Slack.LPCertificate
import all Solution.Optimization.ExactLP.Slack.LPOptimalFaceEncoding
import all Solution.Optimization.ExactLP.Slack.OptimizationReduction
import all Solution.Optimization.ExactLP.Slack.PotentialReport

/-! # Recovering a minimum ordinary cut and its value -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private noncomputable def solveCutLPMachine : PolyMachine :=
  let value := composePolyMachines takeFramePayloadMachine negateRationalWordMachine
  let assignment := composePolyMachines keepFrameContextMachine lpFeasibleAssignmentMachine
  composePolyMachines lpOptimalFaceAndValueMachine (pairOutputMachine value assignment)

private theorem solve_cut_lp_machine_computes (lp : ListedRationalLP) (hRect : ListedLPRectangular lp)
    (hBounded : ListedLPBounded lp) (hFeasible : ∃ values, ListedLPFeasible lp values) :
    ∃ values, ListedLPOptimal lp values ∧
      solveCutLPMachine.computes (listedLPWord lp)
        (slackContextWord (ratWord (-listedDot lp.1 values)) (values.flatMap ratWord)) := by
  obtain ⟨optimal, hOptimal, hFace⟩ := lp_optimal_face_and_value_machine_computes lp hRect hBounded hFeasible
  let value := listedDot lp.1 optimal
  let face := listedLPObjectiveFloor lp value
  have hFeas : ListedLPFeasible face optimal :=
    (listed_lp_optimal_face_feasible lp optimal optimal hOptimal).mpr hOptimal
  obtain ⟨values, hAssignment, hRun⟩ := lp_feasible_assignment_machine_computes face
    (listed_lp_objective_floor_rectangular lp value hRect)
    (listed_lp_objective_floor_bounded lp value hBounded) ⟨optimal, hFeas⟩
  have hOpt := (listed_lp_optimal_face_feasible lp optimal values hOptimal).mp hAssignment
  have hValue : value = listedDot lp.1 values := (hOpt.2 optimal hOptimal.1).antisymm (hOptimal.2 values hOpt.1)
  have hCost := compose_poly_machines_computes _ _ _ _ _
    (take_frame_payload_computes (listedLPWord face) (ratWord value)) (negate_rational_word_machine_computes value)
  have hValues := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (listedLPWord face) (ratWord value)) hRun
  have hOut := compose_poly_machines_computes _ _ _ _ _ hFace
    (pair_output_machine_computes _ _ _ _ _ hCost hValues)
  change solveCutLPMachine.computes (listedLPWord lp)
    (slackContextWord (ratWord (-value)) (values.flatMap ratWord)) at hOut
  rw [hValue] at hOut
  exact ⟨values, hOpt, hOut⟩

private noncomputable def ordinaryCutOptimumMachine : PolyMachine :=
  composePolyMachines ordinaryCutLPEncoder solveCutLPMachine

private theorem ordinary_cut_optimum_machine_computes (G : Instance) (x : Point G) (s t : Fin G.n)
    (hne : s ≠ t) :
    let lp := ordinaryCutLP G x s t
    ∃ values, ListedLPOptimal lp values ∧
      ordinaryCutOptimumMachine.computes (ordinaryCutRequestWord G x s t)
        (slackContextWord (ratWord (-listedDot lp.1 values)) (values.flatMap ratWord)) := by
  obtain ⟨values, hOpt, hRun⟩ := solve_cut_lp_machine_computes (ordinaryCutLP G x s t)
    (ordinary_cut_lp_rectangular G x s t) (ordinary_cut_lp_bounded G x s t) (ordinary_cut_lp_feasible G x s t hne)
  exact ⟨values, hOpt, compose_poly_machines_computes _ _ _ _ _ (ordinary_cut_lp_encoder_computes G x s t) hRun⟩

private noncomputable def ordinaryTopLevelBitMachine : PolyMachine :=
  composePolyMachines topLevelEntryMachine keepFrameContextMachine

private theorem ordinary_top_level_bit_machine_computes (G : Instance) (values : List ℚ)
    (i : Fin G.n) (hi : G.n ≤ values.length) :
    ordinaryTopLevelBitMachine.computes (slackContextWord (unaryNatWord i.val) (values.flatMap ratWord))
      [decide (i ∈ cutLevel (ordinaryAssignmentVertex G values) univ 1)] := by
  let p := (1 : ℚ) ≤ assignmentAt values i.val
  have hEntry := top_level_entry_machine_computes values i.val (i.isLt.trans_le hi)
  have hFrame := keep_frame_context_machine_computes ([decide p] : Word) []
  have hWord : slackContextWord [decide p] [] = batchEntryWord [decide p] := by
    simp only [slackContextWord, batchEntryWord, List.append_nil]
  rw [hWord] at hFrame
  have hRun := compose_poly_machines_computes _ _ _ _ _ hEntry hFrame
  have hMem : i ∈ cutLevel (ordinaryAssignmentVertex G values) univ 1 ↔ p := by
    unfold cutLevel
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩
  have hBit : decide p = decide (i ∈ cutLevel (ordinaryAssignmentVertex G values) univ 1) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using hMem.symm
  rw [hBit] at hRun
  exact hRun

private noncomputable def ordinaryReadOptimumMachine : PolyMachine :=
  let result := takeFramePayloadMachine
  let values := composePolyMachines result takeFramePayloadMachine
  let mask := composePolyMachines (pairOutputMachine keepFrameContextMachine values)
    (unaryIndexedBatchMachine ordinaryTopLevelBitMachine)
  pairOutputMachine (composePolyMachines result keepFrameContextMachine) mask

private theorem ordinary_read_optimum_machine_computes (G : Instance) (values : List ℚ) (hLen : G.n ≤ values.length)
    (value : ℚ) :
    let U := cutLevel (ordinaryAssignmentVertex G values) univ 1
    ordinaryReadOptimumMachine.computes
      (slackContextWord (unaryNatWord G.n) (slackContextWord (ratWord value) (values.flatMap ratWord)))
      (slackContextWord (ratWord value) (shoreWord U)) := by
  let U := cutLevel (ordinaryAssignmentVertex G values) univ 1
  let width := unaryNatWord G.n
  let cost := ratWord value
  let data := values.flatMap ratWord
  have hOptimum := take_frame_payload_computes width (slackContextWord cost data)
  have hCost := compose_poly_machines_computes _ _ _ _ _ hOptimum (keep_frame_context_machine_computes cost data)
  have hData := compose_poly_machines_computes _ _ _ _ _ hOptimum (take_frame_payload_computes cost data)
  have hBatch := unary_indexed_batch_machine_computes ordinaryTopLevelBitMachine G.n data
    (fun i => [decide (i ∈ U)]) (fun i => ordinary_top_level_bit_machine_computes G values i hLen)
  rw [← List.map_eq_flatMap, ← List.ofFn_eq_map] at hBatch
  have hMask := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _
      (keep_frame_context_machine_computes width (slackContextWord cost data)) hData) hBatch
  exact pair_output_machine_computes _ _ _ _ _ hCost hMask

private noncomputable def ordinaryPairMinimumMachine : PolyMachine :=
  let width := composePolyMachines ordinary_request_dimensions_machine keepFrameContextMachine
  composePolyMachines (pairOutputMachine width ordinaryCutOptimumMachine) ordinaryReadOptimumMachine

private theorem ordinary_pair_minimum_machine_computes (G : Instance) (x : Point G) (hx : ∀ e, 0 ≤ x e)
    (s t : Fin G.n) (hne : s ≠ t) :
    ∃ U : Shore G, s ∈ U ∧ t ∉ U ∧
      (∀ W : Shore G, s ∈ W → t ∉ W → ordinaryCutValue G x U ≤ ordinaryCutValue G x W) ∧
      ordinaryPairMinimumMachine.computes (ordinaryCutRequestWord G x s t)
        (slackContextWord (ratWord (ordinaryCutValue G x U)) (shoreWord U)) := by
  obtain ⟨values, hOpt, hResult⟩ := ordinary_cut_optimum_machine_computes G x s t hne
  obtain ⟨hs, ht, hValue, hMin⟩ := ordinary_cut_lp_optimal_shore G x hx s t values hOpt
  let U := cutLevel (ordinaryAssignmentVertex G values) univ 1
  change ordinaryCutValue G x U = -listedDot (ordinaryCutObjective G x) values at hValue
  change ordinaryCutOptimumMachine.computes (ordinaryCutRequestWord G x s t)
    (slackContextWord (ratWord (-listedDot (ordinaryCutObjective G x) values)) (values.flatMap ratWord)) at hResult
  rw [← hValue] at hResult
  have hLen : G.n ≤ values.length := by
    rw [hOpt.1.1]
    simp only [ordinaryCutLP, ordinaryCutObjective, List.length_append, List.length_replicate, List.length_ofFn, Nat.le_add_right]
  have hN := compose_poly_machines_computes _ _ _ _ _ (ordinary_request_dimensions_machine_computes G x s t)
    (keep_frame_context_machine_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord (G.f + G.m)) []))
  exact ⟨U, hs, ht, hMin, compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hN hResult)
    (ordinary_read_optimum_machine_computes G values hLen (ordinaryCutValue G x U))⟩

end BoundedWeights.ExactLP
