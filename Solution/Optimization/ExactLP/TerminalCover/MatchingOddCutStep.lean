module

public import Solution.Optimization.ExactLP.TerminalCover.MatchingOddCutEncoding
import all Solution.Optimization.ExactLP.Machines.Batch
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Separation.ContractedOrdinaryCutLPEncoding
import all Solution.Optimization.ExactLP.Separation.ContractedOrdinaryCutMinimum
import all Solution.Optimization.ExactLP.Separation.GadgetSearchEncoding
import all Solution.Optimization.ExactLP.Separation.GadgetSearchStep
import all Solution.Optimization.ExactLP.Separation.GadgetTerminalSelection
import all Solution.Optimization.ExactLP.Separation.OddCutWorklist
import all Solution.Optimization.ExactLP.Separation.PairCutLPHeader
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.ResidualQueries
import all Solution.Optimization.ExactLP.TerminalCover.MatchingCutQueries
import all Solution.Optimization.ExactLP.TerminalCover.MatchingOddCutEncoding

/-! # A verified step of the perfect-matching odd-cut search -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private theorem block_batch_count_machine_computes (entries : List Word) :
    pairCutBlockCountMachine.computes (wordBatch entries) (unaryNatWord entries.length) := by
  have h := batch_machine_on_entries (mapWordMachine (fun _ => []) [true]) entries id (fun _ => [true])
    (fun r _ => constant_word_machine_computes r [true])
  simpa only [pairCutBlockCountMachine, List.map_id_fun, id_eq, List.flatMap_def, List.map_const',
    List.flatten_replicate_singleton, unaryNatWord] using h

private def matchingOddCutTaskWord (G : Instance) (x : Point G) (task : OddCutTask (matchingMaskGeometry G).GadgetVertex) :
    Word :=
  slackContextWord (graphWord G) (slackContextWord (pointWord x) (gadgetOddCutTaskWord (matchingMaskGeometry G) task))

private def matchingActiveTaskWord (G : Instance) (x : Point G) (task : OddCutTask (matchingMaskGeometry G).GadgetVertex)
    (ranks : Word) : Word :=
  slackContextWord (graphWord G)
    (slackContextWord (pointWord x) (slackContextWord ranks (gadgetOddCutTaskWord (matchingMaskGeometry G) task)))

private noncomputable def matchingSolveActiveTaskMachine : PolyMachine :=
  let afterGraph := takeFramePayloadMachine
  let guide := composePolyMachines afterGraph keepFrameContextMachine
  let inner := composePolyMachines afterGraph takeFramePayloadMachine
  let ranks := composePolyMachines inner keepFrameContextMachine
  let task := composePolyMachines inner takeFramePayloadMachine
  let blocks := composePolyMachines task takeFramePayloadMachine
  let counted := pairOutputMachine (composePolyMachines blocks pairCutBlockCountMachine) blocks
  let ordinary := pairOutputMachine keepFrameContextMachine (pairOutputMachine guide ranks)
  let cut := composePolyMachines (pairOutputMachine ordinary counted) ordinaryContractedPairMinimumMachine
  let answer := composePolyMachines cut (framePolyMachine (mapWordMachine (fun b => batchEntryWord [b]) []) true)
  composePolyMachines (pairOutputMachine task (pairOutputMachine ranks answer)) gadgetReadCutDecisionMachine

set_option maxHeartbeats 850000 in
private theorem matching_solve_active_task_machine_computes {n m : ℕ}
    (hn : 2 ≤ n) (ends : Fin m → Fin n × Fin n) (hEnds : ∀ e, (ends e).1 ≠ (ends e).2)
    (x : Fin m → ℚ) (hx : ∀ e, 0 ≤ x e) :
    let G := matchingCutInstance hn ends hEnds
    let M := matchingMaskGeometry G
    ∀ (root task : OddCutTask M.GadgetVertex) (_ : OddCutTask.Valid root (encodedMatchingCutCost G x) 1 task)
      (s t : M.GadgetVertex), s ∈ task.terminals → t ∈ task.terminals → s ≠ t →
      ∃ result, OddCutDecision.Correct root task (encodedMatchingCutCost G x) 1 result ∧
        matchingSolveActiveTaskMachine.computes
          (matchingActiveTaskWord G x task (pairCutTerminalRanksWord M s t)) (gadgetOddCutDecisionWord M result) := by
  dsimp only
  let G := matchingCutInstance hn ends hEnds
  let M := matchingMaskGeometry G
  intro root task hTask s t hs ht hne
  let project := matchingMaskProject G
  let e := matchingMaskEquiv G
  let blocks := task.blocks.map project
  have hSource : ∀ B ∈ blocks, e s ∉ B := by
    intro B hB hMem
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    apply (disjoint_left.mp (hTask.active A hA)) _ hs
    simpa only [e, Equiv.symm_apply_apply] using (mem_map_equiv.mp hMem)
  obtain ⟨U, hMin, hCutMachine⟩ :=
    matching_contracted_cut_query_computes hn ends hEnds x hx (e s) (e t) (e.injective.ne hne) blocks hSource
  let Y := U.map e.symm.toEmbedding
  obtain ⟨hY, hProj⟩ := matching_mask_project_minimum G x task.blocks s t U hMin
  change matchingMaskProject G Y = U at hProj
  have hValue : encodedMatchingCutCost G x Y = matchingCutMass ends x U := by
    change matchingCutMass ends x (matchingMaskProject G Y) = _
    rw [hProj]
  let ranks := pairCutTerminalRanksWord M s t
  let job := gadgetOddCutTaskWord M task
  let inner := slackContextWord ranks job
  let outer := slackContextWord (pointWord (G := G) x) inner
  have hGraph := keep_frame_context_machine_computes (graphWord G) outer
  have hOuter := take_frame_payload_computes (graphWord G) outer
  have hGuide := compose_poly_machines_computes _ _ _ _ _ hOuter
    (keep_frame_context_machine_computes (pointWord (G := G) x) inner)
  have hInner := compose_poly_machines_computes _ _ _ _ _ hOuter
    (take_frame_payload_computes (pointWord (G := G) x) inner)
  have hRanks := compose_poly_machines_computes _ _ _ _ _ hInner (keep_frame_context_machine_computes ranks job)
  have hJob := compose_poly_machines_computes _ _ _ _ _ hInner (take_frame_payload_computes ranks job)
  have hBlocks := compose_poly_machines_computes _ _ _ _ _ hJob
    (take_frame_payload_computes (pairCutBlockMaskWord M task.terminals) (gadgetBlockListWord M task.blocks))
  have hBlocksWire : gadgetBlockListWord M task.blocks = wordBatch (blocks.map (ordinaryBlockMaskWord G)) := by
    simp only [gadgetBlockListWord, M, blocks, project, List.map_map, Function.comp_def]
    apply congrArg wordBatch
    exact List.map_congr_left (fun B _ => matching_mask_word_eq G B)
  rw [hBlocksWire] at hBlocks
  have hCount := compose_poly_machines_computes _ _ _ _ _ hBlocks
    (block_batch_count_machine_computes (blocks.map (ordinaryBlockMaskWord G)))
  rw [List.length_map] at hCount
  have hRanksOrdinary := hRanks
  rw [show ranks = pairedAddressWord (e s).val (e t).val from matching_mask_ranks G s t] at hRanksOrdinary
  have hRequest := pair_output_machine_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hGraph (pair_output_machine_computes _ _ _ _ _ hGuide hRanksOrdinary))
    (pair_output_machine_computes _ _ _ _ _ hCount hBlocks)
  have hCut := compose_poly_machines_computes _ _ _ _ _ hRequest hCutMachine
  have hMask := ordinary_mask_from_shore_machine_computes G U
  have hMaskEq : ordinaryBlockMaskWord G U = pairCutBlockMaskWord M Y := by
    rw [show pairCutBlockMaskWord M Y = ordinaryBlockMaskWord G (matchingMaskProject G Y) from matching_mask_word_eq G Y,
      hProj]
  rw [hMaskEq] at hMask
  have hAnswer := compose_poly_machines_computes _ _ _ _ _ hCut
    (frame_machine_maps_payload _ _ _ _ hMask)
  rw [← hValue] at hAnswer
  have hRead := encoded_cut_decision_machine_computes M (encodedMatchingCutCost G x) task s t Y
  exact ⟨_, decide_odd_cut_task_correct (encoded_matching_cost_symmetric G x)
    (encoded_matching_cost_submodular G x hx) hTask hs ht hY,
    compose_poly_machines_computes _ _ _ _ _
      (pair_output_machine_computes _ _ _ _ _ hJob (pair_output_machine_computes _ _ _ _ _ hRanks hAnswer)) hRead⟩

private noncomputable def matchingOddCutTaskMachine : PolyMachine :=
  encodedOddCutTaskMachine matchingSolveActiveTaskMachine

/-- Perform one odd-cut worklist task, selecting its active pair and either
returning an odd shore or emitting the child tasks. -/
private theorem matching_odd_cut_task_machine_computes {n m : ℕ}
    (hn : 2 ≤ n) (ends : Fin m → Fin n × Fin n) (hEnds : ∀ e, (ends e).1 ≠ (ends e).2)
    (x : Fin m → ℚ) (hx : ∀ e, 0 ≤ x e) :
    let G := matchingCutInstance hn ends hEnds
    let M := matchingMaskGeometry G
    ∀ (root task : OddCutTask M.GadgetVertex), OddCutTask.Valid root (encodedMatchingCutCost G x) 1 task →
      ∃ result, OddCutDecision.Correct root task (encodedMatchingCutCost G x) 1 result ∧
        matchingOddCutTaskMachine.computes (matchingOddCutTaskWord G x task) (gadgetOddCutDecisionWord M result) := by
  dsimp only
  let G := matchingCutInstance hn ends hEnds
  let M := matchingMaskGeometry G
  intro root task hTask
  exact encoded_odd_cut_task_machine_computes M (graphWord G) (pointWord (G := G) x)
    (encodedMatchingCutCost G x) matchingSolveActiveTaskMachine root task hTask
    (matching_solve_active_task_machine_computes hn ends hEnds x hx root task hTask)

end BoundedWeights.ExactLP
