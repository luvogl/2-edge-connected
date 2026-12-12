module

public import Solution.Optimization.ExactLP.Separation.GadgetSearchEncoding
public import Solution.Optimization.ExactLP.Separation.PairCutThresholdMasks
import all Solution.Optimization.ExactLP.Machines.BinaryArithmetic
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Separation.GadgetMaskOperations
import all Solution.Optimization.ExactLP.Separation.GadgetSearchEncoding
import all Solution.Optimization.ExactLP.Separation.GadgetTerminalSelection
import all Solution.Optimization.ExactLP.Separation.OddCuts
import all Solution.Optimization.ExactLP.Separation.OddCutSearch
import all Solution.Optimization.ExactLP.Separation.OddCutWorklist
import all Solution.Optimization.ExactLP.Separation.PairCutContractionEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutLPHeader
import all Solution.Optimization.ExactLP.Separation.PairCutLPOrder
import all Solution.Optimization.ExactLP.Separation.PairCutSparseLPEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutTerminalEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutThresholdMasks
import all Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Slack.ResidualQueries

/-! # A polynomial-time step of the odd-cut search -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private noncomputable def gadgetContractedTaskEntryMachine (block : PolyMachine) : PolyMachine :=
  let contraction := composePolyMachines (pairOutputMachine block keepFrameContextMachine) gadgetOddCutContractMachine
  composePolyMachines contraction batchEntryMachine

private theorem gadget_contracted_task_entry_machine_computes (G : Instance)
    (task : OddCutTask G.GadgetVertex) (B : Finset G.GadgetVertex) (extra : Word)
    (block : PolyMachine) (hBlock : block.computes (slackContextWord (gadgetOddCutTaskWord G task) extra)
      (pairCutBlockMaskWord G B)) :
    (gadgetContractedTaskEntryMachine block).computes (slackContextWord (gadgetOddCutTaskWord G task) extra)
      (batchEntryWord (gadgetOddCutTaskWord G (task.contract B))) := by
  have hTask := keep_frame_context_machine_computes (gadgetOddCutTaskWord G task) extra
  have hContract := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hBlock hTask) (gadget_odd_cut_contract_machine_computes G task B)
  exact compose_poly_machines_computes _ _ _ _ _ hContract
    (batch_entry_machine_computes (gadgetOddCutTaskWord G (task.contract B)))

private def gadgetCutDecisionInputWord (G : Instance) (task : OddCutTask G.GadgetVertex)
    (s t : G.GadgetVertex) (value : ℚ) (Y : Finset G.GadgetVertex) : Word :=
  slackContextWord (gadgetOddCutTaskWord G task)
    (slackContextWord (pairCutTerminalRanksWord G s t) (slackContextWord (ratWord value) (pairCutBlockMaskWord G Y)))

private noncomputable def gadgetReadCutDecisionMachine : PolyMachine :=
  let task := keepFrameContextMachine
  let terminals := composePolyMachines task keepFrameContextMachine
  let ends := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let solution := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let cut := composePolyMachines solution takeFramePayloadMachine
  let complement := composePolyMachines cut gadgetMaskComplementMachine
  let width := composePolyMachines terminals pairCutBlockCountMachine
  let pair := composePolyMachines (pairOutputMachine width ends) (unaryIndexedBatchMachine gadgetRankPairEntryMachine)
  let split := concatenateOutputsMachine (gadgetContractedTaskEntryMachine cut)
    (gadgetContractedTaskEntryMachine complement)
  let children := composePolyMachines split (addWordPrefixMachine [false])
  let found := composePolyMachines cut (addWordPrefixMachine [true])
  let contracted := composePolyMachines (gadgetContractedTaskEntryMachine pair) (addWordPrefixMachine [false])
  let odd := composePolyMachines (pairOutputMachine terminals cut) gadgetMaskIntersectionParityMachine
  let low := composePolyMachines (pairOutputMachine odd (pairOutputMachine found children)) selectFramedWordMachine
  let value := composePolyMachines solution keepFrameContextMachine
  let one := mapWordMachine (fun _ => []) (ratWord 1)
  let below := composePolyMachines (concatenateOutputsMachine value one) rationalLessMachine
  composePolyMachines (pairOutputMachine below (pairOutputMachine low contracted)) selectFramedWordMachine

set_option maxHeartbeats 800000 in
private theorem encoded_cut_decision_machine_computes (G : Instance) (cost : Finset G.GadgetVertex → ℚ)
    (task : OddCutTask G.GadgetVertex) (s t : G.GadgetVertex) (Y : Finset G.GadgetVertex) :
    gadgetReadCutDecisionMachine.computes
      (gadgetCutDecisionInputWord G task s t (cost Y) Y)
      (gadgetOddCutDecisionWord G (decideOddCutTask task cost 1 s t Y)) := by
  let value := cost Y
  let ranks := pairCutTerminalRanksWord G s t
  let mask := pairCutBlockMaskWord G Y
  let solution := slackContextWord (ratWord value) mask
  let extra := slackContextWord ranks solution
  let job := gadgetOddCutTaskWord G task
  let input := slackContextWord job extra
  have hTask := keep_frame_context_machine_computes job extra
  have hTerminals := compose_poly_machines_computes _ _ _ _ _ hTask
    (keep_frame_context_machine_computes (pairCutBlockMaskWord G task.terminals) (gadgetBlockListWord G task.blocks))
  have hExtra := take_frame_payload_computes job extra
  have hRanks := compose_poly_machines_computes _ _ _ _ _ hExtra (keep_frame_context_machine_computes ranks solution)
  have hSolution := compose_poly_machines_computes _ _ _ _ _ hExtra (take_frame_payload_computes ranks solution)
  have hCut := compose_poly_machines_computes _ _ _ _ _ hSolution (take_frame_payload_computes (ratWord value) mask)
  have hComplement := compose_poly_machines_computes _ _ _ _ _ hCut (gadget_mask_complement_machine_computes G Y)
  have hWidth := compose_poly_machines_computes _ _ _ _ _ hTerminals (pair_cut_block_mask_count_machine_computes G task.terminals)
  have hPair := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hWidth hRanks)
    (gadget_rank_pair_mask_machine_computes G s t)
  have hSplit := concatenate_outputs_machine_computes
    (gadget_contracted_task_entry_machine_computes G task Y extra _ hCut)
    (gadget_contracted_task_entry_machine_computes G task (cutComplement Y) extra _ hComplement)
  let found := gadgetOddCutDecisionWord G (.inl Y)
  let children := gadgetOddCutDecisionWord G (.inr [task.contract Y, task.contract (cutComplement Y)])
  let contracted := gadgetOddCutDecisionWord G (.inr [task.contract {s, t}])
  have hFound := compose_poly_machines_computes _ _ _ _ _ hCut (add_word_prefix_machine_computes [true] mask)
  have hChildren := compose_poly_machines_computes _ _ _ _ _ hSplit (add_word_prefix_machine_computes [false] _)
  have hContracted := compose_poly_machines_computes _ _ _ _ _
    (gadget_contracted_task_entry_machine_computes G task {s, t} extra _ hPair) (add_word_prefix_machine_computes [false] _)
  have hChildrenWord : [false] ++ (batchEntryWord (gadgetOddCutTaskWord G (task.contract Y)) ++
      batchEntryWord (gadgetOddCutTaskWord G (task.contract (cutComplement Y)))) = children := by
    simp only [children, gadgetOddCutDecisionWord, wordBatch, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.singleton_append]
  have hContractedWord : [false] ++ batchEntryWord (gadgetOddCutTaskWord G (task.contract {s, t})) = contracted := by
    simp only [contracted, gadgetOddCutDecisionWord, wordBatch, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.singleton_append]
  rw [hChildrenWord] at hChildren
  rw [hContractedWord] at hContracted
  have hOdd := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hTerminals hCut)
    (gadget_mask_intersection_parity_machine_computes G task.terminals Y)
  have hDecision := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hOdd (pair_output_machine_computes _ _ _ _ _ hFound hChildren))
    (select_framed_word_machine_computes (decide (oddCut task.terminals Y)) found children)
  have hValue := compose_poly_machines_computes _ _ _ _ _ hSolution (keep_frame_context_machine_computes (ratWord value) mask)
  have hBelow := compose_poly_machines_computes _ _ _ _ _
    (concatenate_outputs_machine_computes hValue (constant_word_machine_computes input (ratWord 1)))
    (rational_less_machine_computes value 1)
  have hRun := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hBelow (pair_output_machine_computes _ _ _ _ _ hDecision hContracted))
    (select_framed_word_machine_computes (decide (value < 1))
      (if decide (oddCut task.terminals Y) then found else children) contracted)
  have hWord : (if decide (value < 1) then
      if decide (oddCut task.terminals Y) then found else children
      else contracted) = gadgetOddCutDecisionWord G (decideOddCutTask task cost 1 s t Y) := by
    by_cases hCost : cost Y < 1 <;> by_cases hHasOdd : oddCut task.terminals Y <;>
      simp only [decideOddCutTask, value, hCost, hHasOdd, decide_true, decide_false, ite_true, ite_false,
        Bool.false_eq_true, found, children, contracted]
  rw [hWord] at hRun
  exact hRun

private theorem gadget_read_cut_decision_machine_computes (G : Instance) (x : Point G)
    (task : OddCutTask G.GadgetVertex) (s t : G.GadgetVertex) (Y : Finset G.GadgetVertex) :
    gadgetReadCutDecisionMachine.computes
      (gadgetCutDecisionInputWord G task s t (G.gadgetObjective x Y) Y)
      (gadgetOddCutDecisionWord G (decideOddCutTask task (G.gadgetObjective x) 1 s t Y)) :=
  encoded_cut_decision_machine_computes G (G.gadgetObjective x) task s t Y

private def gadgetOddCutTaskInputWord (G : Instance) (x : Point G) (task : OddCutTask G.GadgetVertex) : Word :=
  slackContextWord (graphWord G) (slackContextWord (pointWord x) (gadgetOddCutTaskWord G task))

private def gadgetActiveTaskInputWord (G : Instance) (x : Point G) (task : OddCutTask G.GadgetVertex)
    (ranks : Word) : Word :=
  slackContextWord (graphWord G) (slackContextWord (pointWord x) (slackContextWord ranks (gadgetOddCutTaskWord G task)))

private noncomputable def gadgetSolveActiveTaskMachine : PolyMachine :=
  let graph := keepFrameContextMachine
  let guide := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let inner := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let ranks := composePolyMachines inner keepFrameContextMachine
  let task := composePolyMachines inner takeFramePayloadMachine
  let blocks := composePolyMachines task takeFramePayloadMachine
  let request := pairOutputMachine graph (pairOutputMachine guide (pairOutputMachine ranks blocks))
  let answer := composePolyMachines request pairCutMinimumMachine
  composePolyMachines (pairOutputMachine task (pairOutputMachine ranks answer)) gadgetReadCutDecisionMachine

private theorem gadget_solve_active_task_machine_computes (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (root task : OddCutTask G.GadgetVertex) (hTask : OddCutTask.Valid root (G.gadgetObjective x) 1 task)
    (s t : G.GadgetVertex) (hs : s ∈ task.terminals) (ht : t ∈ task.terminals) (hne : s ≠ t) :
    ∃ result,
      OddCutDecision.Correct root task (G.gadgetObjective x) 1 result ∧
        gadgetSolveActiveTaskMachine.computes
          (gadgetActiveTaskInputWord G x task (pairCutTerminalRanksWord G s t)) (gadgetOddCutDecisionWord G result) := by
  have hSource : ∀ B ∈ task.blocks, s ∉ B := fun B hB hMem =>
    (disjoint_left.mp (hTask.active B hB)) hMem hs
  obtain ⟨Y, hMin, hRun⟩ := pair_cut_minimum_machine_computes G x hx s t task.blocks hSource hne
  let ranks := pairCutTerminalRanksWord G s t
  let job := gadgetOddCutTaskWord G task
  let inner := slackContextWord ranks job
  let outer := slackContextWord (pointWord x) inner
  have hGraph := keep_frame_context_machine_computes (graphWord G) outer
  have hOuter := take_frame_payload_computes (graphWord G) outer
  have hGuide := compose_poly_machines_computes _ _ _ _ _ hOuter (keep_frame_context_machine_computes (pointWord x) inner)
  have hInner := compose_poly_machines_computes _ _ _ _ _ hOuter (take_frame_payload_computes (pointWord x) inner)
  have hRanks := compose_poly_machines_computes _ _ _ _ _ hInner (keep_frame_context_machine_computes ranks job)
  have hJob := compose_poly_machines_computes _ _ _ _ _ hInner (take_frame_payload_computes ranks job)
  have hBlocks := compose_poly_machines_computes _ _ _ _ _ hJob
    (take_frame_payload_computes (pairCutBlockMaskWord G task.terminals) (gadgetBlockListWord G task.blocks))
  have hRequest := pair_output_machine_computes _ _ _ _ _ hGraph
    (pair_output_machine_computes _ _ _ _ _ hGuide (pair_output_machine_computes _ _ _ _ _ hRanks hBlocks))
  have hOpt := compose_poly_machines_computes _ _ _ _ _ hRequest hRun
  have hResult := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hJob (pair_output_machine_computes _ _ _ _ _ hRanks hOpt))
    (gadget_read_cut_decision_machine_computes G x task s t Y)
  obtain ⟨hSym, hSub⟩ := gadgetObjective_symmetric_submodular G x hx
  exact ⟨_, decide_odd_cut_task_correct (fun U => (hSym U).symm) hSub hTask hs ht hMin, hResult⟩

private noncomputable def gadgetTaskSelectRanksMachine : PolyMachine :=
  let task := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  composePolyMachines (composePolyMachines task keepFrameContextMachine) gadgetTerminalPairMachine

private def encodedActiveOddCutTaskWord (G : Instance) (graph point : Word)
    (task : OddCutTask G.GadgetVertex) (ranks : Word) : Word :=
  slackContextWord graph (slackContextWord point (slackContextWord ranks (gadgetOddCutTaskWord G task)))

private theorem gadget_task_select_ranks_machine_computes (G : Instance) (graph point : Word)
    (task : OddCutTask G.GadgetVertex) (result : Word)
    (h : gadgetTerminalPairMachine.computes (pairCutBlockMaskWord G task.terminals) result) :
    gadgetTaskSelectRanksMachine.computes (slackContextWord graph (slackContextWord point (gadgetOddCutTaskWord G task))) result := by
  let job := gadgetOddCutTaskWord G task
  have hJob := compose_poly_machines_computes _ _ _ _ _
    (take_frame_payload_computes graph (slackContextWord point job))
    (take_frame_payload_computes point job)
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hJob
      (keep_frame_context_machine_computes (pairCutBlockMaskWord G task.terminals) (gadgetBlockListWord G task.blocks))) h

private noncomputable def encodedOddCutTaskMachine (solve : PolyMachine) : PolyMachine :=
  let selection := gadgetTaskSelectRanksMachine
  let flag := composePolyMachines selection keepFrameContextMachine
  let ranks := composePolyMachines selection takeFramePayloadMachine
  let guide := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let task := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let data := pairOutputMachine keepFrameContextMachine (pairOutputMachine guide (pairOutputMachine ranks task))
  composePolyMachines (pairOutputMachine flag data)
    (branchPayloadMachine solve (mapWordMachine (fun _ => []) [false]))

private theorem encoded_odd_cut_task_machine_computes (G : Instance) (graph point : Word)
    (cost : Finset G.GadgetVertex → ℚ) (solve : PolyMachine) (root task : OddCutTask G.GadgetVertex)
    (hTask : OddCutTask.Valid root cost 1 task)
    (hSolve : ∀ s t : G.GadgetVertex, s ∈ task.terminals → t ∈ task.terminals → s ≠ t →
      ∃ result, OddCutDecision.Correct root task cost 1 result ∧
        solve.computes (encodedActiveOddCutTaskWord G graph point task (pairCutTerminalRanksWord G s t))
          (gadgetOddCutDecisionWord G result)) :
    ∃ result, OddCutDecision.Correct root task cost 1 result ∧
      (encodedOddCutTaskMachine solve).computes
        (slackContextWord graph (slackContextWord point (gadgetOddCutTaskWord G task)))
        (gadgetOddCutDecisionWord G result) := by
  let job := gadgetOddCutTaskWord G task
  let ready := slackContextWord point job
  have hGraph := keep_frame_context_machine_computes graph ready
  have hOuter := take_frame_payload_computes graph ready
  have hGuide := compose_poly_machines_computes _ _ _ _ _ hOuter (keep_frame_context_machine_computes point job)
  have hJob := compose_poly_machines_computes _ _ _ _ _ hOuter (take_frame_payload_computes point job)
  have finish (flag : Bool) (ranks : Word) (result : OddCutDecision G.GadgetVertex)
      (hSelect : gadgetTerminalPairMachine.computes (pairCutBlockMaskWord G task.terminals)
        (slackContextWord [flag] ranks))
      (hRun : (if flag then solve else mapWordMachine (fun _ => []) [false]).computes
        (encodedActiveOddCutTaskWord G graph point task ranks) (gadgetOddCutDecisionWord G result)) :
      (encodedOddCutTaskMachine solve).computes (slackContextWord graph (slackContextWord point job)) (gadgetOddCutDecisionWord G result) := by
    have hSelection := gadget_task_select_ranks_machine_computes G graph point task _ hSelect
    have hFlag := compose_poly_machines_computes _ _ _ _ _ hSelection (keep_frame_context_machine_computes [flag] ranks)
    have hRanks := compose_poly_machines_computes _ _ _ _ _ hSelection (take_frame_payload_computes [flag] ranks)
    have hData := pair_output_machine_computes _ _ _ _ _ hGraph
      (pair_output_machine_computes _ _ _ _ _ hGuide (pair_output_machine_computes _ _ _ _ _ hRanks hJob))
    exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hFlag hData)
      (branch_payload_machine_computes _ _ flag _ _ hRun)
  by_cases hEnough : 2 ≤ task.terminals.card
  · obtain ⟨s, hs, t, ht, hne, hSelect⟩ := gadget_terminal_pair_machine_computes G task.terminals hEnough
    obtain ⟨result, hCorrect, hRun⟩ := hSolve s t hs ht hne
    exact ⟨result, hCorrect, finish true _ _ hSelect hRun⟩
  · have hSmall := lt_of_not_ge hEnough
    refine ⟨.inr [], odd_cut_task_without_pair_correct hTask hSmall, ?_⟩
    exact finish false _ _ (gadget_terminal_pair_machine_no_pair G task.terminals hSmall)
      (constant_word_machine_computes _ [false])

private noncomputable def gadgetOddCutTaskMachine : PolyMachine :=
  encodedOddCutTaskMachine gadgetSolveActiveTaskMachine

private theorem gadget_odd_cut_task_machine_computes (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (root task : OddCutTask G.GadgetVertex)
    (hTask : OddCutTask.Valid root (G.gadgetObjective x) 1 task) :
    ∃ result, OddCutDecision.Correct root task (G.gadgetObjective x) 1 result ∧
      gadgetOddCutTaskMachine.computes (gadgetOddCutTaskInputWord G x task) (gadgetOddCutDecisionWord G result) :=
  encoded_odd_cut_task_machine_computes G (graphWord G) (pointWord x) (G.gadgetObjective x)
    gadgetSolveActiveTaskMachine root task hTask
    (gadget_solve_active_task_machine_computes G x hx root task hTask)

end BoundedWeights.ExactLP
