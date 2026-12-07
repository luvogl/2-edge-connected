module

public import Solution.Optimization.ExactLP.Separation.GadgetSearchStep
import all Solution.Optimization.ExactLP.Machines.BinaryArithmetic
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Separation.GadgetSearchEncoding
import all Solution.Optimization.ExactLP.Separation.GadgetSearchStep
import all Solution.Optimization.ExactLP.Separation.OddCutWorklist
import all Solution.Optimization.ExactLP.Slack.ResidualQueries
import all Solution.Optimization.ExactLP.WordEncoding

/-! # Processing the first pending odd-cut task -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def gadgetOddCutWeight (G : Instance) : OddCutDecision G.GadgetVertex → ℕ
  | .inl _ => 0
  | .inr tasks => oddCutWorklistWeight tasks

private def encodedOddCutStateValid (G : Instance) (cost : Finset G.GadgetVertex → ℚ)
    (root : OddCutTask G.GadgetVertex) : OddCutDecision G.GadgetVertex → Prop
  | .inl Y => root.reports cost 1 (some Y)
  | .inr tasks => OddCutWorklist.Valid root cost 1 tasks

private def gadgetOddCutStateValid (G : Instance) (x : Point G) (root : OddCutTask G.GadgetVertex) :
    OddCutDecision G.GadgetVertex → Prop :=
  encodedOddCutStateValid G (G.gadgetObjective x) root

private def gadgetOddCutParametersWord (G : Instance) (x : Point G) : Word :=
  slackContextWord (graphWord G) (pointWord x)

private noncomputable def gadgetWorklistHasEntryMachine : PolyMachine :=
  composePolyMachines (mapWordMachine (fun b => [b]) [false]) headBitMachine

private theorem gadget_worklist_has_entry_machine_computes (G : Instance) (tasks : List (OddCutTask G.GadgetVertex)) :
    gadgetWorklistHasEntryMachine.computes (wordBatch (tasks.map (gadgetOddCutTaskWord G)))
      [!tasks.isEmpty] := by
  let batch := wordBatch (tasks.map (gadgetOddCutTaskWord G))
  have hCopy := map_word_machine_computes (fun b => [b]) [false] batch
  simp only [List.flatMap_singleton'] at hCopy
  have hRead : headBitMachine.computes (batch ++ [false]) [!tasks.isEmpty] := by
    cases tasks with
    | nil => exact head_bit_machine_computes false []
    | cons task rest =>
      let job := gadgetOddCutTaskWord G task
      have hPos : 0 < job.length := by
        simp only [job, gadgetOddCutTaskWord, slack_context_word_length]
        omega
      obtain ⟨n, hLength⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hPos)
      let more := wordBatch (rest.map (gadgetOddCutTaskWord G))
      change headBitMachine.computes (wordBatch (job :: rest.map (gadgetOddCutTaskWord G)) ++ [false]) [true]
      rw [word_batch_cons_eq_context]
      simp only [slackContextWord, hLength, List.replicate_succ, List.cons_append]
      exact head_bit_machine_computes true _
  exact compose_poly_machines_computes _ _ _ _ _ hCopy hRead

private noncomputable def gadgetShouldStepMachine : PolyMachine :=
  let state := keepFrameContextMachine
  let found := composePolyMachines state headBitMachine
  let remains := composePolyMachines (composePolyMachines state dropHeadMachine) gadgetWorklistHasEntryMachine
  let no := mapWordMachine (fun _ => []) [false]
  composePolyMachines (pairOutputMachine found (pairOutputMachine no remains)) selectFramedWordMachine

private theorem encoded_should_step_machine_computes (G : Instance) (shared : Word)
    (state : OddCutDecision G.GadgetVertex) :
    gadgetShouldStepMachine.computes
      (slackContextWord (gadgetOddCutDecisionWord G state) shared)
      [match state with | .inl _ => false | .inr tasks => !tasks.isEmpty] := by
  let word := gadgetOddCutDecisionWord G state
  let input := slackContextWord word shared
  have hState := keep_frame_context_machine_computes word shared
  have hRun (flag remaining : Bool) (rest : Word) (hWord : word = flag :: rest)
      (hRemain : gadgetWorklistHasEntryMachine.computes rest [remaining]) :
      gadgetShouldStepMachine.computes input [if flag then false else remaining] := by
    have hHead := head_bit_machine_computes flag rest
    have hTail : dropHeadMachine.computes (flag :: rest) rest := drop_head_machine_computes (flag :: rest)
    rw [← hWord] at hHead hTail
    have hFound := compose_poly_machines_computes _ _ _ _ _ hState hHead
    have hRemain' := compose_poly_machines_computes _ _ _ _ _
      (compose_poly_machines_computes _ _ _ _ _ hState hTail) hRemain
    have hSelected := compose_poly_machines_computes _ _ _ _ _
      (pair_output_machine_computes _ _ _ _ _ hFound
        (pair_output_machine_computes _ _ _ _ _ (constant_word_machine_computes input [false]) hRemain'))
      (select_framed_word_machine_computes flag [false] [remaining])
    cases flag <;> exact hSelected
  cases state with
  | inl Y =>
    let mask := pairCutBlockMaskWord G Y
    have hCopy := map_word_machine_computes (fun b => [b]) [false] mask
    simp only [List.flatMap_singleton'] at hCopy
    cases hList : mask ++ [false] with
    | nil => simp [List.append_eq_nil_iff] at hList
    | cons bit rest =>
      have hRead := head_bit_machine_computes bit rest
      rw [← hList] at hRead
      exact hRun true bit mask rfl (compose_poly_machines_computes _ _ _ _ _ hCopy hRead)
  | inr tasks =>
    exact hRun false (!tasks.isEmpty) _ rfl (gadget_worklist_has_entry_machine_computes G tasks)

private def continueGadgetWorklist (G : Instance) (result : OddCutDecision G.GadgetVertex)
    (rest : List (OddCutTask G.GadgetVertex)) : OddCutDecision G.GadgetVertex :=
  match result with
  | .inl Y => .inl Y
  | .inr next => .inr (next ++ rest)

private noncomputable def gadgetJoinWorklistMachine : PolyMachine :=
  let result := keepFrameContextMachine
  let found := composePolyMachines result headBitMachine
  let queue := concatenateOutputsMachine result takeFramePayloadMachine
  composePolyMachines (pairOutputMachine found (pairOutputMachine result queue)) selectFramedWordMachine

private theorem gadget_join_worklist_machine_computes (G : Instance) (result : OddCutDecision G.GadgetVertex)
    (rest : List (OddCutTask G.GadgetVertex)) :
    gadgetJoinWorklistMachine.computes
      (slackContextWord (gadgetOddCutDecisionWord G result) (wordBatch (rest.map (gadgetOddCutTaskWord G))))
      (gadgetOddCutDecisionWord G (continueGadgetWorklist G result rest)) := by
  let resultWord := gadgetOddCutDecisionWord G result
  let tail := wordBatch (rest.map (gadgetOddCutTaskWord G))
  have hResult := keep_frame_context_machine_computes resultWord tail
  have hTail := take_frame_payload_computes resultWord tail
  have hQueue := concatenate_outputs_machine_computes hResult hTail
  have hFlag' : ∃ bit body, resultWord = bit :: body := by
    cases result <;> exact ⟨_, _, rfl⟩
  obtain ⟨bit, body, hFlag⟩ := hFlag'
  have hHead := head_bit_machine_computes bit body
  rw [← hFlag] at hHead
  have hFound := compose_poly_machines_computes _ _ _ _ _ hResult hHead
  have hRun := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hFound (pair_output_machine_computes _ _ _ _ _ hResult hQueue))
    (select_framed_word_machine_computes bit resultWord (resultWord ++ tail))
  have hWord : (if bit then resultWord else resultWord ++ tail) =
      gadgetOddCutDecisionWord G (continueGadgetWorklist G result rest) := by
    cases result with
    | inl Y =>
      have hb : bit = true := (List.cons.inj hFlag).1.symm
      rw [hb]
      rfl
    | inr next =>
      have hb : bit = false := (List.cons.inj hFlag).1.symm
      simp only [hb, Bool.false_eq_true, ite_false, resultWord, tail, gadgetOddCutDecisionWord,
        continueGadgetWorklist, List.map_append, wordBatch, List.flatMap_append, List.cons_append]
  rw [hWord] at hRun
  exact hRun

private noncomputable def encodedReadNextTaskMachine (taskMachine : PolyMachine) : PolyMachine :=
  let queue := composePolyMachines keepFrameContextMachine dropHeadMachine
  let job := composePolyMachines queue keepFrameContextMachine
  let rest := composePolyMachines queue takeFramePayloadMachine
  let graph := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let point := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let input := pairOutputMachine graph (pairOutputMachine point job)
  let answer := composePolyMachines input taskMachine
  composePolyMachines (pairOutputMachine answer rest) gadgetJoinWorklistMachine

private theorem encoded_read_next_task_machine_computes (G : Instance) (graph point : Word)
    (taskMachine : PolyMachine) (task : OddCutTask G.GadgetVertex) (rest : List (OddCutTask G.GadgetVertex))
    (result : OddCutDecision G.GadgetVertex)
    (hEval : taskMachine.computes (slackContextWord graph (slackContextWord point (gadgetOddCutTaskWord G task)))
      (gadgetOddCutDecisionWord G result)) :
    (encodedReadNextTaskMachine taskMachine).computes
      (slackContextWord (gadgetOddCutDecisionWord G (.inr (task :: rest))) (slackContextWord graph point))
      (gadgetOddCutDecisionWord G (continueGadgetWorklist G result rest)) := by
  let tail := wordBatch (rest.map (gadgetOddCutTaskWord G))
  let job := gadgetOddCutTaskWord G task
  let batch := slackContextWord job tail
  let shared := slackContextWord graph point
  have hWord : gadgetOddCutDecisionWord G (.inr (task :: rest)) = false :: batch := by
    change false :: wordBatch ((task :: rest).map (gadgetOddCutTaskWord G)) = false :: batch
    rw [List.map_cons, word_batch_cons_eq_context]
  have hRead := keep_frame_context_machine_computes (false :: batch) shared
  have hParameter := take_frame_payload_computes (false :: batch) shared
  have hQueue := compose_poly_machines_computes _ _ _ _ _ hRead (drop_head_machine_computes (false :: batch))
  have hJob := compose_poly_machines_computes _ _ _ _ _ hQueue (keep_frame_context_machine_computes job tail)
  have hRest := compose_poly_machines_computes _ _ _ _ _ hQueue (take_frame_payload_computes job tail)
  have hGraph := compose_poly_machines_computes _ _ _ _ _ hParameter
    (keep_frame_context_machine_computes graph point)
  have hPoint := compose_poly_machines_computes _ _ _ _ _ hParameter
    (take_frame_payload_computes graph point)
  have hInput := pair_output_machine_computes _ _ _ _ _ hGraph (pair_output_machine_computes _ _ _ _ _ hPoint hJob)
  have hAnswer := compose_poly_machines_computes _ _ _ _ _ hInput hEval
  rw [hWord]
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hAnswer hRest)
    (gadget_join_worklist_machine_computes G result rest)

private noncomputable def encodedOddCutWorklistStepMachine (taskMachine : PolyMachine) : PolyMachine :=
  let copy := mapWordMachine (fun b => [b]) []
  composePolyMachines (pairOutputMachine gadgetShouldStepMachine copy)
    (branchPayloadMachine (encodedReadNextTaskMachine taskMachine) keepFrameContextMachine)

private theorem encoded_odd_cut_worklist_step_machine_computes (G : Instance) (graph point : Word)
    (cost : Finset G.GadgetVertex → ℚ) (taskMachine : PolyMachine) (root : OddCutTask G.GadgetVertex)
    (evaluate : ∀ task, OddCutTask.Valid root cost 1 task →
      ∃ result, OddCutDecision.Correct root task cost 1 result ∧
        taskMachine.computes (slackContextWord graph (slackContextWord point (gadgetOddCutTaskWord G task)))
          (gadgetOddCutDecisionWord G result))
    (state : OddCutDecision G.GadgetVertex) (hValid : encodedOddCutStateValid G cost root state) :
    ∃ next, encodedOddCutStateValid G cost root next ∧
      gadgetOddCutWeight G next ≤ gadgetOddCutWeight G state ∧
      (0 < gadgetOddCutWeight G state → gadgetOddCutWeight G next < gadgetOddCutWeight G state) ∧
      (encodedOddCutWorklistStepMachine taskMachine).computes
        (slackContextWord (gadgetOddCutDecisionWord G state) (slackContextWord graph point))
        (gadgetOddCutDecisionWord G next) := by
  let input := slackContextWord (gadgetOddCutDecisionWord G state) (slackContextWord graph point)
  have hCopy : (mapWordMachine (fun b => [b]) []).computes input input := by
    simpa using map_word_machine_computes (fun b => [b]) [] input
  have hTest := encoded_should_step_machine_computes G (slackContextWord graph point) state
  have run (bit : Bool) (next : OddCutDecision G.GadgetVertex)
      (hFlag : gadgetShouldStepMachine.computes input [bit])
      (hBranch : (if bit then encodedReadNextTaskMachine taskMachine else keepFrameContextMachine).computes
        input (gadgetOddCutDecisionWord G next)) :
      (encodedOddCutWorklistStepMachine taskMachine).computes input (gadgetOddCutDecisionWord G next) :=
    compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hFlag hCopy)
      (branch_payload_machine_computes _ _ bit _ _ hBranch)
  cases state with
  | inl Y =>
    refine ⟨.inl Y, hValid, le_rfl, (fun h => (Nat.lt_irrefl 0 h).elim), ?_⟩
    exact run false _ hTest (keep_frame_context_machine_computes _ _)
  | inr tasks =>
    cases tasks with
    | nil =>
      refine ⟨.inr [], hValid, le_rfl, (fun h => (Nat.lt_irrefl 0 h).elim), ?_⟩
      exact run false _ hTest (keep_frame_context_machine_computes _ _)
    | cons task rest =>
      have hWorklist : OddCutWorklist.Valid root cost 1 (task :: rest) := hValid
      obtain ⟨result, hResult, hEval⟩ := evaluate task (hWorklist.tasks_valid task List.mem_cons_self)
      have hRun := encoded_read_next_task_machine_computes G graph point taskMachine task rest result hEval
      have hMachine := run true _ hTest hRun
      refine ⟨_, ?_, ?_, ?_, hMachine⟩
      · cases result with
        | inl Y => exact hResult
        | inr next => exact (odd_cut_worklist_replace hWorklist hResult).1
      · cases result with
        | inl _ => exact Nat.zero_le _
        | inr next => exact (odd_cut_worklist_replace hWorklist hResult).2.le
      · intro hPos
        cases result with
        | inl _ => exact hPos
        | inr next => exact (odd_cut_worklist_replace hWorklist hResult).2

private noncomputable def gadgetWorklistStepMachine : PolyMachine :=
  encodedOddCutWorklistStepMachine gadgetOddCutTaskMachine

private theorem gadget_worklist_step_machine_computes (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (root : OddCutTask G.GadgetVertex) (state : OddCutDecision G.GadgetVertex)
    (hValid : gadgetOddCutStateValid G x root state) :
    ∃ next, gadgetOddCutStateValid G x root next ∧
      gadgetOddCutWeight G next ≤ gadgetOddCutWeight G state ∧
      (0 < gadgetOddCutWeight G state → gadgetOddCutWeight G next < gadgetOddCutWeight G state) ∧
      gadgetWorklistStepMachine.computes
        (slackContextWord (gadgetOddCutDecisionWord G state) (gadgetOddCutParametersWord G x))
        (gadgetOddCutDecisionWord G next) :=
  encoded_odd_cut_worklist_step_machine_computes G (graphWord G) (pointWord x) (G.gadgetObjective x)
    gadgetOddCutTaskMachine root (gadget_odd_cut_task_machine_computes G x hx root) state hValid

end BoundedWeights.ExactLP
