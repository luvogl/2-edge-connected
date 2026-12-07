module

public import Solution.Optimization.ExactLP.Separation.GadgetSearchWidth
import all Solution.Optimization.ExactLP.Machines.Batch
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Separation.GadgetSearchEncoding
import all Solution.Optimization.ExactLP.Separation.GadgetSearchWidth
import all Solution.Optimization.ExactLP.Separation.GadgetTerminalMask
import all Solution.Optimization.ExactLP.Separation.GadgetWorklistStep
import all Solution.Optimization.ExactLP.Separation.OddCutSearch
import all Solution.Optimization.ExactLP.Separation.OddCuts
import all Solution.Optimization.ExactLP.Separation.OddCutWorklist
import all Solution.Optimization.ExactLP.Separation.PairCutContractionEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutDimensionEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutLPOrder
import all Solution.Optimization.ExactLP.Slack.BinaryWordResize
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.ResidualQueries
import all Solution.Optimization.ExactLP.WordEncoding

/-! # A bounded machine for the odd-cut phase of exact separation -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private noncomputable def encodedPaddedWorklistStepMachine (stepMachine : PolyMachine) : PolyMachine :=
  let width := composePolyMachines keepFrameContextMachine unaryLengthMachine
  let state := composePolyMachines keepFrameContextMachine keepFrameContextMachine
  let step := composePolyMachines (pairOutputMachine state takeFramePayloadMachine) stepMachine
  let framed := pairOutputMachine step (mapWordMachine (fun _ => []) [])
  composePolyMachines (pairOutputMachine width framed) resizeBinaryWordMachine

private noncomputable def gadgetPaddedWorklistStepMachine : PolyMachine :=
  encodedPaddedWorklistStepMachine gadgetWorklistStepMachine

private theorem encoded_padded_worklist_step_machine_computes (G : Instance)
    (stepMachine : PolyMachine) (shared : Word) (state next : OddCutDecision G.GadgetVertex)
    (hFit : (slackContextWord (gadgetOddCutDecisionWord G state) []).length ≤
      gadgetSearchWidth (pairCutVertices G).length)
    (hStep : stepMachine.computes (slackContextWord (gadgetOddCutDecisionWord G state) shared)
      (gadgetOddCutDecisionWord G next)) :
    let width := gadgetSearchWidth (pairCutVertices G).length
    (encodedPaddedWorklistStepMachine stepMachine).computes
      (slackContextWord (paddedFramedWord width (gadgetOddCutDecisionWord G state)) shared)
      (paddedFramedWord width (gadgetOddCutDecisionWord G next)) := by
  let width := gadgetSearchWidth (pairCutVertices G).length
  let body := gadgetOddCutDecisionWord G state
  let pad := paddedFramedWord width body
  let input := slackContextWord pad shared
  let nextBody := gadgetOddCutDecisionWord G next
  have hKeep := keep_frame_context_machine_computes pad shared
  have hState := compose_poly_machines_computes _ _ _ _ _ hKeep (keep_padded_framed_word_computes width body hFit)
  have hShared := take_frame_payload_computes pad shared
  have hRun := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hState hShared) hStep
  have hLength : pad.length = width := resized_binary_word_length _ _
  have hWidth := compose_poly_machines_computes _ _ _ _ _ hKeep (unary_length_machine_computes pad)
  rw [hLength] at hWidth
  have hFrame := pair_output_machine_computes _ _ _ _ _ hRun (constant_word_machine_computes input [])
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hWidth hFrame)
    (resize_binary_word_machine_computes width (slackContextWord nextBody []))

private theorem encoded_worklist_fold_trace (G : Instance) (cost : Finset G.GadgetVertex → ℚ)
    (root : OddCutTask G.GadgetVertex) (hEmpty : root.blocks = []) (stepMachine : PolyMachine) (shared : Word)
    (advance : ∀ state, encodedOddCutStateValid G cost root state →
      ∃ next, encodedOddCutStateValid G cost root next ∧
        gadgetOddCutWeight G next ≤ gadgetOddCutWeight G state ∧
        (0 < gadgetOddCutWeight G state → gadgetOddCutWeight G next < gadgetOddCutWeight G state) ∧
        stepMachine.computes (slackContextWord (gadgetOddCutDecisionWord G state) shared)
          (gadgetOddCutDecisionWord G next))
    (fuel : ℕ) (state : OddCutDecision G.GadgetVertex) (hValid : encodedOddCutStateValid G cost root state)
    (hWeight : gadgetOddCutWeight G state ≤ gadgetSearchSteps (pairCutVertices G).length)
    (hFuel : gadgetOddCutWeight G state ≤ fuel) :
    let width := gadgetSearchWidth (pairCutVertices G).length
    ∃ result, encodedOddCutStateValid G cost root result ∧ gadgetOddCutWeight G result = 0 ∧
      WidthPreservingWordFold (encodedPaddedWorklistStepMachine stepMachine)
        (paddedFramedWord width (gadgetOddCutDecisionWord G state))
        (List.replicate fuel shared)
        (paddedFramedWord width (gadgetOddCutDecisionWord G result)) := by
  let width := gadgetSearchWidth (pairCutVertices G).length
  induction fuel generalizing state with
  | zero =>
    exact ⟨state, hValid, Nat.le_zero.mp hFuel, .nil _⟩
  | succ fuel ih =>
    obtain ⟨next, hNext, hLe, hLt, hRun⟩ := advance state hValid
    have hFit := encoded_search_state_fits G cost root hEmpty state hValid hWeight
    have hStep := encoded_padded_worklist_step_machine_computes G stepMachine shared state next hFit hRun
    have hSmall : gadgetOddCutWeight G next ≤ fuel := by
      by_cases hPos : 0 < gadgetOddCutWeight G state
      · have := hLt hPos
        omega
      · omega
    obtain ⟨result, hResult, hFinal, hTrace⟩ := ih next hNext (hLe.trans hWeight) hSmall
    refine ⟨result, hResult, hFinal, ?_⟩
    rw [List.replicate_succ]
    exact .cons hStep (by simp only [paddedFramedWord, resized_binary_word_length]) hTrace

private theorem gadget_worklist_fold_trace (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (fuel : ℕ) (state : OddCutDecision G.GadgetVertex)
    (hValid : gadgetOddCutStateValid G x (gadgetSearchRoot G) state)
    (hWeight : gadgetOddCutWeight G state ≤ gadgetSearchSteps (pairCutVertices G).length)
    (hFuel : gadgetOddCutWeight G state ≤ fuel) :
    let width := gadgetSearchWidth (pairCutVertices G).length
    ∃ result, gadgetOddCutStateValid G x (gadgetSearchRoot G) result ∧ gadgetOddCutWeight G result = 0 ∧
      WidthPreservingWordFold gadgetPaddedWorklistStepMachine
        (paddedFramedWord width (gadgetOddCutDecisionWord G state))
        (List.replicate fuel (gadgetOddCutParametersWord G x))
        (paddedFramedWord width (gadgetOddCutDecisionWord G result)) :=
  encoded_worklist_fold_trace G (G.gadgetObjective x) (gadgetSearchRoot G) rfl gadgetWorklistStepMachine
    (gadgetOddCutParametersWord G x) (gadget_worklist_step_machine_computes G x hx (gadgetSearchRoot G))
    fuel state hValid hWeight hFuel

private noncomputable def encodedSearchSetupMachineWith (width terminal shared : PolyMachine) : PolyMachine :=
  let blank := mapWordMachine (fun _ => []) []
  let slots := composePolyMachines width gadgetSearchWidthMachine
  let root := composePolyMachines (pairOutputMachine terminal blank) batchEntryMachine
  let initial := composePolyMachines root (addWordPrefixMachine [false])
  let padded := composePolyMachines (pairOutputMachine slots (pairOutputMachine initial blank)) resizeBinaryWordMachine
  let steps := composePolyMachines width gadgetSearchStepsMachine
  let entries := composePolyMachines steps (mapWordMachine (fun _ => [false]) [])
  let repeated := composePolyMachines (pairOutputMachine shared entries) sharedBatchMachine
  pairOutputMachine padded repeated

private noncomputable def encodedSearchSetupMachine (width terminal : PolyMachine) : PolyMachine :=
  encodedSearchSetupMachineWith width terminal (mapWordMachine (fun b => [b]) [])

private theorem encoded_search_setup_machine_with_computes (G : Instance) (job : OddCutTask G.GadgetVertex)
    (hJob : job.blocks = []) (input shared : Word) (widthMachine terminalMachine sharedMachine : PolyMachine)
    (hN : widthMachine.computes input (unaryNatWord (pairCutVertices G).length))
    (hT : terminalMachine.computes input (pairCutBlockMaskWord G job.terminals))
    (hShared : sharedMachine.computes input shared) :
    let n := (pairCutVertices G).length
    let state := gadgetOddCutDecisionWord G (.inr [job])
    (encodedSearchSetupMachineWith widthMachine terminalMachine sharedMachine).computes input
      (slackContextWord (paddedFramedWord (gadgetSearchWidth n) state)
        (wordBatch (List.replicate (gadgetSearchSteps n) shared))) := by
  let n := (pairCutVertices G).length
  let state := gadgetOddCutDecisionWord G (.inr [job])
  let width := gadgetSearchWidth n
  let steps := gadgetSearchSteps n
  let root := gadgetOddCutTaskWord G job
  have hWidth := compose_poly_machines_computes _ _ _ _ _ hN (gadget_search_width_machine_computes n)
  have hSteps := compose_poly_machines_computes _ _ _ _ _ hN (gadget_search_steps_machine_computes n)
  have hEmpty := constant_word_machine_computes input []
  have hTask := pair_output_machine_computes _ _ _ _ _ hT hEmpty
  have hTaskWord : slackContextWord (pairCutBlockMaskWord G job.terminals) [] = root := by
    simp only [root, gadgetOddCutTaskWord, hJob, gadgetBlockListWord, List.map_nil, wordBatch, List.flatMap_nil]
  rw [hTaskWord] at hTask
  have hRoot := compose_poly_machines_computes _ _ _ _ _ hTask (batch_entry_machine_computes root)
  have hState := compose_poly_machines_computes _ _ _ _ _ hRoot
    (add_word_prefix_machine_computes [false] (batchEntryWord root))
  have hStateWord : [false] ++ batchEntryWord root = state := by
    simp only [state, root, gadgetOddCutDecisionWord, wordBatch, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.singleton_append]
  rw [hStateWord] at hState
  have hPadded := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hWidth (pair_output_machine_computes _ _ _ _ _ hState hEmpty))
    (resize_binary_word_machine_computes width (slackContextWord state []))
  have hEntry := map_word_machine_computes (fun _ => [false]) [] (unaryNatWord steps)
  have hEntries : ((unaryNatWord steps).flatMap (fun _ => [false])) ++ [] = wordBatch (List.replicate steps ([] : Word)) := by
    simp only [unaryNatWord, List.flatMap_replicate, List.flatten_replicate_singleton, List.append_nil,
      word_batch_empty_entries]
  rw [hEntries] at hEntry
  have hJobs := shared_batch_machine_computes shared (List.replicate steps ([] : Word))
  have hJobsWord : sharedBatchWord shared (List.replicate steps ([] : Word)) = wordBatch (List.replicate steps shared) := by
    simp only [sharedBatchWord, List.map_replicate, List.nil_append]
  rw [hJobsWord] at hJobs
  have hRepeat := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hShared
      (compose_poly_machines_computes _ _ _ _ _ hSteps hEntry)) hJobs
  exact pair_output_machine_computes _ _ _ _ _ hPadded hRepeat

private theorem encoded_search_setup_machine_computes (G : Instance) (job : OddCutTask G.GadgetVertex)
    (hJob : job.blocks = []) (shared : Word) (widthMachine terminalMachine : PolyMachine)
    (hN : widthMachine.computes shared (unaryNatWord (pairCutVertices G).length))
    (hT : terminalMachine.computes shared (pairCutBlockMaskWord G job.terminals)) :
    let n := (pairCutVertices G).length
    let state := gadgetOddCutDecisionWord G (.inr [job])
    (encodedSearchSetupMachine widthMachine terminalMachine).computes shared
      (slackContextWord (paddedFramedWord (gadgetSearchWidth n) state)
        (wordBatch (List.replicate (gadgetSearchSteps n) shared))) :=
  encoded_search_setup_machine_with_computes G job hJob shared shared widthMachine terminalMachine _ hN hT
    (by simpa using map_word_machine_computes (fun b => [b]) [] shared)

private noncomputable def gadgetSearchSetupMachine : PolyMachine :=
  let graph := keepFrameContextMachine
  let width := composePolyMachines (composePolyMachines graph graphUnaryDimensionsMachine) pairCutVertexCountMachine
  let terminal := composePolyMachines graph gadgetTerminalMaskMachine
  encodedSearchSetupMachine width terminal

private theorem gadget_search_setup_machine_computes (G : Instance) (x : Point G) :
    let n := (pairCutVertices G).length
    let state := gadgetOddCutDecisionWord G (.inr [gadgetSearchRoot G])
    let shared := gadgetOddCutParametersWord G x
    gadgetSearchSetupMachine.computes shared
      (slackContextWord (paddedFramedWord (gadgetSearchWidth n) state)
        (wordBatch (List.replicate (gadgetSearchSteps n) shared))) := by
  let shared := gadgetOddCutParametersWord G x
  have hGraph := keep_frame_context_machine_computes (graphWord G) (pointWord x)
  have hN := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hGraph (graph_unary_dimensions_machine_computes G))
    (pair_cut_vertex_count_machine_computes G)
  have hT := compose_poly_machines_computes _ _ _ _ _ hGraph (gadget_terminal_mask_machine_computes G)
  exact encoded_search_setup_machine_computes G (gadgetSearchRoot G) rfl shared _ _ hN hT

private noncomputable def gadgetOddCutSearchMachine : PolyMachine :=
  composePolyMachines
    (composePolyMachines gadgetSearchSetupMachine (wordFoldMachine gadgetPaddedWorklistStepMachine))
    keepFrameContextMachine

/-- On a base-feasible guide the search either confirms half-feasibility or
returns an odd gadget shore whose objective is strictly below one. -/
private theorem gadget_odd_cut_search_machine_computes (G : Instance) (x : Point G) (hx : G.BaseFeasible x) :
    (G.HalfFeasible x ∧ gadgetOddCutSearchMachine.computes (gadgetOddCutParametersWord G x) [false]) ∨
      ∃ Y : Finset G.GadgetVertex, oddCut G.parityTerminals Y ∧ G.gadgetObjective x Y < 1 ∧
        gadgetOddCutSearchMachine.computes (gadgetOddCutParametersWord G x) (true :: pairCutBlockMaskWord G Y) := by
  let n := (pairCutVertices G).length
  let width := gadgetSearchWidth n
  let steps := gadgetSearchSteps n
  let root := gadgetSearchRoot G
  let start : OddCutDecision G.GadgetVertex := .inr [root]
  have hInitial := gadget_search_root_state_valid G x
  have hBudget : gadgetOddCutWeight G start ≤ steps := by
    have hN := gadget_search_root_card_le G
    change root.terminals.card ≤ n at hN
    change max 1 (2 * root.terminals.card - 1) + 0 ≤ 2 * n + 1
    omega
  obtain ⟨result, hValid, hZero, hTrace⟩ := gadget_worklist_fold_trace G x hx steps start hInitial hBudget hBudget
  have hSetup := gadget_search_setup_machine_computes G x
  have hRun := word_fold_machine_computes _ _ _ _ hTrace
  have hFit := gadget_search_state_fits G x result hValid (by rw [hZero]; exact Nat.zero_le _)
  have hResult : gadgetOddCutSearchMachine.computes (gadgetOddCutParametersWord G x) (gadgetOddCutDecisionWord G result) :=
    compose_poly_machines_computes _ _ _ _ _ (compose_poly_machines_computes _ _ _ _ _ hSetup hRun)
      (keep_padded_framed_word_computes width _ hFit)
  cases result with
  | inl Y =>
    have hCut : root.reports (G.gadgetObjective x) 1 (some Y) := hValid
    exact Or.inr ⟨Y, hCut.2.1, hCut.2.2, hResult⟩
  | inr tasks =>
    have hLen := odd_cut_worklist_length_le_weight tasks
    change oddCutWorklistWeight tasks = 0 at hZero
    have hEmpty : tasks = [] := List.length_eq_zero_iff.mp (by omega)
    subst tasks
    have hWorklist : OddCutWorklist.Valid root (G.gadgetObjective x) 1 [] := hValid
    refine Or.inl ⟨(halfFeasible_iff_oddTerminalCuts G x hx).mpr ?_, hResult⟩
    intro Y hOdd
    by_contra! hCost
    have hBad : root.hasWitness (G.gadgetObjective x) 1 :=
      ⟨Y, (fun _ h => (List.not_mem_nil h).elim), hOdd, hCost⟩
    obtain ⟨_, hNil, _⟩ := hWorklist.witness_iff.mp hBad
    exact (List.not_mem_nil hNil).elim

end BoundedWeights.ExactLP
