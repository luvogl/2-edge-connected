module

public import Solution.Optimization.ExactLP.Separation.GadgetSearchMachine
public import Solution.Optimization.ExactLP.TerminalCover.MatchingOddCutStep
import all Solution.Optimization.ExactLP.Machines.Batch
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Separation.GadgetSearchEncoding
import all Solution.Optimization.ExactLP.Separation.GadgetSearchMachine
import all Solution.Optimization.ExactLP.Separation.GadgetSearchWidth
import all Solution.Optimization.ExactLP.Separation.GadgetWorklistStep
import all Solution.Optimization.ExactLP.Separation.OddCuts
import all Solution.Optimization.ExactLP.Separation.OddCutWorklist
import all Solution.Optimization.ExactLP.Separation.PairCutContractionEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutLPOrder
import all Solution.Optimization.ExactLP.Slack.BinaryWordResize
import all Solution.Optimization.ExactLP.Slack.BoxedLPHeader
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.TerminalCover.MatchingCutQueries
import all Solution.Optimization.ExactLP.TerminalCover.MatchingOddCutEncoding
import all Solution.Optimization.ExactLP.TerminalCover.MatchingOddCutStep
import all Solution.Optimization.ExactLP.TerminalCover.PerfectMatching
import Solution.Optimization.ExactLP.Imports

/-! # Polynomial-time separation of the perfect-matching odd-cut inequalities -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private def matchingOddCutRoot (G : Instance) : OddCutTask (matchingMaskGeometry G).GadgetVertex :=
  ⟨[], univ⟩

private def matchingOddCutParameters (G : Instance) (x : Point G) : Word :=
  slackContextWord (graphWord G) (pointWord x)

private noncomputable def matchingMaskWidthMachine : PolyMachine :=
  composePolyMachines (composePolyMachines keepFrameContextMachine graphUnaryDimensionsMachine) keepFrameContextMachine

private theorem matching_mask_width_machine_computes (G : Instance) (x : Point G) :
    matchingMaskWidthMachine.computes (matchingOddCutParameters G x)
      (unaryNatWord (pairCutVertices (matchingMaskGeometry G)).length) := by
  rw [matching_mask_vertex_order, List.length_map, List.length_finRange]
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _
      (keep_frame_context_machine_computes (graphWord G) (pointWord x)) (graph_unary_dimensions_machine_computes G))
    (keep_frame_context_machine_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord G.f) (unaryNatWord G.m)))

private noncomputable def matchingAllTerminalsMachine : PolyMachine :=
  composePolyMachines matchingMaskWidthMachine (mapWordMachine (fun _ => batchEntryWord [true]) [])

private theorem matching_all_terminals_machine_computes (G : Instance) (x : Point G) :
    matchingAllTerminalsMachine.computes (matchingOddCutParameters G x)
      (pairCutBlockMaskWord (matchingMaskGeometry G) (matchingOddCutRoot G).terminals) := by
  let vertices := pairCutVertices (matchingMaskGeometry G)
  have hMask := map_word_machine_computes (fun _ => batchEntryWord [true]) [] (unaryNatWord vertices.length)
  have hWord :
      (unaryNatWord vertices.length).flatMap (fun _ => batchEntryWord [true]) ++ [] =
        pairCutBlockMaskWord (matchingMaskGeometry G) (matchingOddCutRoot G).terminals := by
    simp only [unaryNatWord, List.append_nil, List.flatMap_replicate, pairCutBlockMaskWord, pairCutBlockEntries,
      matchingOddCutRoot, mem_univ, decide_true, List.map_const', wordBatch, vertices]
  rw [hWord] at hMask
  exact compose_poly_machines_computes _ _ _ _ _ (matching_mask_width_machine_computes G x) hMask

private noncomputable def matchingOddCutSearchMachine : PolyMachine :=
  let setup := encodedSearchSetupMachine matchingMaskWidthMachine matchingAllTerminalsMachine
  let step := encodedPaddedWorklistStepMachine (encodedOddCutWorklistStepMachine matchingOddCutTaskMachine)
  composePolyMachines (composePolyMachines setup (wordFoldMachine step)) keepFrameContextMachine

private theorem matching_root_odd_iff (G : Instance) (Y : Finset (matchingMaskGeometry G).GadgetVertex) :
    oddCut (matchingOddCutRoot G).terminals Y ↔ Odd (matchingMaskProject G Y).card := by
  simp only [matchingOddCutRoot, oddCut, univ_inter, matchingMaskProject, card_map, Nat.odd_iff]

/-- For a weighted loopless matching graph on an even number of vertices,
check every odd-cut inequality or return a mask certifying a violation. -/
private theorem matching_odd_cut_search_machine_computes {n m : ℕ} (hn : 2 ≤ n) (hEven : Even n)
    (ends : Fin m → Fin n × Fin n) (hEnds : ∀ e, (ends e).1 ≠ (ends e).2)
    (x : Fin m → ℚ) (hx : ∀ e, 0 ≤ x e) :
    let G := matchingCutInstance hn ends hEnds
    ((∀ U : Finset (Fin n), Odd U.card → 1 ≤ matchingCutMass ends x U) ∧
      matchingOddCutSearchMachine.computes (matchingOddCutParameters G x) [false]) ∨
    ∃ U : Finset (Fin n), Odd U.card ∧ matchingCutMass ends x U < 1 ∧
      matchingOddCutSearchMachine.computes (matchingOddCutParameters G x) (true :: ordinaryBlockMaskWord G U) := by
  let G := matchingCutInstance hn ends hEnds
  let M := matchingMaskGeometry G
  let root := matchingOddCutRoot G
  let cost := encodedMatchingCutCost G x
  let shared := matchingOddCutParameters G x
  let steps := gadgetSearchSteps (pairCutVertices M).length
  let width := gadgetSearchWidth (pairCutVertices M).length
  let start : OddCutDecision M.GadgetVertex := .inr [root]
  let step := encodedOddCutWorklistStepMachine matchingOddCutTaskMachine
  have hCard : root.terminals.card = n := by
    change (univ : Finset (Fin n ⊕ Fin 0)).card = n
    simp
  have hRoot := encoded_search_root_state_valid M cost root rfl (by
    rw [hCard]
    exact Nat.even_iff.mp hEven)
  have hBudget : gadgetOddCutWeight M start ≤ steps := by
    change max 1 (2 * root.terminals.card - 1) + 0 ≤ 2 * (pairCutVertices M).length + 1
    rw [hCard, show pairCutVertices M = _ from matching_mask_vertex_order G, List.length_map, List.length_finRange]
    change _ ≤ 2 * n + 1
    omega
  have hAdvance := encoded_odd_cut_worklist_step_machine_computes M (graphWord G) (pointWord (G := G) x) cost
    matchingOddCutTaskMachine root (matching_odd_cut_task_machine_computes hn ends hEnds x hx root)
  obtain ⟨result, hValid, hZero, hTrace⟩ :=
    encoded_worklist_fold_trace M cost root rfl step shared hAdvance steps start hRoot hBudget hBudget
  have hSetup := encoded_search_setup_machine_computes M root rfl shared matchingMaskWidthMachine matchingAllTerminalsMachine
    (matching_mask_width_machine_computes G x) (matching_all_terminals_machine_computes G x)
  have hFold := word_fold_machine_computes _ _ _ _ hTrace
  have hFit := encoded_search_state_fits M cost root rfl result hValid (hZero.symm ▸ Nat.zero_le _)
  have hResult : matchingOddCutSearchMachine.computes shared (gadgetOddCutDecisionWord M result) :=
    compose_poly_machines_computes _ _ _ _ _ (compose_poly_machines_computes _ _ _ _ _ hSetup hFold)
      (keep_padded_framed_word_computes width _ hFit)
  cases result with
  | inl Y =>
    have hCut : root.reports cost 1 (some Y) := hValid
    let U := matchingMaskProject G Y
    have hWire : pairCutBlockMaskWord M Y = ordinaryBlockMaskWord G U := matching_mask_word_eq G Y
    change matchingOddCutSearchMachine.computes shared (true :: pairCutBlockMaskWord M Y) at hResult
    rw [hWire] at hResult
    exact Or.inr ⟨U, (matching_root_odd_iff G Y).mp hCut.2.1, hCut.2.2, hResult⟩
  | inr tasks =>
    have hLen := odd_cut_worklist_length_le_weight tasks
    change oddCutWorklistWeight tasks = 0 at hZero
    have hEmpty : tasks = [] := List.length_eq_zero_iff.mp (by omega)
    subst tasks
    have hWorklist : OddCutWorklist.Valid root cost 1 [] := hValid
    refine Or.inl ⟨fun U hOdd => ?_, hResult⟩
    by_contra! hCost
    let Y := U.map (matchingMaskEquiv G).symm.toEmbedding
    have hProj : matchingMaskProject G Y = U := matching_mask_project_inverse G U
    have hOdd' : oddCut root.terminals Y :=
      (matching_root_odd_iff G Y).mpr (hProj.symm ▸ hOdd)
    have hCost' : cost Y < 1 := by
      change matchingCutMass ends x (matchingMaskProject G Y) < 1
      rwa [hProj]
    have hBad : root.hasWitness cost 1 := ⟨Y, (fun _ h => (List.not_mem_nil h).elim), hOdd', hCost'⟩
    obtain ⟨_, hNil, _⟩ := hWorklist.witness_iff.mp hBad
    exact (List.not_mem_nil hNil).elim

end BoundedWeights.ExactLP
