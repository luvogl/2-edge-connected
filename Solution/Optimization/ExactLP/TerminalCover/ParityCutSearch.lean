module

public import Solution.Optimization.ExactLPBridge
public import Solution.Machines.Batch
public import Solution.Machines.Framing
public import Solution.Optimization.VectorArithmetic
public import Solution.Optimization.ExactLP.TerminalCover.MatchingOddCutSearch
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
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.TerminalCover.MatchingCutQueries
import all Solution.Optimization.ExactLP.TerminalCover.MatchingOddCutEncoding
import all Solution.Optimization.ExactLP.TerminalCover.MatchingOddCutSearch
import all Solution.Optimization.ExactLP.TerminalCover.MatchingOddCutStep

/-! Separate cuts with odd intersection with an arbitrary even set of terminals. -/

public section
set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private noncomputable def parityCutSearchPoly : PolyMachine :=
  let width := composePolyMachines keepFrameContextMachine matchingMaskWidthMachine
  let terminals := composePolyMachines takeFramePayloadMachine (mapWordMachine (fun b => batchEntryWord [b]) [])
  let setup := encodedSearchSetupMachineWith width terminals keepFrameContextMachine
  let step := encodedPaddedWorklistStepMachine (encodedOddCutWorklistStepMachine matchingOddCutTaskMachine)
  composePolyMachines (composePolyMachines setup (wordFoldMachine step)) keepFrameContextMachine

private noncomputable def paritySearchLine {n m : ℕ} (hn : 2 ≤ n)
    (ends : Fin m → Fin n × Fin n) (hEnds : ∀ e, (ends e).1 ≠ (ends e).2)
    (x : Fin m → ℚ) (T : Finset (Fin n)) : Word :=
  slackContextWord (matchingOddCutParameters (matchingCutInstance hn ends hEnds) x)
    (shoreWord (G := matchingCutInstance hn ends hEnds) T)

noncomputable def parityCutGraphWord {n m : ℕ} (hn : 2 ≤ n)
    (ends : Fin m → Fin n × Fin n) (hEnds : ∀ e, (ends e).1 ≠ (ends e).2) : Word :=
  graphWord (matchingCutInstance hn ends hEnds)

theorem parityCutGraphWord_eq {n m : ℕ} (hn : 2 ≤ n) (ends : Fin m → Fin n × Fin n)
    (hEnds : ∀ e, (ends e).1 ≠ (ends e).2) :
    parityCutGraphWord hn ends hEnds =
      List.replicate n true ++ [false] ++ BoundedWeights.natWord 0 ++ BoundedWeights.natWord m ++
        (List.ofFn ends).flatMap (fun p => BoundedWeights.natWord p.1.val ++ BoundedWeights.natWord p.2.val) := by
  simp [parityCutGraphWord,graphWord,matchingCutInstance,natWord,BoundedWeights.natWord]

/-- The report is false for feasibility, or true followed by a framed mask of a violated shore. -/
noncomputable def parityCutSearch : BoundedWeights.Machine := parityCutSearchPoly.toBoundedMachine

set_option maxHeartbeats 800000 in
theorem runs_parityCutSearch {n m : ℕ} (hn : 2 ≤ n) (ends : Fin m → Fin n × Fin n)
    (hEnds : ∀ e, (ends e).1 ≠ (ends e).2) (x : Fin m → ℚ) (hx : ∀ e, 0 ≤ x e)
    (T : Finset (Fin n)) (hT : Even T.card) :
    let w := BoundedWeights.frameWord
      (BoundedWeights.frameWord (parityCutGraphWord hn ends hEnds) (BoundedWeights.vectorWord x))
      (BoundedWeights.setWord T)
    ((∀ U : Finset (Fin n), Odd (T ∩ U).card →
      1 ≤ ∑ e : Fin m, if ((ends e).1 ∈ U) ≠ ((ends e).2 ∈ U) then x e else 0) ∧
      parityCutSearch.runs w [false]) ∨
    ∃ U : Finset (Fin n), Odd (T ∩ U).card ∧
      (∑ e : Fin m, if ((ends e).1 ∈ U) ≠ ((ends e).2 ∈ U) then x e else 0) < 1 ∧
      parityCutSearch.runs w (true :: BoundedWeights.wordBatch (((BoundedWeights.setWord U).map fun b => [b]))) := by
  classical
  let G := matchingCutInstance hn ends hEnds
  let M := matchingMaskGeometry G
  let eqv := matchingMaskEquiv G
  let root : OddCutTask M.GadgetVertex := ⟨[], T.map eqv.symm.toEmbedding⟩
  let cost := encodedMatchingCutCost G x
  let shared := matchingOddCutParameters G x
  let input := paritySearchLine hn ends hEnds x T
  let steps := gadgetSearchSteps (pairCutVertices M).length
  let width := gadgetSearchWidth (pairCutVertices M).length
  let start : OddCutDecision M.GadgetVertex := .inr [root]
  let step := encodedOddCutWorklistStepMachine matchingOddCutTaskMachine
  have hCard : root.terminals.card = T.card := card_map _
  have hRoot := encoded_search_root_state_valid M cost root rfl (by
    rw [hCard]
    exact Nat.even_iff.mp hT)
  have hBudget : gadgetOddCutWeight M start ≤ steps := by
    change max 1 (2 * root.terminals.card - 1) + 0 ≤ 2 * (pairCutVertices M).length + 1
    rw [hCard, show pairCutVertices M = _ from matching_mask_vertex_order G, List.length_map, List.length_finRange]
    change max 1 (2 * T.card - 1) + 0 ≤ 2 * n + 1
    have hc : T.card ≤ n := by simpa only [Fintype.card_fin] using card_le_univ T
    omega
  have hAdvance := encoded_odd_cut_worklist_step_machine_computes M (graphWord G) (pointWord (G := G) x) cost
    matchingOddCutTaskMachine root (matching_odd_cut_task_machine_computes hn ends hEnds x hx root)
  obtain ⟨result,hValid,hZero,hTrace⟩ :=
    encoded_worklist_fold_trace M cost root rfl step shared hAdvance steps start hRoot hBudget hBudget
  have hProject : matchingMaskProject G root.terminals = T := matching_mask_project_inverse G T
  have hOdd (Y : Finset M.GadgetVertex) : oddCut root.terminals Y ↔ Odd (T ∩ matchingMaskProject G Y).card := by
    have h := card_map (s := root.terminals ∩ Y) eqv.toEmbedding
    rw [map_inter] at h
    change ((matchingMaskProject G root.terminals) ∩ (matchingMaskProject G Y)).card = _ at h
    rw [hProject] at h
    simp only [oddCut,Nat.odd_iff,h]
  have hShared := keep_frame_context_machine_computes shared (shoreWord (G := G) T)
  have hTerminal := compose_poly_machines_computes _ _ _ _ _
    (take_frame_payload_computes shared (shoreWord (G := G) T)) (ordinary_mask_from_shore_machine_computes G T)
  have hTermWord : ordinaryBlockMaskWord G T = pairCutBlockMaskWord M root.terminals := by
    rw [matching_mask_word_eq,hProject]
  rw [hTermWord] at hTerminal
  have hSetup := encoded_search_setup_machine_with_computes M root rfl input shared _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hShared (matching_mask_width_machine_computes G x)) hTerminal hShared
  have hFold := word_fold_machine_computes _ _ _ _ hTrace
  have hFit := encoded_search_state_fits M cost root rfl result hValid (hZero.symm ▸ Nat.zero_le _)
  have hResult := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hSetup hFold)
    (keep_padded_framed_word_computes width _ hFit)
  have hRuns : parityCutSearch.runs input (gadgetOddCutDecisionWord M result) :=
    PolyMachine.runs_toBoundedMachine _ hResult
  have hWire : input = BoundedWeights.frameWord
      (BoundedWeights.frameWord (parityCutGraphWord hn ends hEnds) (BoundedWeights.vectorWord x))
      (BoundedWeights.setWord T) := by
    have he : pointWord (G := G) x = BoundedWeights.vectorWord x := by
      simp only [pointWord,BoundedWeights.vectorWord,show ratWord = BoundedWeights.ratWord from funext ratWord_eq]
    change paritySearchLine hn ends hEnds x T = _
    unfold paritySearchLine matchingOddCutParameters
    rw [show pointWord (G := matchingCutInstance hn ends hEnds) x = _ from he]
    rfl
  rw [hWire] at hRuns
  have hCost (U : Finset (Fin n)) : matchingCutMass ends x U =
      ∑ e : Fin m, if ((ends e).1 ∈ U) ≠ ((ends e).2 ∈ U) then x e else 0 := by
    rw [matchingCutMass,matchingCut,sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases h₁ : (ends e).1 ∈ U <;> by_cases h₂ : (ends e).2 ∈ U <;> simp [separatesEndpoints,h₁,h₂]
  cases result with
  | inl Y =>
    have hCut : root.reports cost 1 (some Y) := hValid
    let U := matchingMaskProject G Y
    change parityCutSearch.runs _ (true :: pairCutBlockMaskWord M Y) at hRuns
    rw [show pairCutBlockMaskWord M Y = ordinaryBlockMaskWord G U from matching_mask_word_eq G Y] at hRuns
    have hMass : cost Y < 1 := hCut.2.2
    change matchingCutMass ends x U < 1 at hMass
    rw [hCost] at hMass
    have hMask : ordinaryBlockMaskWord G U = BoundedWeights.wordBatch ((BoundedWeights.setWord U).map fun b => [b]) := by
      simp only [ordinaryBlockMaskWord,BoundedWeights.setWord,List.map_ofFn,Function.comp_def]
      rfl
    exact Or.inr ⟨U,(hOdd Y).mp hCut.2.1,hMass,hMask ▸ hRuns⟩
  | inr tasks =>
    have hLen := odd_cut_worklist_length_le_weight tasks
    change oddCutWorklistWeight tasks = 0 at hZero
    have hEmpty : tasks = [] := List.length_eq_zero_iff.mp (by omega)
    subst tasks
    have hWorklist : OddCutWorklist.Valid root cost 1 [] := hValid
    refine Or.inl ⟨fun U hU => ?_,hRuns⟩
    by_contra! hMass
    let Y := U.map eqv.symm.toEmbedding
    have hProj : matchingMaskProject G Y = U := matching_mask_project_inverse G U
    have hParity := (hOdd Y).mpr (hProj.symm ▸ hU)
    have hCost' : cost Y < 1 := by
      change matchingCutMass ends x (matchingMaskProject G Y) < 1
      rwa [hProj,hCost]
    obtain ⟨_,hNil,_⟩ := hWorklist.witness_iff.mp ⟨Y,(fun _ h => (List.not_mem_nil h).elim),hParity,hCost'⟩
    exact (List.not_mem_nil hNil).elim

end BoundedWeights.ExactLP
