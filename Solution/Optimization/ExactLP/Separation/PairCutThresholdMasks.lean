module

public import Solution.Optimization.ExactLP.Separation.PairCutLPEncoding
public import Solution.Optimization.ExactLP.Separation.PairCutOptimalThreshold
import all Solution.Optimization.ExactLP.Machines.BinaryArithmetic
import all Solution.Optimization.ExactLP.Machines.BinaryIndices
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Separation.GreedyCutPotential
import all Solution.Optimization.ExactLP.Separation.OddCuts
import all Solution.Optimization.ExactLP.Separation.PairCutContractionEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutDimensionEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutLPEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutLPObjective
import all Solution.Optimization.ExactLP.Separation.PairCutLPOrder
import all Solution.Optimization.ExactLP.Separation.PairCutLPSolver
import all Solution.Optimization.ExactLP.Separation.PairCutOptimalThreshold
import all Solution.Optimization.ExactLP.Separation.PairCutSparseLPEncoding
import all Solution.Optimization.ExactLP.Slack.BinaryLPAssignment
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Slack.LPCertificate
import all Solution.Optimization.ExactLP.Slack.OperandLookup
import all Solution.Optimization.ExactLP.Slack.OptimizationReduction

/-! # Computing a minimum pair cut and its exact cost -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private noncomputable def topLevelEntryMachine : PolyMachine :=
  let rank := composePolyMachines keepFrameContextMachine countFlagsMachine
  let lookup := composePolyMachines (concatenateOutputsMachine rank takeFramePayloadMachine)
    rationalLookupMachine
  let one := mapWordMachine (fun _ => []) (ratWord 1)
  let less := composePolyMachines (concatenateOutputsMachine lookup one) rationalLessMachine
  composePolyMachines (composePolyMachines less complementBinaryWordMachine) batchEntryMachine

private theorem top_level_entry_machine_computes (values : List ℚ) (i : ℕ) (hi : i < values.length) :
    topLevelEntryMachine.computes (slackContextWord (unaryNatWord i) (values.flatMap ratWord))
      (batchEntryWord [decide (1 ≤ assignmentAt values i)]) := by
  let data := values.flatMap ratWord
  let input := slackContextWord (unaryNatWord i) data
  let q := assignmentAt values i
  have hRank := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (unaryNatWord i) data) (count_unary_nat_word_machine_computes i)
  have hLookup := rational_lookup_machine_computes values i hi
  rw [← assignment_at_getElem values i hi] at hLookup
  have hQ := compose_poly_machines_computes _ _ _ _ _
    (concatenate_outputs_machine_computes hRank (take_frame_payload_computes (unaryNatWord i) data)) hLookup
  have hCompare := compose_poly_machines_computes _ _ _ _ _
    (concatenate_outputs_machine_computes hQ (constant_word_machine_computes input (ratWord 1)))
    (rational_less_machine_computes q 1)
  have hComplement := complement_binary_word_machine_computes [decide (q < 1)]
  have hBit : [decide (q < 1)].map (fun b => !b) = [decide (1 ≤ q)] := by
    by_cases h : q < 1
    · simp [h, not_le_of_gt h]
    · simp [h, le_of_not_gt h]
  rw [hBit] at hComplement
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hCompare hComplement)
    (batch_entry_machine_computes [decide (1 ≤ q)])

private theorem pair_cut_vertex_assignment_at_rank (G : Instance) (values : List ℚ)
    (i : Fin (pairCutVertices G).length) :
    pairCutAssignment G values (.inl (pairCutVertices G)[i.val]) = assignmentAt values i.val := by
  let before := (pairCutVertices G).map (Sum.inl : G.GadgetVertex → PairCutVariable G)
  let after := ((pairCutPaths G).map Sum.inl ++ (slackLPRowOrder G).map Sum.inr).map
    (Sum.inr : GadgetPathEdge G ⊕ BoxedSlackRow G → PairCutVariable G)
  have hi : i.val < before.length := by simpa only [before, List.length_map] using i.isLt
  have hAll : i.val < (before ++ after).length := by rw [List.length_append]; omega
  have hOuter : (before ++ after)[i.val]'hAll = before[i.val]'hi := List.getElem_append_left hi
  have hInner : before[i.val]'hi = .inl (pairCutVertices G)[i.val] := List.getElem_map Sum.inl
  have hi' : i.val < (pairCutColumnOrder G).length := hAll
  have hIdx : (pairCutColumnOrder G).idxOf (.inl (pairCutVertices G)[i.val]) = i.val :=
    (congrArg (fun a => (pairCutColumnOrder G).idxOf a) (hOuter.trans hInner).symm).trans
      ((pair_cut_column_order_nodup G).idxOf_getElem _ hi')
  simp only [pairCutAssignment, assignmentAt, hIdx]

private def pairCutTopLevel (G : Instance) (values : List ℚ) : Finset G.GadgetVertex :=
  cutLevel (fun v => pairCutAssignment G values (.inl v)) univ 1

private theorem pair_cut_top_level_mask_machine_computes (G : Instance) (values : List ℚ)
    (hWidth : (pairCutVertices G).length ≤ values.length) :
    (unaryIndexedBatchMachine topLevelEntryMachine).computes
      (slackContextWord (unaryNatWord (pairCutVertices G).length) (values.flatMap ratWord))
      (pairCutBlockMaskWord G (pairCutTopLevel G values)) := by
  let vs := pairCutVertices G
  let entry := fun i : Fin vs.length => [decide (1 ≤ assignmentAt values i.val)]
  have hRun := unary_indexed_batch_machine_computes topLevelEntryMachine vs.length (values.flatMap ratWord)
    (fun i => batchEntryWord (entry i))
    (fun i => top_level_entry_machine_computes values i.val (i.isLt.trans_le hWidth))
  have hBits : (List.finRange vs.length).map entry = pairCutBlockEntries G (pairCutTopLevel G values) := by
    unfold pairCutBlockEntries
    rw [← List.ofFn_eq_map]
    refine Eq.trans ?_ (List.ofFn_getElem_eq_map vs _)
    apply congrArg List.ofFn
    funext i
    simp only [entry, pairCutTopLevel, cutLevel, mem_filter, mem_univ, true_and]
    exact congrArg (fun q : ℚ => [decide (1 ≤ q)])
      (pair_cut_vertex_assignment_at_rank G values i).symm
  unfold pairCutBlockMaskWord wordBatch
  rw [← hBits, List.flatMap_map]
  exact hRun

private noncomputable def pairCutReadMinimumMachine : PolyMachine :=
  let optimum := takeFramePayloadMachine
  let cost := composePolyMachines optimum keepFrameContextMachine
  let values := composePolyMachines optimum takeFramePayloadMachine
  let mask := composePolyMachines (pairOutputMachine keepFrameContextMachine values)
    (unaryIndexedBatchMachine topLevelEntryMachine)
  pairOutputMachine cost mask

private noncomputable def pairCutMinimumMachine : PolyMachine :=
  let width := composePolyMachines pairCutRequestDimensionsMachine pairCutVertexCountMachine
  composePolyMachines (pairOutputMachine width pairCutLPOptimizer) pairCutReadMinimumMachine

/-- Solve a pair-cut request and emit the cut's cost followed by its mask. -/
private theorem pair_cut_minimum_machine_computes (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (s t : G.GadgetVertex) (blocks : List (Finset G.GadgetVertex)) (hs : ∀ B ∈ blocks, s ∉ B)
    (hst : s ≠ t) :
    ∃ Y, MinimumPairCut blocks (G.gadgetObjective x) s t Y ∧
      pairCutMinimumMachine.computes (pairCutRequestWord G x s t blocks)
        (slackContextWord (ratWord (G.gadgetObjective x Y)) (pairCutBlockMaskWord G Y)) := by
  obtain ⟨values, hOpt, hRun⟩ := pair_cut_lp_optimizer_computes G x hx s t blocks hs hst
  let Y := pairCutTopLevel G values
  obtain ⟨hMin, hCost⟩ := listed_pair_cut_lp_top_level G x hx blocks s t values hOpt
  change G.gadgetObjective x Y = _ at hCost
  rw [← hCost] at hRun
  let cost := ratWord (G.gadgetObjective x Y)
  let data := values.flatMap ratWord
  let width := unaryNatWord (pairCutVertices G).length
  have hLength : values.length = (pairCutColumnOrder G).length := hOpt.1.1.trans (List.length_map _)
  have hWidth : (pairCutVertices G).length ≤ values.length := by
    rw [hLength]
    unfold pairCutColumnOrder
    simp only [List.length_append, List.length_map, Nat.le_add_right]
  have hTicks := compose_poly_machines_computes _ _ _ _ _
    (pair_cut_request_dimensions_machine_computes G x s t blocks) (pair_cut_vertex_count_machine_computes G)
  have hOptimum := take_frame_payload_computes width (slackContextWord cost data)
  have hCostOut := compose_poly_machines_computes _ _ _ _ _ hOptimum (keep_frame_context_machine_computes cost data)
  have hValues := compose_poly_machines_computes _ _ _ _ _ hOptimum (take_frame_payload_computes cost data)
  have hWidthOut := keep_frame_context_machine_computes width (slackContextWord cost data)
  have hMask := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hWidthOut hValues)
    (pair_cut_top_level_mask_machine_computes G values hWidth)
  exact ⟨Y, hMin, compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hTicks hRun)
    (pair_output_machine_computes _ _ _ _ _ hCostOut hMask)⟩

end BoundedWeights.ExactLP
