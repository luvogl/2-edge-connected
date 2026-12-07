module

public import Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionLP
public import Solution.Optimization.ExactLP.TerminalCover.MatchingResidualSeparation
import all Solution.Optimization.ExactLP.Separation.ContractedOrdinaryCutLPEncoding
import all Solution.Optimization.ExactLP.Separation.CutCrossingEncoding
import all Solution.Optimization.ExactLP.Separation.GadgetMaskOperations
import all Solution.Optimization.ExactLP.Separation.GadgetSearchEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutPathEncoding
import all Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Slack.InputParsing
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionLP
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualEncoding
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualSeparation
import Solution.Optimization.ExactLP.Imports

/-! # Encoding individual rows of the matching direction LP -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

noncomputable section

private def directionIndicatorMachine (a : ℚ) : PolyMachine :=
  mapWordMachine (fun b => ratWord (if b then a else 0)) []

private theorem direction_indicator_machine_computes (a : ℚ) (b : Bool) :
    (directionIndicatorMachine a).computes [b] (ratWord (if b then a else 0)) := by
  simpa only [directionIndicatorMachine, List.flatMap_singleton, List.append_nil] using
    map_word_machine_computes (fun bit => ratWord (if bit then a else 0)) [] [b]

private def directionIndexBitMachine (offset : ℕ) : PolyMachine :=
  let base := mapWordMachine (fun _ => []) (unaryNatWord offset)
  let rank := composePolyMachines (unarySumMachine keepFrameContextMachine base) countFlagsMachine
  composePolyMachines (pairOutputMachine rank takeFramePayloadMachine) natEqualityMachine

private theorem direction_index_bit_machine_computes (offset index target : ℕ) :
    (directionIndexBitMachine offset).computes (slackContextWord (unaryNatWord index) (natWord target))
      [decide (index + offset = target)] := by
  let input := slackContextWord (unaryNatWord index) (natWord target)
  have hIndex := keep_frame_context_machine_computes (unaryNatWord index) (natWord target)
  have hRank := compose_poly_machines_computes _ _ _ _ _
    (unary_sum_machine_computes hIndex (constant_word_machine_computes input (unaryNatWord offset)))
    (count_unary_nat_word_machine_computes (index + offset))
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hRank (take_frame_payload_computes (unaryNatWord index) (natWord target)))
    (nat_equality_machine_computes _ _)

private def directionCoordinateCoefficientsMachine (offset : ℕ) (a : ℚ) : PolyMachine :=
  unaryIndexedBatchMachine (composePolyMachines (directionIndexBitMachine offset) (directionIndicatorMachine a))

private theorem direction_coordinate_coefficients_machine_computes (width offset target : ℕ) (a : ℚ) :
    (directionCoordinateCoefficientsMachine offset a).computes (slackContextWord (unaryNatWord width) (natWord target))
      ((List.ofFn fun e : Fin width => if e.val + offset = target then a else 0).flatMap ratWord) := by
  have hEntry (e : Fin width) := compose_poly_machines_computes _ _ _ _ _
    (direction_index_bit_machine_computes offset e.val target)
    (direction_indicator_machine_computes a (decide (e.val + offset = target)))
  simp only [decide_eq_true_eq] at hEntry
  have h := unary_indexed_batch_machine_computes
    (composePolyMachines (directionIndexBitMachine offset) (directionIndicatorMachine a)) width (natWord target)
    (fun e => ratWord (if e.val + offset = target then a else 0)) hEntry
  simpa only [directionCoordinateCoefficientsMachine, List.ofFn_eq_map, List.flatMap_map, Function.comp_def] using h

private def directionCoordinateRowMachine (negative : Bool) : PolyMachine :=
  let index := composePolyMachines keepFrameContextMachine countFlagsMachine
  let coeffs := directionCoordinateCoefficientsMachine 0 (if negative then -1 else 1)
  composePolyMachines (composePolyMachines (pairOutputMachine takeFramePayloadMachine index) coeffs)
    (addWordPrefixMachine (ratWord (-1)))

private theorem direction_coordinate_row_machine_computes {m : ℕ} (i : Fin m) (negative : Bool) :
    (directionCoordinateRowMachine negative).computes (slackContextWord (unaryNatWord i.val) (unaryNatWord m))
      (encodeListedLPRow (-1, if negative then (coordinateLPObjective i).map Neg.neg else coordinateLPObjective i)) := by
  let a : ℚ := if negative then -1 else 1
  let bits := (List.ofFn fun e : Fin m => if e.val + 0 = i.val then a else 0).flatMap ratWord
  have hIndex := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (unaryNatWord i.val) (unaryNatWord m))
    (count_unary_nat_word_machine_computes i.val)
  have hCoeffs := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (take_frame_payload_computes (unaryNatWord i.val) (unaryNatWord m)) hIndex)
    (direction_coordinate_coefficients_machine_computes m 0 i.val a)
  have hWord : ratWord (-1) ++ bits =
      encodeListedLPRow (-1, if negative then (coordinateLPObjective i).map Neg.neg else coordinateLPObjective i) := by
    cases negative
    · simp [bits, a, encodeListedLPRow, coordinateLPObjective, Fin.val_inj]
    · simp only [bits, a, encodeListedLPRow, coordinateLPObjective, Nat.add_zero, Fin.val_inj, ite_true, List.map_ofFn]
      congr 2
      rw [List.ofFn_inj]
      funext e
      by_cases h : e = i <;> simp [h]
  exact hWord ▸ compose_poly_machines_computes _ _ _ _ _ hCoeffs (add_word_prefix_machine_computes (ratWord (-1)) bits)

private def matchingDirectionCutEntryMachine : PolyMachine :=
  let graph := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let shore := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let graphFields := pairOutputMachine graph (composePolyMachines graph graphUnaryDimensionsMachine)
  let edge := composePolyMachines (pairOutputMachine keepFrameContextMachine graphFields) pathEntryEdgeMachine
  composePolyMachines (composePolyMachines (pairOutputMachine edge shore) shoreCrossingMachine) (directionIndicatorMachine 1)

private theorem matching_direction_cut_entry_machine_computes (G : Instance) (U : Shore G) (e : Fin G.m) :
    matchingDirectionCutEntryMachine.computes
      (slackContextWord (unaryNatWord e.val) (slackContextWord (graphWord G) (shoreWord (G := G) U)))
      (ratWord (if e ∈ matchingCut G.link U then 1 else 0)) := by
  let mask := shoreWord (G := G) U
  let shared := slackContextWord (graphWord G) mask
  have hPayload := take_frame_payload_computes (unaryNatWord e.val) shared
  have hGraph := compose_poly_machines_computes _ _ _ _ _ hPayload (keep_frame_context_machine_computes (graphWord G) mask)
  have hShore := compose_poly_machines_computes _ _ _ _ _ hPayload (take_frame_payload_computes (graphWord G) mask)
  have hFields := pair_output_machine_computes _ _ _ _ _ hGraph
    (compose_poly_machines_computes _ _ _ _ _ hGraph (graph_unary_dimensions_machine_computes G))
  have hEdge := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (keep_frame_context_machine_computes (unaryNatWord e.val) shared) hFields)
    (path_entry_edge_machine_computes G e)
  have hCross := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hEdge hShore) (shore_crossing_machine_computes G U (G.link e).1 (G.link e).2)
  have hIff : shoreCrossingBit U (G.link e) = true ↔ e ∈ matchingCut G.link U := by
    rw [shore_crossing_bit_true, mem_matchingCut]
    rfl
  have hWord : (if shoreCrossingBit U (G.link e) then (1 : ℚ) else 0) = (if e ∈ matchingCut G.link U then 1 else 0) := by
    simp only [hIff]
  have hCoeff := direction_indicator_machine_computes 1 (shoreCrossingBit U (G.link e))
  rw [hWord] at hCoeff
  exact compose_poly_machines_computes _ _ _ _ _ hCross hCoeff

private def matchingDirectionCutCoefficientsMachine : PolyMachine :=
  let count := composePolyMachines keepFrameContextMachine matchingGraphLinkCountMachine
  let copy := mapWordMachine (fun bit => [bit]) []
  composePolyMachines (pairOutputMachine count copy) (unaryIndexedBatchMachine matchingDirectionCutEntryMachine)

private theorem matching_direction_cut_coefficients_machine_computes (G : Instance) (U : Shore G) :
    matchingDirectionCutCoefficientsMachine.computes (slackContextWord (graphWord G) (shoreWord (G := G) U))
      ((matchingDirectionCutCoefficients G.link U).flatMap ratWord) := by
  let mask := shoreWord (G := G) U
  let input := slackContextWord (graphWord G) mask
  have hCount := compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes (graphWord G) mask)
    (matching_graph_link_count_machine_computes G)
  have hCopy : (mapWordMachine (fun bit => [bit]) []).computes input input := by
    simpa using map_word_machine_computes (fun bit => [bit]) [] input
  have hBatch := unary_indexed_batch_machine_computes matchingDirectionCutEntryMachine G.m input
    (fun e => ratWord (if e ∈ matchingCut G.link U then 1 else 0)) (matching_direction_cut_entry_machine_computes G U)
  simpa only [matchingDirectionCutCoefficientsMachine, matchingDirectionCutCoefficients, List.ofFn_eq_map,
    List.flatMap_map, Function.comp_def] using
    compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hCount hCopy) hBatch

private theorem matching_ordinary_mask_bits_machine_computes (G : Instance) (U : Shore G) :
    gadgetMaskBitsMachine.computes (ordinaryBlockMaskWord G U) (shoreWord (G := G) U) := by
  let bit (v : Fin G.n) : Word := [decide (v ∈ U)]
  have hBatch := batch_machine_on_entries (mapWordMachine (fun b => [b]) []) (List.finRange G.n) bit bit
    (fun v _ => by simpa using map_word_machine_computes (fun b => [b]) [] (bit v))
  rw [← List.map_eq_flatMap] at hBatch
  simpa only [gadgetMaskBitsMachine, ordinaryBlockMaskWord, shoreWord, List.ofFn_eq_map, bit] using hBatch

private def matchingDirectionStoredShoreMachine : PolyMachine :=
  composePolyMachines (pairOutputMachine keepFrameContextMachine (composePolyMachines takeFramePayloadMachine gadgetMaskBitsMachine))
    matchingDirectionCutCoefficientsMachine

private theorem matching_direction_stored_shore_machine_computes (G : Instance) (U : Shore G) :
    matchingDirectionStoredShoreMachine.computes (slackContextWord (graphWord G) (ordinaryBlockMaskWord G U))
      ((matchingDirectionCutCoefficients G.link U).flatMap ratWord) :=
  compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _
    (keep_frame_context_machine_computes (graphWord G) (ordinaryBlockMaskWord G U))
    (compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes (graphWord G) (ordinaryBlockMaskWord G U))
      (matching_ordinary_mask_bits_machine_computes G U))) (matching_direction_cut_coefficients_machine_computes G U)

private def matchingDirectionStoredCoordinateMachine : PolyMachine :=
  let width := composePolyMachines keepFrameContextMachine matchingGraphLinkCountMachine
  composePolyMachines (pairOutputMachine width takeFramePayloadMachine) (directionCoordinateCoefficientsMachine 1 1)

private theorem matching_direction_stored_coordinate_machine_computes (G : Instance) (e : Option (Fin G.m)) :
    let index := e.elim 0 (fun i => i.val + 1)
    matchingDirectionStoredCoordinateMachine.computes (slackContextWord (graphWord G) (natWord index))
      ((matchingDirectionRowCoefficients G.link (e.map Sum.inl)).flatMap ratWord) := by
  let index := e.elim 0 (fun i => i.val + 1)
  have hCount := compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes (graphWord G) (natWord index))
    (matching_graph_link_count_machine_computes G)
  have hCoeffs := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hCount (take_frame_payload_computes (graphWord G) (natWord index)))
    (direction_coordinate_coefficients_machine_computes G.m 1 index 1)
  cases e with
  | none =>
    simpa only [matchingDirectionStoredCoordinateMachine, index, Option.elim_none, Nat.add_one_ne_zero, ite_false, List.ofFn_const, Option.map_none,
      matchingDirectionRowCoefficients] using hCoeffs
  | some e =>
    simpa only [matchingDirectionStoredCoordinateMachine, index, Option.elim_some, Nat.add_right_cancel_iff, Fin.val_inj, Option.map_some,
      matchingDirectionRowCoefficients, coordinateLPObjective] using hCoeffs

private def matchingDirectionKnownCoefficientsMachine : PolyMachine :=
  let tagAndData := composePolyMachines takeFramePayloadMachine dropHeadMachine
  let tag := composePolyMachines tagAndData headBitMachine
  let data := composePolyMachines tagAndData dropHeadMachine
  composePolyMachines (pairOutputMachine tag (pairOutputMachine keepFrameContextMachine data))
    (branchPayloadMachine matchingDirectionStoredShoreMachine matchingDirectionStoredCoordinateMachine)

private theorem matching_direction_known_coefficients_machine_computes (G : Instance)
    (r : MatchingConeRow (Fin G.n) (Fin G.m)) :
    matchingDirectionKnownCoefficientsMachine.computes (slackContextWord (graphWord G) (matchingSeparationReplyWord G (some r)))
      ((matchingDirectionRowCoefficients G.link r).flatMap ratWord) := by
  have hRun (tag : Bool) (data output : Word)
      (h : (if tag then matchingDirectionStoredShoreMachine else matchingDirectionStoredCoordinateMachine).computes
        (slackContextWord (graphWord G) data) output) :
      matchingDirectionKnownCoefficientsMachine.computes (slackContextWord (graphWord G) (true :: tag :: data)) output := by
    let raw := true :: tag :: data
    have hTagAndData := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes (graphWord G) raw)
      (drop_head_machine_computes raw)
    have hTag := compose_poly_machines_computes _ _ _ _ _ hTagAndData (head_bit_machine_computes tag data)
    have hData := compose_poly_machines_computes _ _ _ _ _ hTagAndData (drop_head_machine_computes (tag :: data))
    exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hTag
      (pair_output_machine_computes _ _ _ _ _ (keep_frame_context_machine_computes (graphWord G) raw) hData))
      (branch_payload_machine_computes _ _ tag _ output h)
  rcases r with _ | (e | ⟨U, hU⟩)
  · exact hRun false (natWord 0) _ (matching_direction_stored_coordinate_machine_computes G none)
  · exact hRun false (natWord (e.val + 1)) _ (matching_direction_stored_coordinate_machine_computes G (some e))
  · exact hRun true (ordinaryBlockMaskWord G U) _ (matching_direction_stored_shore_machine_computes G U)

private def matchingDirectionKnownRowMachine : PolyMachine :=
  composePolyMachines matchingDirectionKnownCoefficientsMachine (addWordPrefixMachine (ratWord 0))

private theorem matching_direction_known_row_machine_computes (G : Instance)
    (r : MatchingConeRow (Fin G.n) (Fin G.m)) :
    matchingDirectionKnownRowMachine.computes (slackContextWord (graphWord G) (matchingSeparationReplyWord G (some r)))
      (encodeListedLPRow (0, matchingDirectionRowCoefficients G.link r)) :=
  compose_poly_machines_computes _ _ _ _ _ (matching_direction_known_coefficients_machine_computes G r)
    (add_word_prefix_machine_computes (ratWord 0) _)

private def matchingDirectionDegreeRowMachine : PolyMachine :=
  let graph := takeFramePayloadMachine
  let rank := composePolyMachines keepFrameContextMachine countFlagsMachine
  let vertices := composePolyMachines (composePolyMachines graph graphUnaryDimensionsMachine) keepFrameContextMachine
  let mask := composePolyMachines (pairOutputMachine vertices rank) (unaryIndexedBatchMachine (directionIndexBitMachine 0))
  composePolyMachines (composePolyMachines (pairOutputMachine graph mask) matchingDirectionCutCoefficientsMachine)
    (addWordPrefixMachine (ratWord 0))

private theorem matching_direction_degree_row_machine_computes (G : Instance) (v : Fin G.n) :
    matchingDirectionDegreeRowMachine.computes (slackContextWord (unaryNatWord v.val) (graphWord G))
      (encodeListedLPRow (0, matchingDirectionCutCoefficients G.link {v})) := by
  let ticks := unaryNatWord v.val
  let mask := shoreWord (G := G) {v}
  have hGraph := take_frame_payload_computes ticks (graphWord G)
  have hRank := compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes ticks (graphWord G))
    (count_unary_nat_word_machine_computes v.val)
  have hVertices := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hGraph (graph_unary_dimensions_machine_computes G))
    (keep_frame_context_machine_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord G.f) (unaryNatWord G.m)))
  have hBatch := unary_indexed_batch_machine_computes (directionIndexBitMachine 0) G.n (natWord v.val)
    (fun i => [decide (i.val + 0 = v.val)]) (fun i => direction_index_bit_machine_computes 0 i.val v.val)
  rw [← List.map_eq_flatMap] at hBatch
  have hMaskWord : (List.finRange G.n).map (fun i => decide (i.val + 0 = v.val)) = mask := by
    simp only [mask, shoreWord, List.ofFn_eq_map, Nat.add_zero, Fin.val_inj, Finset.mem_singleton]
  rw [hMaskWord] at hBatch
  have hMask := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hVertices hRank) hBatch
  exact compose_poly_machines_computes _ _ _ _ _ (compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hGraph hMask) (matching_direction_cut_coefficients_machine_computes G {v}))
    (add_word_prefix_machine_computes (ratWord 0) _)

end

end BoundedWeights.ExactLP
