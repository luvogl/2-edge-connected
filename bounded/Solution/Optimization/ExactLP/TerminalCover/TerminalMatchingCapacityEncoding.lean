module

public import Solution.Optimization.ExactLP.TerminalCover.TerminalMatchingReduction
import all Solution.Optimization.ExactLP.Foundation
import all Solution.Optimization.ExactLP.Separation.CutCrossingEncoding
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Slack.OperandLookup
import all Solution.Optimization.ExactLP.TerminalCover.Decomposition
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionRows
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionSearch
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualEncoding
import all Solution.Optimization.ExactLP.TerminalCover.TerminalMatchingReduction
import all Solution.Optimization.ExactLP.WordEncoding
import Solution.Optimization.ExactLP.Imports

/-! # Computing the per-vertex capacities of the terminal-cover matching graph -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

noncomputable section

private theorem finset_mask_count {n : ℕ} (S : Finset (Fin n)) :
    (List.ofFn (fun i : Fin n => decide (i ∈ S))).countP id = S.card := by
  let test (i : Fin n) := decide (i ∈ S)
  have hSet : ((List.finRange n).filter test).toFinset = S := by
    ext i
    simp [test]
  rw [List.ofFn_eq_map, List.countP_map, Function.id_comp, List.countP_eq_length_filter]
  change ((List.finRange n).filter test).length = S.card
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter test), hSet]

private def keepTrueTicksMachine : PolyMachine := mapWordMachine (fun bit => if bit then [true] else []) []

private theorem keep_true_ticks_machine_computes (w : Word) :
    keepTrueTicksMachine.computes w (unaryNatWord (w.countP id)) := by
  have hTicks : w.flatMap (fun bit : Bool => if bit then [true] else []) = unaryNatWord (w.countP id) := by
    induction w with
    | nil => rfl
    | cons bit rest ih =>
      cases bit <;> simp [List.flatMap_cons, ih, unaryNatWord, List.replicate_succ]
  simpa only [keepTrueTicksMachine, List.append_nil, hTicks] using
    map_word_machine_computes (fun bit => if bit then [true] else []) [] w

private def unarySubtractStepMachine : PolyMachine := composePolyMachines keepFrameContextMachine dropHeadMachine

private theorem unary_subtract_fold_trace (a b : ℕ) :
    NonincreasingWordFold unarySubtractStepMachine (unaryNatWord a) (List.replicate b []) (unaryNatWord (a - b)) := by
  induction b generalizing a with
  | zero => simpa only [Nat.sub_zero, List.replicate_zero] using
      (WordFoldTrace.nil (m := unarySubtractStepMachine) (width := fun before after => after ≤ before) (unaryNatWord a))
  | succ b ih =>
    have hHead := drop_head_machine_computes (unaryNatWord a)
    have hTail : (unaryNatWord a).tail = unaryNatWord (a - 1) := by cases a <;> rfl
    rw [hTail] at hHead
    have hStep := compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes (unaryNatWord a) []) hHead
    have hLength : (unaryNatWord (a - 1)).length ≤ (unaryNatWord a).length := by
      simpa only [unaryNatWord, List.length_replicate] using Nat.sub_le a 1
    have hRest := ih (a - 1)
    rw [show a - 1 - b = a - (b + 1) by omega] at hRest
    rw [List.replicate_succ]
    exact .cons hStep hLength hRest

private def unaryPairSubtractMachine : PolyMachine :=
  let jobs := composePolyMachines takeFramePayloadMachine (mapWordMachine (fun _ => [false]) [])
  composePolyMachines (pairOutputMachine keepFrameContextMachine jobs) (wordFoldMachine unarySubtractStepMachine)

private theorem unary_pair_subtract_machine_computes (a b : ℕ) :
    unaryPairSubtractMachine.computes (slackContextWord (unaryNatWord a) (unaryNatWord b)) (unaryNatWord (a - b)) := by
  have hJobs := map_word_machine_computes (fun _ => [false]) [] (unaryNatWord b)
  simp only [unaryNatWord, List.flatMap_replicate, List.flatten_replicate_singleton, List.append_nil,
    ← word_batch_empty_entries] at hJobs
  have hShared := compose_poly_machines_computes _ _ _ _ _
    (take_frame_payload_computes (unaryNatWord a) (unaryNatWord b)) hJobs
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (keep_frame_context_machine_computes (unaryNatWord a) (unaryNatWord b)) hShared)
    (word_fold_machine_computes_nonincreasing _ _ _ _ (unary_subtract_fold_trace a b))

private def terminalMatchingVertexMaskMachine : PolyMachine :=
  let vertex := composePolyMachines keepFrameContextMachine countFlagsMachine
  let count := composePolyMachines (composePolyMachines takeFramePayloadMachine graphUnaryDimensionsMachine) keepFrameContextMachine
  composePolyMachines (pairOutputMachine count vertex) (unaryIndexedBatchMachine (directionIndexBitMachine 0))

private theorem terminal_matching_vertex_mask_machine_computes (G : Instance) (v : Fin G.n) :
    terminalMatchingVertexMaskMachine.computes (slackContextWord (unaryNatWord v.val) (graphWord G)) (shoreWord (G := G) {v}) := by
  let index := unaryNatWord v.val
  have hGraph := take_frame_payload_computes index (graphWord G)
  have hRank := compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes index (graphWord G))
    (count_unary_nat_word_machine_computes v.val)
  have hCount := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hGraph (graph_unary_dimensions_machine_computes G))
    (keep_frame_context_machine_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord G.f) (unaryNatWord G.m)))
  have hBatch := unary_indexed_batch_machine_computes (directionIndexBitMachine 0) G.n (natWord v.val)
    (fun i => [decide (i.val + 0 = v.val)]) (fun i => direction_index_bit_machine_computes 0 i.val v.val)
  rw [← List.map_eq_flatMap] at hBatch
  have hWord : (List.finRange G.n).map (fun i => decide (i.val + 0 = v.val)) = shoreWord (G := G) {v} := by
    simp only [shoreWord, List.ofFn_eq_map, Nat.add_zero, Fin.val_inj, Finset.mem_singleton]
  rw [hWord] at hBatch
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hCount hRank) hBatch

private theorem shore_free_crossing_flags (G : Instance) (U : Shore G) :
    shoreFreeCrossingsMachine.computes (slackContextWord (graphWord G) (shoreWord (G := G) U))
      (List.ofFn (fun i : Fin G.f => decide (i ∈ G.cutFree U))) := by
  have h := shore_free_crossings_machine_computes G U
  have hBit (i : Fin G.f) : shoreCrossingBit U (G.free i) = decide (i ∈ G.cutFree U) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, cutFree_mem_crosses, shore_crossing_bit_true]
    rfl
  simpa only [hBit, List.ofFn_eq_map] using h

private def terminalMatchingPaidFlagsMachine : PolyMachine :=
  let count := composePolyMachines keepFrameContextMachine matchingGraphLinkCountMachine
  let zero := composePolyMachines (pairOutputMachine count matchingDirectionCutCoefficientsMachine) matchingDirectionZeroFlagsMachine
  composePolyMachines zero complementBinaryWordMachine

private theorem terminal_matching_paid_flags_machine_computes (G : Instance) (U : Shore G) :
    terminalMatchingPaidFlagsMachine.computes (slackContextWord (graphWord G) (shoreWord (G := G) U))
      (List.ofFn (fun i : Fin G.m => decide (i ∈ G.cutLinks U))) := by
  let x : Point G := fun i => if i ∈ matchingCut G.link U then 1 else 0
  let bits := List.ofFn (fun i => decide (x i = 0))
  have hGraph := keep_frame_context_machine_computes (graphWord G) (shoreWord (G := G) U)
  have hCount := compose_poly_machines_computes _ _ _ _ _ hGraph (matching_graph_link_count_machine_computes G)
  have hCoeffs := matching_direction_cut_coefficients_machine_computes G U
  have hZeros := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hCount hCoeffs)
    (matching_direction_zero_flags_machine_computes G x)
  have hFlip := complement_binary_word_machine_computes bits
  have hBits : bits.map Bool.not = List.ofFn (fun i : Fin G.m => decide (i ∈ G.cutLinks U)) := by
    change (List.ofFn (fun i => decide (x i = 0))).map Bool.not = _
    rw [List.map_ofFn, List.ofFn_inj]
    funext i
    rw [← matchingCut_link]
    by_cases hi : i ∈ matchingCut G.link U <;> simp [x, hi]
  rw [hBits] at hFlip
  exact compose_poly_machines_computes _ _ _ _ _ hZeros hFlip

private def terminalMatchingVertexCapacityMachine : PolyMachine :=
  let mask := pairOutputMachine takeFramePayloadMachine terminalMatchingVertexMaskMachine
  let free := composePolyMachines mask (composePolyMachines shoreFreeCrossingsMachine keepTrueTicksMachine)
  let paid := composePolyMachines mask (composePolyMachines terminalMatchingPaidFlagsMachine keepTrueTicksMachine)
  let demand := composePolyMachines (pairOutputMachine (mapWordMachine (fun _ => []) (unaryNatWord 2)) free) unaryPairSubtractMachine
  composePolyMachines (pairOutputMachine paid demand) unaryPairSubtractMachine

private theorem terminal_matching_vertex_capacity_machine_computes (G : Instance) (v : Fin G.n) :
    terminalMatchingVertexCapacityMachine.computes (slackContextWord (unaryNatWord v.val) (graphWord G))
      (unaryNatWord (terminalMatchingCapacity G v)) := by
  let input := slackContextWord (unaryNatWord v.val) (graphWord G)
  let U : Shore G := {v}
  have hParams := pair_output_machine_computes _ _ _ _ _ (take_frame_payload_computes (unaryNatWord v.val) (graphWord G))
    (terminal_matching_vertex_mask_machine_computes G v)
  have hFreeTicks := keep_true_ticks_machine_computes (List.ofFn (fun i : Fin G.f => decide (i ∈ G.cutFree U)))
  have hPaidTicks := keep_true_ticks_machine_computes (List.ofFn (fun i : Fin G.m => decide (i ∈ G.cutLinks U)))
  rw [finset_mask_count] at hFreeTicks hPaidTicks
  have hFree := compose_poly_machines_computes _ _ _ _ _ hParams
    (compose_poly_machines_computes _ _ _ _ _ (shore_free_crossing_flags G U) hFreeTicks)
  have hPaid := compose_poly_machines_computes _ _ _ _ _ hParams
    (compose_poly_machines_computes _ _ _ _ _ (terminal_matching_paid_flags_machine_computes G U) hPaidTicks)
  have hDemand := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (constant_word_machine_computes input (unaryNatWord 2)) hFree)
    (unary_pair_subtract_machine_computes 2 (G.cutFree U).card)
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hPaid hDemand)
    (unary_pair_subtract_machine_computes (G.cutLinks U).card (G.terminalDemand v))

private def terminalMatchingCapacityTableWord (G : Instance) : Word :=
  wordBatch (List.ofFn (fun v => unaryNatWord (terminalMatchingCapacity G v)))

private def terminalMatchingCapacityTableMachine : PolyMachine :=
  let count := composePolyMachines graphUnaryDimensionsMachine keepFrameContextMachine
  let entry := composePolyMachines terminalMatchingVertexCapacityMachine batchEntryMachine
  composePolyMachines (pairOutputMachine count (mapWordMachine (fun bit => [bit]) [])) (unaryIndexedBatchMachine entry)

/-- A unary record for each vertex, in graph order. The same table specifies
slot counts and the attachment-edge multiplicities. -/
private theorem terminal_matching_capacity_table_machine_computes (G : Instance) :
    terminalMatchingCapacityTableMachine.computes (graphWord G) (terminalMatchingCapacityTableWord G) := by
  have hCount := compose_poly_machines_computes _ _ _ _ _ (graph_unary_dimensions_machine_computes G)
    (keep_frame_context_machine_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord G.f) (unaryNatWord G.m)))
  have hCopy : (mapWordMachine (fun bit => [bit]) []).computes (graphWord G) (graphWord G) := by
    simpa using map_word_machine_computes (fun bit => [bit]) [] (graphWord G)
  have hBatch := unary_indexed_batch_machine_computes (composePolyMachines terminalMatchingVertexCapacityMachine batchEntryMachine)
    G.n (graphWord G) (fun v => batchEntryWord (unaryNatWord (terminalMatchingCapacity G v))) (fun v =>
      compose_poly_machines_computes _ _ _ _ _ (terminal_matching_vertex_capacity_machine_computes G v) (batch_entry_machine_computes _))
  simpa only [terminalMatchingCapacityTableMachine, terminalMatchingCapacityTableWord, wordBatch, List.ofFn_eq_map,
    List.flatMap_map, Function.comp_def] using
    compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hCount hCopy) hBatch

end

end BoundedWeights.ExactLP
