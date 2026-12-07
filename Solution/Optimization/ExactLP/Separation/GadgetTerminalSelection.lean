module

public import Solution.Optimization.ExactLP.Separation.GadgetMaskOperations
import all Solution.Optimization.ExactLP.Machines.Batch
import all Solution.Optimization.ExactLP.Machines.BinaryArithmetic
import all Solution.Optimization.ExactLP.Machines.BinaryIndices
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.Reachability
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Separation.GadgetMaskOperations
import all Solution.Optimization.ExactLP.Separation.GadgetTerminalMask
import all Solution.Optimization.ExactLP.Separation.PairCutLPHeader
import all Solution.Optimization.ExactLP.Separation.PairCutLPOrder
import all Solution.Optimization.ExactLP.Separation.PairCutTerminalEncoding
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.OperandLookup
import all Solution.Optimization.ExactLP.Slack.PruningTasks
import all Solution.Optimization.ExactLP.Slack.ResidualQueries
import all Solution.Optimization.ExactLP.WordEncoding

/-! # Selecting two active terminals from a gadget mask -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private def gadgetTerminalIndices (G : Instance) (T : Finset G.GadgetVertex) :
    Finset (Fin (pairCutVertices G).length) :=
  univ.filter fun i => (pairCutVertices G)[i.val] ∈ T

private theorem gadget_terminal_mask_eq_vertex_mask (G : Instance) (T : Finset G.GadgetVertex) :
    (pairCutVertices G).map (fun v => decide (v ∈ T)) = vertexMask (gadgetTerminalIndices G T) := by
  apply List.ext_getElem
  · simp only [List.length_map, vertexMask, List.length_ofFn]
  · intro i hi hj
    simp only [List.getElem_map, vertexMask, List.getElem_ofFn, gadgetTerminalIndices, mem_filter,
      mem_univ, true_and]

private def gadgetTerminalPositions (G : Instance) (T : Finset G.GadgetVertex) :
    List (Fin (pairCutVertices G).length) :=
  shoreInsidePositions (gadgetTerminalIndices G T)

private theorem gadget_terminal_positions_length (G : Instance) (T : Finset G.GadgetVertex) :
    (gadgetTerminalPositions G T).length = T.card := by
  have hCount := gadget_mask_count G T
  rw [gadget_terminal_mask_eq_vertex_mask G T] at hCount
  have hLen : (vertexMask (gadgetTerminalIndices G T)).countP id =
      (gadgetTerminalPositions G T).length := by
    rw [vertexMask, List.ofFn_eq_map, List.countP_map, Function.id_comp, List.countP_eq_length_filter]
    rfl
  exact hLen.symm.trans hCount

private theorem gadget_terminal_position_mem (G : Instance) (T : Finset G.GadgetVertex)
    (i : Fin (pairCutVertices G).length) (hi : i ∈ gadgetTerminalPositions G T) :
    (pairCutVertices G)[i.val] ∈ T := by
  exact (mem_filter.mp (of_decide_eq_true (List.mem_filter.mp hi).2)).2

private noncomputable def gadgetActiveRanksMachine : PolyMachine :=
  composePolyMachines (composePolyMachines gadgetMaskBitsMachine insideIndexMachine) encodeBinaryRanksMachine

private theorem gadget_active_ranks_machine_computes (G : Instance) (T : Finset G.GadgetVertex) :
    gadgetActiveRanksMachine.computes (pairCutBlockMaskWord G T)
      (wordBatch ((gadgetTerminalPositions G T).map fun i => natWord i.val)) := by
  have hMask := gadget_mask_bits_machine_computes G T
  rw [gadget_terminal_mask_eq_vertex_mask G T] at hMask
  have hInside := inside_index_machine_computes (vertexMask (gadgetTerminalIndices G T))
  rw [inside_index_words_vertex_mask] at hInside
  have hBinary := encode_binary_ranks_machine_computes ((gadgetTerminalPositions G T).map Fin.val)
  simp only [List.map_map, Function.comp_def, gadgetTerminalPositions] at hBinary
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hMask hInside) hBinary

private noncomputable def rankBatchHasPairMachine : PolyMachine :=
  let ticks := concatenateOutputsMachine pairCutBlockCountMachine (mapWordMachine (fun _ => []) [false, false])
  composePolyMachines ticks (composePolyMachines dropHeadMachine headBitMachine)

private theorem rank_batch_has_pair_machine_computes (entries : List Word) :
    rankBatchHasPairMachine.computes (wordBatch entries) [decide (2 ≤ entries.length)] := by
  have hTicks := batch_machine_on_entries (mapWordMachine (fun _ => []) [true]) entries id (fun _ => [true])
    (fun r _ => constant_word_machine_computes r [true])
  simp only [List.map_id_fun, id_eq, List.flatMap_def, List.map_const', List.flatten_replicate_singleton] at hTicks
  have hPadded := concatenate_outputs_machine_computes hTicks
    (constant_word_machine_computes (wordBatch entries) [false, false])
  have hRead (n : ℕ) : (composePolyMachines dropHeadMachine headBitMachine).computes
      (List.replicate n true ++ [false, false]) [decide (2 ≤ n)] := by
    cases n with
    | zero =>
      exact compose_poly_machines_computes _ _ _ _ _
        (drop_head_machine_computes [false, false]) (head_bit_machine_computes false [])
    | succ n =>
      cases n with
      | zero =>
        exact compose_poly_machines_computes _ _ _ _ _
          (drop_head_machine_computes [true, false, false]) (head_bit_machine_computes false [false])
      | succ n =>
        exact compose_poly_machines_computes _ _ _ _ _
          (drop_head_machine_computes (true :: true :: (List.replicate n true ++ [false, false])))
          (head_bit_machine_computes true (List.replicate n true ++ [false, false]))
  have hDropped := compose_poly_machines_computes _ _ _ _ _ hPadded (hRead entries.length)
  exact hDropped

private noncomputable def rankBatchFirstPairMachine : PolyMachine :=
  let copy := mapWordMachine (fun b => [b]) (wordBatch [natWord 0, natWord 0])
  let second := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  composePolyMachines copy (pairOutputMachine keepFrameContextMachine second)

private theorem rank_batch_first_pair_machine_computes (entries : List Word) :
    rankBatchFirstPairMachine.computes (wordBatch entries)
      (slackContextWord (entries[0]?.getD (natWord 0)) (entries[1]?.getD (natWord 0))) := by
  let padded := wordBatch [natWord 0, natWord 0]
  have hCopy := map_word_machine_computes (fun b => [b]) padded (wordBatch entries)
  rw [List.flatMap_singleton'] at hCopy
  have hRead (fst snd : Word) (rest : List Word) :
      (pairOutputMachine keepFrameContextMachine (composePolyMachines takeFramePayloadMachine keepFrameContextMachine)).computes
        (wordBatch (fst :: snd :: rest)) (slackContextWord fst snd) := by
    have hTail (key : Word) (r : List Word) :
        wordBatch (key :: r) = slackContextWord key (wordBatch r) := by
      simp only [wordBatch, List.flatMap_cons, batchEntryWord, slackContextWord,
        List.append_assoc, List.cons_append]
    rw [hTail]
    have hNext := keep_frame_context_machine_computes snd (wordBatch rest)
    rw [← hTail] at hNext
    exact pair_output_machine_computes _ _ _ _ _
      (keep_frame_context_machine_computes fst (wordBatch (snd :: rest)))
      (compose_poly_machines_computes _ _ _ _ _
        (take_frame_payload_computes fst (wordBatch (snd :: rest))) hNext)
  have hPadded : wordBatch entries ++ padded = wordBatch (entries ++ [natWord 0, natWord 0]) := by
    simp only [padded, wordBatch, List.flatMap_append]
  rw [hPadded] at hCopy
  refine compose_poly_machines_computes _ _ _ _ _ hCopy ?_
  rcases entries with _ | ⟨fst, _ | ⟨snd, rest⟩⟩
  · exact hRead (natWord 0) (natWord 0) []
  · exact hRead fst (natWord 0) [natWord 0]
  · exact hRead fst snd (rest ++ [natWord 0, natWord 0])

private noncomputable def gadgetTerminalPairMachine : PolyMachine :=
  composePolyMachines gadgetActiveRanksMachine (pairOutputMachine rankBatchHasPairMachine rankBatchFirstPairMachine)

private theorem gadget_terminal_pair_machine_computes (G : Instance) (T : Finset G.GadgetVertex)
    (hT : 2 ≤ T.card) :
    ∃ s ∈ T, ∃ t ∈ T, s ≠ t ∧
      gadgetTerminalPairMachine.computes (pairCutBlockMaskWord G T)
        (slackContextWord [true] (pairCutTerminalRanksWord G s t)) := by
  let positions := gadgetTerminalPositions G T
  have hLen : positions.length = T.card := gadget_terminal_positions_length G T
  have hFirst : 0 < positions.length := by omega
  have hSecond : 1 < positions.length := by omega
  let i := positions[0]'hFirst
  let j := positions[1]'hSecond
  let order := pairCutVertices G
  let s := order[i.val]
  let t := order[j.val]
  have hPositions : positions.Nodup := (List.nodup_finRange _).filter _
  have hi : i ∈ positions := List.getElem_mem hFirst
  have hj : j ∈ positions := List.getElem_mem hSecond
  have hs := gadget_terminal_position_mem G T i hi
  have ht := gadget_terminal_position_mem G T j hj
  have hsi : order.idxOf s = i.val := (pair_cut_vertices_nodup G).idxOf_getElem i.val i.isLt
  have htj : order.idxOf t = j.val := (pair_cut_vertices_nodup G).idxOf_getElem j.val j.isLt
  have hne : s ≠ t := by
    intro h
    have hv : i.val = j.val := hsi.symm.trans ((congrArg order.idxOf h).trans htj)
    have hij : i = j := Fin.ext hv
    have hZero := hPositions.idxOf_getElem 0 hFirst
    have hOne := hPositions.idxOf_getElem 1 hSecond
    change positions.idxOf i = 0 at hZero
    change positions.idxOf j = 1 at hOne
    rw [hij, hOne] at hZero
    omega
  let ranks := positions.map fun i => natWord i.val
  have hBinaryLength : ranks.length = T.card := (List.length_map _).trans hLen
  have hTop := rank_batch_first_pair_machine_computes ranks
  have hRankWord : slackContextWord (ranks[0]?.getD (natWord 0)) (ranks[1]?.getD (natWord 0)) =
      pairCutTerminalRanksWord G s t := by
    unfold pairCutTerminalRanksWord
    rw [show (pairCutVertices G).idxOf s = i.val from hsi, show (pairCutVertices G).idxOf t = j.val from htj]
    simp only [ranks, List.getElem?_map, List.getElem?_eq_getElem hFirst, List.getElem?_eq_getElem hSecond,
      Option.map_some, Option.getD_some, i, j]
  rw [hRankWord] at hTop
  have hHas : 2 ≤ ranks.length := hBinaryLength.symm ▸ hT
  have hYes := rank_batch_has_pair_machine_computes ranks
  rw [decide_eq_true hHas] at hYes
  exact ⟨s, hs, t, ht, hne, compose_poly_machines_computes _ _ _ _ _
    (gadget_active_ranks_machine_computes G T) (pair_output_machine_computes _ _ _ _ _ hYes hTop)⟩

private theorem gadget_terminal_pair_machine_no_pair (G : Instance) (T : Finset G.GadgetVertex)
    (hT : T.card < 2) :
    gadgetTerminalPairMachine.computes (pairCutBlockMaskWord G T)
      (slackContextWord [false] (slackContextWord
        (((gadgetTerminalPositions G T).map fun i => natWord i.val)[0]?.getD (natWord 0))
        (((gadgetTerminalPositions G T).map fun i => natWord i.val)[1]?.getD (natWord 0)))) := by
  let ranks := (gadgetTerminalPositions G T).map fun i => natWord i.val
  have hLen : ranks.length = T.card := (List.length_map _).trans (gadget_terminal_positions_length G T)
  have hNo := rank_batch_has_pair_machine_computes ranks
  rw [hLen, decide_eq_false (not_le_of_gt hT)] at hNo
  exact compose_poly_machines_computes _ _ _ _ _ (gadget_active_ranks_machine_computes G T)
    (pair_output_machine_computes _ _ _ _ _ hNo (rank_batch_first_pair_machine_computes ranks))

end BoundedWeights.ExactLP
