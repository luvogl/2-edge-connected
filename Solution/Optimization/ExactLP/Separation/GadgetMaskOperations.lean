module

public import Solution.Optimization.ExactLP.Separation.GadgetTerminalMask
import all Solution.Optimization.ExactLP.Machines.Batch
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Separation.GadgetTerminalMask
import all Solution.Optimization.ExactLP.Separation.OddCuts
import all Solution.Optimization.ExactLP.Separation.PairCutContractionEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutLPHeader
import all Solution.Optimization.ExactLP.Separation.PairCutLPOrder
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Slack.ResidualQueries

/-! # Operations on the cut and terminal masks of the separation gadget -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private theorem pair_cut_mask_at_machine_computes (G : Instance) (Y : Finset G.GadgetVertex)
    (i : Fin (pairCutVertices G).length) :
    unaryWordBatchAtMachine.computes (slackContextWord (unaryNatWord i.val) (pairCutBlockMaskWord G Y))
      [decide ((pairCutVertices G)[i.val] ∈ Y)] := by
  have hi : i.val < (pairCutBlockEntries G Y).length := by
    simpa only [pairCutBlockEntries, List.length_map] using i.isLt
  simpa only [pairCutBlockEntries, List.getElem_map, pairCutBlockMaskWord] using
    unary_word_batch_at_machine_computes (pairCutBlockEntries G Y) i.val hi

private noncomputable def gadgetMaskBitsMachine : PolyMachine :=
  batchMachine (mapWordMachine (fun b => [b]) [])

private theorem gadget_mask_bits_machine_computes (G : Instance) (Y : Finset G.GadgetVertex) :
    gadgetMaskBitsMachine.computes (pairCutBlockMaskWord G Y)
      ((pairCutVertices G).map fun v => decide (v ∈ Y)) := by
  let entry := fun v : G.GadgetVertex => [decide (v ∈ Y)]
  have h v : (mapWordMachine (fun b => [b]) []).computes (entry v) (entry v) := by
    simpa using map_word_machine_computes (fun b => [b]) [] (entry v)
  exact (List.map_eq_flatMap.symm : (pairCutVertices G).flatMap entry = _ ) ▸
    batch_machine_on_entries (mapWordMachine (fun b => [b]) []) (pairCutVertices G) entry entry (fun v _ => h v)

private theorem gadget_mask_count (G : Instance) (Y : Finset G.GadgetVertex) :
    ((pairCutVertices G).map fun v => decide (v ∈ Y)).countP id = Y.card := by
  let test := fun v : G.GadgetVertex => decide (v ∈ Y)
  have hAll : (pairCutVertices G).toFinset = univ := by
    ext v
    simp only [List.mem_toFinset, mem_univ, iff_true]
    exact pair_cut_vertices_complete G v
  have hCount := List.toFinset_card_of_nodup ((pair_cut_vertices_nodup G).filter test)
  rw [List.toFinset_filter, hAll] at hCount
  rw [List.countP_map, Function.id_comp, List.countP_eq_length_filter]
  simpa only [test, decide_eq_true_eq, filter_mem_eq_inter, univ_inter] using hCount.symm

private noncomputable def gadgetMaskBinaryEntryMachine (diff : Bool) : PolyMachine :=
  let i := keepFrameContextMachine
  let masks := takeFramePayloadMachine
  let left := composePolyMachines (pairOutputMachine i (composePolyMachines masks keepFrameContextMachine))
    unaryWordBatchAtMachine
  let right := composePolyMachines (pairOutputMachine i (composePolyMachines masks takeFramePayloadMachine))
    unaryWordBatchAtMachine
  let accepted := if diff then composePolyMachines right (mapWordMachine (fun b => [!b]) []) else right
  let blank := mapWordMachine (fun _ => []) [false]
  let bit := composePolyMachines (pairOutputMachine left (pairOutputMachine accepted blank))
    selectFramedWordMachine
  composePolyMachines bit batchEntryMachine

private theorem gadget_mask_binary_entry_machine_computes (G : Instance) (Y Z : Finset G.GadgetVertex)
    (i : Fin (pairCutVertices G).length) (diff : Bool) :
    let v := (pairCutVertices G)[i.val]
    let masks := slackContextWord (pairCutBlockMaskWord G Y) (pairCutBlockMaskWord G Z)
    (gadgetMaskBinaryEntryMachine diff).computes (slackContextWord (unaryNatWord i.val) masks)
      (batchEntryWord [decide (v ∈ (if diff then Y \ Z else Y ∩ Z))]) := by
  let v := (pairCutVertices G)[i.val]
  let masks := slackContextWord (pairCutBlockMaskWord G Y) (pairCutBlockMaskWord G Z)
  let input := slackContextWord (unaryNatWord i.val) masks
  let a := decide (v ∈ Y)
  let b := decide (v ∈ Z)
  have hIdx := keep_frame_context_machine_computes (unaryNatWord i.val) masks
  have hMasks := take_frame_payload_computes (unaryNatWord i.val) masks
  let left := composePolyMachines
    (pairOutputMachine keepFrameContextMachine (composePolyMachines takeFramePayloadMachine keepFrameContextMachine))
    unaryWordBatchAtMachine
  have hLeft : left.computes input [a] := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hIdx (compose_poly_machines_computes _ _ _ _ _ hMasks
      (keep_frame_context_machine_computes (pairCutBlockMaskWord G Y) (pairCutBlockMaskWord G Z))))
    (pair_cut_mask_at_machine_computes G Y i)
  have hRight := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hIdx (compose_poly_machines_computes _ _ _ _ _ hMasks
      (take_frame_payload_computes (pairCutBlockMaskWord G Y) (pairCutBlockMaskWord G Z))))
    (pair_cut_mask_at_machine_computes G Z i)
  have finish {right : PolyMachine} (bit : Bool) (W : Finset G.GadgetVertex)
      (hRightBit : right.computes input [bit]) (hBit : (if a then [bit] else [false]) = [decide (v ∈ W)]) :
      (composePolyMachines (composePolyMachines
        (pairOutputMachine left (pairOutputMachine right (mapWordMachine (fun _ => []) [false])))
        selectFramedWordMachine) batchEntryMachine).computes input (batchEntryWord [decide (v ∈ W)]) := by
    have hSelect := compose_poly_machines_computes _ _ _ _ _
      (pair_output_machine_computes _ _ _ _ _ hLeft
        (pair_output_machine_computes _ _ _ _ _ hRightBit (constant_word_machine_computes input [false])))
      (select_framed_word_machine_computes a [bit] [false])
    rw [hBit] at hSelect
    exact compose_poly_machines_computes _ _ _ _ _ hSelect (batch_entry_machine_computes [decide (v ∈ W)])
  cases diff
  · exact finish b (Y ∩ Z) hRight (by by_cases hv : v ∈ Y <;> simp [a, b, hv])
  · have hNot : (mapWordMachine (fun bit => [!bit]) []).computes [b] [!b] := by
      simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using
        map_word_machine_computes (fun bit => [!bit]) [] [b]
    exact finish (!b) (Y \ Z) (compose_poly_machines_computes _ _ _ _ _ hRight hNot)
      (by by_cases hv : v ∈ Y <;> by_cases hz : v ∈ Z <;> simp [a, b, hv, hz])

private noncomputable def gadgetMaskBinaryMachine (diff : Bool) : PolyMachine :=
  let width := composePolyMachines keepFrameContextMachine pairCutBlockCountMachine
  composePolyMachines (pairOutputMachine width (mapWordMachine (fun b => [b]) []))
    (unaryIndexedBatchMachine (gadgetMaskBinaryEntryMachine diff))

private theorem gadget_mask_binary_machine_computes (G : Instance) (Y Z : Finset G.GadgetVertex)
    (diff : Bool) :
    (gadgetMaskBinaryMachine diff).computes (slackContextWord (pairCutBlockMaskWord G Y) (pairCutBlockMaskWord G Z))
      (pairCutBlockMaskWord G (if diff then Y \ Z else Y ∩ Z)) := by
  let vertices := pairCutVertices G
  let masks := slackContextWord (pairCutBlockMaskWord G Y) (pairCutBlockMaskWord G Z)
  let W := if diff then Y \ Z else Y ∩ Z
  have hY := keep_frame_context_machine_computes (pairCutBlockMaskWord G Y) (pairCutBlockMaskWord G Z)
  have hCount := batch_machine_on_entries (mapWordMachine (fun _ => []) [true]) vertices
    (fun v => [decide (v ∈ Y)]) (fun _ => [true])
    (fun v _ => constant_word_machine_computes [decide (v ∈ Y)] [true])
  have hConst : vertices.flatMap (fun _ => [true]) = unaryNatWord vertices.length := by
    simp only [List.flatMap_def, List.map_const', List.flatten_replicate_singleton, unaryNatWord]
  rw [hConst] at hCount
  have hWidth := compose_poly_machines_computes _ _ _ _ _ hY hCount
  have hCopy : (mapWordMachine (fun b => [b]) []).computes masks masks := by
    simpa using map_word_machine_computes (fun b => [b]) [] masks
  have hOut := unary_indexed_batch_machine_computes (gadgetMaskBinaryEntryMachine diff)
    vertices.length masks (fun i => batchEntryWord [decide (vertices[i.val] ∈ W)])
    (gadget_mask_binary_entry_machine_computes G Y Z · diff)
  have hWord := flat_map_fin_range_get_elem vertices (fun v => batchEntryWord [decide (v ∈ W)])
  rw [hWord] at hOut
  have hEncoded : pairCutBlockMaskWord G W =
      vertices.flatMap (fun v => batchEntryWord [decide (v ∈ W)]) := by
    simp only [pairCutBlockMaskWord, pairCutBlockEntries, wordBatch, List.flatMap_map, vertices]
  rw [← hEncoded] at hOut
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hWidth hCopy) hOut

private noncomputable def gadgetMaskIntersectionParityMachine : PolyMachine :=
  composePolyMachines (composePolyMachines (gadgetMaskBinaryMachine false) gadgetMaskBitsMachine)
    countParityMachine

private theorem gadget_mask_intersection_parity_machine_computes (G : Instance) (T Y : Finset G.GadgetVertex) :
    gadgetMaskIntersectionParityMachine.computes
      (slackContextWord (pairCutBlockMaskWord G T) (pairCutBlockMaskWord G Y)) [decide (oddCut T Y)] := by
  have hCount := count_parity_machine_computes ((pairCutVertices G).map fun v => decide (v ∈ T ∩ Y))
  rw [gadget_mask_count] at hCount
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (gadget_mask_binary_machine_computes G T Y false)
      (gadget_mask_bits_machine_computes G (T ∩ Y))) hCount

private noncomputable def gadgetMaskComplementMachine : PolyMachine :=
  batchMachine (composePolyMachines (mapWordMachine (fun b => [!b]) []) batchEntryMachine)

private theorem gadget_mask_complement_machine_computes (G : Instance) (Y : Finset G.GadgetVertex) :
    gadgetMaskComplementMachine.computes (pairCutBlockMaskWord G Y) (pairCutBlockMaskWord G (cutComplement Y)) := by
  have hEntry (v : G.GadgetVertex) :
      (composePolyMachines (mapWordMachine (fun b => [!b]) []) batchEntryMachine).computes
        [decide (v ∈ Y)] (batchEntryWord [decide (v ∈ cutComplement Y)]) := by
    have hNot := map_word_machine_computes (fun b => [!b]) [] [decide (v ∈ Y)]
    have hBit : (!decide (v ∈ Y)) = decide (v ∈ cutComplement Y) := by
      by_cases hv : v ∈ Y <;> simp [mem_cutComplement, hv]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hBit] at hNot
    exact compose_poly_machines_computes _ _ _ _ _ hNot
      (batch_entry_machine_computes [decide (v ∈ cutComplement Y)])
  have h := batch_machine_on_entries _ (pairCutVertices G)
    (fun v => [decide (v ∈ Y)])
    (fun v => batchEntryWord [decide (v ∈ cutComplement Y)]) (fun v _ => hEntry v)
  simpa only [gadgetMaskComplementMachine, pairCutBlockMaskWord, pairCutBlockEntries, wordBatch,
    List.flatMap_map] using h

end BoundedWeights.ExactLP
