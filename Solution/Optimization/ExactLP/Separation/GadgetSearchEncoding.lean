module

public import Solution.Optimization.ExactLP.Separation.GadgetTerminalSelection
public import Solution.Optimization.ExactLP.Separation.OddCutWorklist
import all Solution.Optimization.ExactLP.Machines.Batch
import all Solution.Optimization.ExactLP.Machines.BinaryIndices
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Separation.GadgetMaskOperations
import all Solution.Optimization.ExactLP.Separation.OddCutWorklist
import all Solution.Optimization.ExactLP.Separation.PairCutContractionEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutLPHeader
import all Solution.Optimization.ExactLP.Separation.PairCutLPOrder
import all Solution.Optimization.ExactLP.Separation.PairCutTerminalEncoding
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Slack.ResidualQueries
import all Solution.Optimization.ExactLP.Slack.ShorePruning
import all Solution.Optimization.ExactLP.WordEncoding

/-! # Encoding pending searches and their contractions -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private def gadgetBlockListWord (G : Instance) (blocks : List (Finset G.GadgetVertex)) : Word :=
  wordBatch (blocks.map (pairCutBlockMaskWord G))

private def gadgetOddCutTaskWord (G : Instance) (task : OddCutTask G.GadgetVertex) : Word :=
  slackContextWord (pairCutBlockMaskWord G task.terminals) (gadgetBlockListWord G task.blocks)

private def gadgetOddCutDecisionWord (G : Instance) : OddCutDecision G.GadgetVertex → Word
  | .inl Y => true :: pairCutBlockMaskWord G Y
  | .inr tasks => false :: wordBatch (tasks.map (gadgetOddCutTaskWord G))

private theorem word_batch_cons_eq_context (w : Word) (rest : List Word) :
    wordBatch (w :: rest) = slackContextWord w (wordBatch rest) := by
  simp only [wordBatch, List.flatMap_cons, batchEntryWord, slackContextWord, List.append_assoc, List.cons_append]

private theorem pair_cut_block_mask_count_machine_computes (G : Instance) (Y : Finset G.GadgetVertex) :
    pairCutBlockCountMachine.computes (pairCutBlockMaskWord G Y) (unaryNatWord (pairCutVertices G).length) := by
  let vs := pairCutVertices G
  have hCount := batch_machine_on_entries (mapWordMachine (fun _ => []) [true]) vs
    (fun v => [decide (v ∈ Y)]) (fun _ => [true])
    (fun v _ => constant_word_machine_computes [decide (v ∈ Y)] [true])
  have hTicks : vs.flatMap (fun _ => [true]) = unaryNatWord vs.length := by
    simp only [List.flatMap_def, List.map_const', List.flatten_replicate_singleton, unaryNatWord]
  rw [hTicks] at hCount
  exact hCount

private noncomputable def gadgetOddCutContractMachine : PolyMachine :=
  let block := keepFrameContextMachine
  let task := takeFramePayloadMachine
  let oldT := composePolyMachines task keepFrameContextMachine
  let newT := composePolyMachines (pairOutputMachine oldT block) (gadgetMaskBinaryMachine true)
  let blocks := composePolyMachines task takeFramePayloadMachine
  let newBlocks := concatenateOutputsMachine (composePolyMachines block batchEntryMachine) blocks
  pairOutputMachine newT newBlocks

private theorem gadget_odd_cut_contract_machine_computes (G : Instance) (task : OddCutTask G.GadgetVertex)
    (B : Finset G.GadgetVertex) :
    gadgetOddCutContractMachine.computes (slackContextWord (pairCutBlockMaskWord G B) (gadgetOddCutTaskWord G task))
      (gadgetOddCutTaskWord G (task.contract B)) := by
  let block := pairCutBlockMaskWord G B
  let terminals := pairCutBlockMaskWord G task.terminals
  let blocks := gadgetBlockListWord G task.blocks
  have hBlock := keep_frame_context_machine_computes block (gadgetOddCutTaskWord G task)
  have hTask := take_frame_payload_computes block (gadgetOddCutTaskWord G task)
  have hOld := compose_poly_machines_computes _ _ _ _ _ hTask (keep_frame_context_machine_computes terminals blocks)
  have hNew := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hOld hBlock)
    (gadget_mask_binary_machine_computes G task.terminals B true)
  have hBlocks := compose_poly_machines_computes _ _ _ _ _ hTask (take_frame_payload_computes terminals blocks)
  have hNewBlocks := concatenate_outputs_machine_computes
    (compose_poly_machines_computes _ _ _ _ _ hBlock (batch_entry_machine_computes block)) hBlocks
  exact pair_output_machine_computes _ _ _ _ _ hNew hNewBlocks

private noncomputable def gadgetRankPairEntryMachine : PolyMachine :=
  let rank := composePolyMachines keepFrameContextMachine countFlagsMachine
  let ends := takeFramePayloadMachine
  let first := composePolyMachines (pairOutputMachine rank (composePolyMachines ends keepFrameContextMachine))
    natEqualityMachine
  let second := composePolyMachines (pairOutputMachine rank (composePolyMachines ends takeFramePayloadMachine))
    natEqualityMachine
  let yes := mapWordMachine (fun _ => []) [true]
  let bit := composePolyMachines (pairOutputMachine first (pairOutputMachine yes second)) selectFramedWordMachine
  composePolyMachines bit batchEntryMachine

private theorem gadget_rank_pair_entry_machine_computes (G : Instance) (s t : G.GadgetVertex)
    (i : Fin (pairCutVertices G).length) :
    gadgetRankPairEntryMachine.computes (slackContextWord (unaryNatWord i.val) (pairCutTerminalRanksWord G s t))
      (batchEntryWord [decide ((pairCutVertices G)[i.val] ∈ ({s, t} : Finset G.GadgetVertex))]) := by
  let vs := pairCutVertices G
  let u := vs[i.val]
  let a := vs.idxOf s
  let b := vs.idxOf t
  let ends := pairCutTerminalRanksWord G s t
  let input := slackContextWord (unaryNatWord i.val) ends
  have hR := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (unaryNatWord i.val) ends) (count_unary_nat_word_machine_computes i.val)
  have hEnds := take_frame_payload_computes (unaryNatWord i.val) ends
  have hA := compose_poly_machines_computes _ _ _ _ _ hEnds
    (keep_frame_context_machine_computes (natWord a) (natWord b))
  have hB := compose_poly_machines_computes _ _ _ _ _ hEnds
    (take_frame_payload_computes (natWord a) (natWord b))
  have hFirst := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hR hA) (nat_equality_machine_computes i.val a)
  have hSecond := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hR hB) (nat_equality_machine_computes i.val b)
  have hBit := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hFirst
      (pair_output_machine_computes _ _ _ _ _ (constant_word_machine_computes input [true]) hSecond))
    (select_framed_word_machine_computes (decide (i.val = a)) [true] [decide (i.val = b)])
  have hIdx (v : G.GadgetVertex) : i.val = vs.idxOf v ↔ u = v := by
    have hU : vs.idxOf u = i.val := (pair_cut_vertices_nodup G).idxOf_getElem i.val i.isLt
    have hv : v ∈ vs := pair_cut_vertices_complete G v
    constructor
    · intro h
      have hLt : vs.idxOf v < vs.length := List.idxOf_lt_length_iff.mpr hv
      have hGet := List.getElem_idxOf hLt
      let j : Fin vs.length := ⟨vs.idxOf v, hLt⟩
      have he : i = j := Fin.ext h
      exact (congrArg (fun (k : Fin vs.length) => vs[k.val]) he).trans hGet
    · intro h
      exact hU.symm.trans (congrArg vs.idxOf h)
  have hWord : (if decide (i.val = a) then [true] else [decide (i.val = b)]) =
      [decide (u ∈ ({s, t} : Finset G.GadgetVertex))] := by
    have ha : i.val = a ↔ u = s := hIdx s
    have hb : i.val = b ↔ u = t := hIdx t
    by_cases hs : u = s <;> by_cases ht : u = t <;> simp [ha, hb, hs, ht]
  rw [hWord] at hBit
  exact compose_poly_machines_computes _ _ _ _ _ hBit (batch_entry_machine_computes _)

private theorem gadget_rank_pair_mask_machine_computes (G : Instance) (s t : G.GadgetVertex) :
    (unaryIndexedBatchMachine gadgetRankPairEntryMachine).computes
      (slackContextWord (unaryNatWord (pairCutVertices G).length) (pairCutTerminalRanksWord G s t))
      (pairCutBlockMaskWord G {s, t}) := by
  let vs := pairCutVertices G
  let piece := fun v : G.GadgetVertex => batchEntryWord [decide (v ∈ ({s, t} : Finset G.GadgetVertex))]
  have hRun := unary_indexed_batch_machine_computes gadgetRankPairEntryMachine vs.length
    (pairCutTerminalRanksWord G s t) (fun i => piece vs[i.val]) (gadget_rank_pair_entry_machine_computes G s t)
  rw [flat_map_fin_range_get_elem vs piece] at hRun
  simpa only [pairCutBlockMaskWord, pairCutBlockEntries, wordBatch, List.flatMap_map, vs, piece] using hRun

/-- Execute a framed input only when its flag is true. -/
private noncomputable def guardedPayloadMachine (m : PolyMachine) : PolyMachine :=
  let entry := composePolyMachines takeFramePayloadMachine batchEntryMachine
  let jobs := composePolyMachines (concatenateOutputsMachine keepFrameContextMachine entry) guardWordMachine
  composePolyMachines jobs (batchMachine m)

private theorem guarded_payload_machine_computes (m : PolyMachine) (flag : Bool) (input output : Word)
    (h : flag = true → m.computes input output) :
    (guardedPayloadMachine m).computes (slackContextWord [flag] input) (if flag then output else []) := by
  have hBatch := compose_poly_machines_computes _ _ _ _ _
    (concatenate_outputs_machine_computes (keep_frame_context_machine_computes [flag] input)
      (compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes [flag] input)
        (batch_entry_machine_computes input)))
    (guard_word_machine_computes flag (batchEntryWord input))
  cases flag
  · exact compose_poly_machines_computes _ _ _ _ _ hBatch
      (batch_machine_on_entries m ([] : List Word) id id (fun r hr => (List.not_mem_nil hr).elim))
  · have hRun := batch_machine_on_entries m [input] id (fun _ => output)
      (fun r hr => (List.mem_singleton.mp hr) ▸ h rfl)
    simp only [wordBatch, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, id_eq] at hRun
    exact compose_poly_machines_computes _ _ _ _ _ hBatch hRun

private noncomputable def branchPayloadMachine (yes no : PolyMachine) : PolyMachine :=
  let reverse := pairOutputMachine (composePolyMachines keepFrameContextMachine
    (mapWordMachine (fun bit => [!bit]) [])) takeFramePayloadMachine
  concatenateOutputsMachine (guardedPayloadMachine yes)
    (composePolyMachines reverse (guardedPayloadMachine no))

private theorem branch_payload_machine_computes (yes no : PolyMachine) (flag : Bool) (input output : Word)
    (h : (if flag then yes else no).computes input output) :
    (branchPayloadMachine yes no).computes (slackContextWord [flag] input) output := by
  have hFlip : (mapWordMachine (fun bit => [!bit]) []).computes [flag] [!flag] := by
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using
      map_word_machine_computes (fun bit => [!bit]) [] [flag]
  have hReverse := pair_output_machine_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes [flag] input) hFlip)
    (take_frame_payload_computes [flag] input)
  have hYes := guarded_payload_machine_computes yes flag input output (fun he => by simpa only [he, ite_true] using h)
  have hNo := guarded_payload_machine_computes no (!flag) input output (fun he => by
    have hf : flag = false := by cases flag <;> simp_all
    simpa only [hf, Bool.false_eq_true, ite_false] using h)
  have hRun := concatenate_outputs_machine_computes hYes (compose_poly_machines_computes _ _ _ _ _ hReverse hNo)
  cases flag <;> simpa only [branchPayloadMachine, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_false, ite_true, List.nil_append, List.append_nil] using hRun

end BoundedWeights.ExactLP
