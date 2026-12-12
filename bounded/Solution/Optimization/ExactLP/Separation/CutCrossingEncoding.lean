module

public import Solution.Optimization.ExactLP.Separation.PairCutPathEncoding
import all Solution.Optimization.ExactLP.Machines.Batch
import all Solution.Optimization.ExactLP.Machines.BinaryIndices
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Separation.PairCutPathEncoding
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Slack.InputParsing
import all Solution.Optimization.ExactLP.Slack.OperandLookup
import all Solution.Optimization.ExactLP.Slack.ResidualQueries
import all Solution.Optimization.ExactLP.Slack.SignedBinaryWordArithmetic

/-! # Reading the edges that cross a shore -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private noncomputable def finMaskMemberMachine : PolyMachine :=
  let index := composePolyMachines (concatenateOutputsMachine keepFrameContextMachine takeFramePayloadMachine)
    boundedNatToUnaryMachine
  let one := mapWordMachine (fun _ => []) (unaryNatWord 1)
  composePolyMachines (pairOutputMachine index (pairOutputMachine one takeFramePayloadMachine)) sliceCountedWordMachine

private theorem fin_mask_member_machine_computes {n : ℕ} (bits : Fin n → Bool) (v : Fin n) :
    finMaskMemberMachine.computes (slackContextWord (natWord v.val) (List.ofFn bits)) [bits v] := by
  let data := List.ofFn bits
  let before := data.take v.val
  let after := data.drop (v.val + 1)
  let input := slackContextWord (natWord v.val) data
  have hv : v.val < data.length := by simpa only [data, List.length_ofFn] using v.isLt
  have hRank := keep_frame_context_machine_computes (natWord v.val) data
  have hBits := take_frame_payload_computes (natWord v.val) data
  have hIndex := compose_poly_machines_computes _ _ _ _ _
    (concatenate_outputs_machine_computes hRank hBits) (bounded_nat_to_unary_machine_computes v.val data hv.le)
  have hLen : before.length = v.val := List.length_take_of_le hv.le
  have hData := List.take_append_drop v.val data
  rw [List.drop_eq_getElem_cons hv] at hData
  have hBit : data[v.val] = bits v := by simp only [data, List.getElem_ofFn, Fin.eta]
  rw [hBit] at hData
  change before ++ bits v :: after = data at hData
  have hSlice := slice_counted_word_machine_computes before [bits v] after
  simp only [hLen, List.length_cons, List.length_nil, Nat.zero_add, List.singleton_append] at hSlice
  rw [hData] at hSlice
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hIndex
      (pair_output_machine_computes _ _ _ _ _ (constant_word_machine_computes input (unaryNatWord 1)) hBits)) hSlice

private def shoreCrossingBit {n : ℕ} (U : Finset (Fin n)) (ends : Fin n × Fin n) : Bool :=
  decide (ends.1 ∈ U) ^^ decide (ends.2 ∈ U)

private theorem shore_crossing_bit_true {n : ℕ} (U : Finset (Fin n)) (ends : Fin n × Fin n) :
    shoreCrossingBit U ends = true ↔ crossesShore U ends := by
  by_cases ha : ends.1 ∈ U <;> by_cases hb : ends.2 ∈ U <;> simp [shoreCrossingBit, crossesShore, ha, hb]

private noncomputable def shoreCrossingMachine : PolyMachine :=
  let endpoints := keepFrameContextMachine
  let shore := takeFramePayloadMachine
  let a := composePolyMachines endpoints takeEncodedNatMachine
  let b := composePolyMachines endpoints encodedEdgeHeadMachine
  let left := composePolyMachines (pairOutputMachine a shore) finMaskMemberMachine
  let right := composePolyMachines (pairOutputMachine b shore) finMaskMemberMachine
  composePolyMachines (concatenateOutputsMachine left right) binarySignsXorMachine

private theorem shore_crossing_machine_computes (G : Instance) (U : Shore G) (a b : Fin G.n) :
    shoreCrossingMachine.computes (slackContextWord (encodeEdgeWord (a.val, b.val)) (shoreWord U))
      [shoreCrossingBit U (a, b)] := by
  let edge := encodeEdgeWord (a.val, b.val)
  let shore := shoreWord U
  have hEdge := keep_frame_context_machine_computes edge shore
  have hShore := take_frame_payload_computes edge shore
  have hA := compose_poly_machines_computes _ _ _ _ _ hEdge (take_encoded_nat_machine_computes a.val (natWord b.val))
  have hHead := encoded_edge_head_machine_computes a.val b.val []
  rw [List.append_nil] at hHead
  have hB := compose_poly_machines_computes _ _ _ _ _ hEdge hHead
  have hLeft := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hA hShore)
    (fin_mask_member_machine_computes (fun v => decide (v ∈ U)) a)
  have hRight := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hB hShore)
    (fin_mask_member_machine_computes (fun v => decide (v ∈ U)) b)
  exact compose_poly_machines_computes _ _ _ _ _ (concatenate_outputs_machine_computes hLeft hRight)
    (binary_signs_xor_machine_computes (decide (a ∈ U)) (decide (b ∈ U)))

private noncomputable def frameBatchWithContextMachine : PolyMachine :=
  let context := composePolyMachines keepFrameContextMachine
    (pairOutputMachine (mapWordMachine (fun b => [b]) []) (mapWordMachine (fun _ => []) []))
  composePolyMachines (pairOutputMachine context takeFramePayloadMachine) prefixBatchMachine

private theorem frame_batch_with_context_machine_computes (context : Word) (entries : List Word) :
    frameBatchWithContextMachine.computes (slackContextWord context (wordBatch entries))
      (wordBatch (entries.map (slackContextWord context))) := by
  let batch := wordBatch entries
  have hCopy : (mapWordMachine (fun b => [b]) []).computes context context := by
    simpa using map_word_machine_computes (fun b => [b]) [] context
  have hContext := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes context batch)
    (pair_output_machine_computes _ _ _ _ _ hCopy (constant_word_machine_computes context []))
  have hBatch := take_frame_payload_computes context batch
  have hPrefix := prefix_batch_machine_computes (slackContextWord context []) entries
  have hWord : entries.map (slackContextWord context [] ++ ·) = entries.map (slackContextWord context) := by
    apply List.map_congr_left
    intro w _
    simp only [slackContextWord, List.append_assoc, List.cons_append, List.nil_append]
  rw [hWord] at hPrefix
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hContext hBatch) hPrefix

private noncomputable def shoreListCrossingsMachine : PolyMachine :=
  composePolyMachines frameBatchWithContextMachine (batchMachine shoreCrossingMachine)

private theorem shore_list_crossings_machine_computes (G : Instance) (D : List (Shore G)) (a b : Fin G.n) :
    shoreListCrossingsMachine.computes (slackContextWord (encodeEdgeWord (a.val, b.val)) (wordBatch (D.map shoreWord)))
      (D.map fun U => shoreCrossingBit U (a, b)) := by
  let edge := encodeEdgeWord (a.val, b.val)
  have hPrepared := frame_batch_with_context_machine_computes edge (D.map (shoreWord (G := G)))
  simp only [List.map_map, Function.comp_def] at hPrepared
  have hBatch := batch_machine_on_entries shoreCrossingMachine D
    (fun U => slackContextWord edge (shoreWord U)) (fun U => [shoreCrossingBit U (a, b)])
    (fun U _ => shore_crossing_machine_computes G U a b)
  rw [← List.map_eq_flatMap] at hBatch
  exact compose_poly_machines_computes _ _ _ _ _ hPrepared hBatch

private noncomputable def shoreFreeCrossingEntryMachine : PolyMachine :=
  let rank := composePolyMachines keepFrameContextMachine countFlagsMachine
  let shared := takeFramePayloadMachine
  let graph := composePolyMachines shared keepFrameContextMachine
  let mask := composePolyMachines shared takeFramePayloadMachine
  let edge := composePolyMachines (concatenateOutputsMachine rank graph) graphEdgeLookupMachine
  composePolyMachines (pairOutputMachine edge mask) shoreCrossingMachine

private theorem shore_free_crossing_entry_machine_computes (G : Instance) (U : Shore G) (e : Fin G.f) :
    shoreFreeCrossingEntryMachine.computes (slackContextWord (unaryNatWord e.val) (slackContextWord (graphWord G) (shoreWord U)))
      [shoreCrossingBit U (G.free e)] := by
  let shared := slackContextWord (graphWord G) (shoreWord U)
  have hRank := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (unaryNatWord e.val) shared) (count_unary_nat_word_machine_computes e.val)
  have hPayload := take_frame_payload_computes (unaryNatWord e.val) shared
  have hGraph := compose_poly_machines_computes _ _ _ _ _ hPayload (keep_frame_context_machine_computes (graphWord G) (shoreWord U))
  have hMask := compose_poly_machines_computes _ _ _ _ _ hPayload (take_frame_payload_computes (graphWord G) (shoreWord U))
  have hEdge := compose_poly_machines_computes _ _ _ _ _ (concatenate_outputs_machine_computes hRank hGraph)
    (graph_edge_lookup_machine_computes G (.inl e))
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hEdge hMask)
    (shore_crossing_machine_computes G U (G.free e).1 (G.free e).2)

private noncomputable def shoreFreeCrossingsMachine : PolyMachine :=
  let dim := composePolyMachines keepFrameContextMachine graphUnaryDimensionsMachine
  let free := composePolyMachines (composePolyMachines dim takeFramePayloadMachine) keepFrameContextMachine
  composePolyMachines (pairOutputMachine free (mapWordMachine (fun b => [b]) []))
    (unaryIndexedBatchMachine shoreFreeCrossingEntryMachine)

private theorem shore_free_crossings_machine_computes (G : Instance) (U : Shore G) :
    shoreFreeCrossingsMachine.computes (slackContextWord (graphWord G) (shoreWord U))
      ((List.finRange G.f).map fun e => shoreCrossingBit U (G.free e)) := by
  let input := slackContextWord (graphWord G) (shoreWord U)
  have hGraph := keep_frame_context_machine_computes (graphWord G) (shoreWord U)
  have hDims := compose_poly_machines_computes _ _ _ _ _ hGraph (graph_unary_dimensions_machine_computes G)
  have hCounts := compose_poly_machines_computes _ _ _ _ _ hDims (take_frame_payload_computes (unaryNatWord G.n)
    (slackContextWord (unaryNatWord G.f) (unaryNatWord G.m)))
  have hF := compose_poly_machines_computes _ _ _ _ _ hCounts
    (keep_frame_context_machine_computes (unaryNatWord G.f) (unaryNatWord G.m))
  have hCopy : (mapWordMachine (fun b => [b]) []).computes input input := by
    simpa using map_word_machine_computes (fun b => [b]) [] input
  have hBatch := unary_indexed_batch_machine_computes shoreFreeCrossingEntryMachine G.f input
    (fun e => [shoreCrossingBit U (G.free e)]) (shore_free_crossing_entry_machine_computes G U)
  rw [← List.map_eq_flatMap] at hBatch
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hF hCopy) hBatch

end BoundedWeights.ExactLP
