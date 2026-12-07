module

public import Solution.Optimization.ExactLP.Separation.PairCutPathEncoding
import all Solution.Optimization.ExactLP.Machines.BinaryArithmetic
import all Solution.Optimization.ExactLP.Machines.BinaryIndices
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Separation.PairCutContractionEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutLPOrder
import all Solution.Optimization.ExactLP.Separation.PairCutPathEncoding
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Slack.InputParsing
import all Solution.Optimization.ExactLP.Slack.OperandLookup
import all Solution.Optimization.ExactLP.Slack.ResidualQueries

/-! # Computing the odd-degree terminals of the separation gadget -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private noncomputable def countParityMachine : PolyMachine :=
  let digits := composePolyMachines countFlagsMachine keepFrameContextMachine
  let padded := composePolyMachines digits (mapWordMachine (fun b => [b]) [false])
  composePolyMachines padded headBitMachine

private theorem count_parity_machine_computes (w : Word) :
    countParityMachine.computes w [decide (w.countP id % 2 = 1)] := by
  let n := w.countP id
  let digits := Computability.encodeNat n
  have hDecode := keep_frame_context_machine_computes digits []
  rw [← nat_word_append_context, List.append_nil] at hDecode
  have hDigits := compose_poly_machines_computes _ _ _ _ _ (count_flags_machine_computes w) hDecode
  have hPad := map_word_machine_computes (fun b => [b]) [false] digits
  rw [List.flatMap_singleton'] at hPad
  have hValue := binary_word_value_encode n
  have hBit : headBitMachine.computes (digits ++ [false]) [decide (n % 2 = 1)] := by
    cases hDigitsEq : digits with
    | nil =>
      change binaryWordValue digits = n at hValue
      rw [hDigitsEq] at hValue
      have hZero : n = 0 := hValue.symm
      simpa only [hZero, Nat.zero_mod, Nat.zero_ne_one, decide_false, List.nil_append] using
        head_bit_machine_computes false []
    | cons b tail =>
      change binaryWordValue digits = n at hValue
      rw [hDigitsEq, binary_word_value_cons] at hValue
      have hParity : decide (n % 2 = 1) = b := by
        cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] at hValue <;> simp <;> omega
      rw [hParity]
      exact head_bit_machine_computes b (tail ++ [false])
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hDigits hPad) hBit

private def terminalEndInputWord (G : Instance) (v : Fin G.n) (i : ℕ) : Word :=
  slackContextWord (unaryNatWord i) (slackContextWord (natWord v.val) (pairCutPathGraphFieldsWord G))

private noncomputable def terminalEndMatchMachine (paid second : Bool) : PolyMachine :=
  let index := keepFrameContextMachine
  let vertex := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let fields := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let edge := if paid then composePolyMachines (pairOutputMachine index fields) pathEntryEdgeMachine else
    composePolyMachines (concatenateOutputsMachine (composePolyMachines index countFlagsMachine)
      (composePolyMachines fields keepFrameContextMachine)) graphEdgeLookupMachine
  let endpoint := composePolyMachines edge (if second then encodedEdgeHeadMachine else takeEncodedNatMachine)
  composePolyMachines (pairOutputMachine endpoint vertex) natEqualityMachine

private theorem terminal_end_match_machine_computes (G : Instance) (v : Fin G.n)
    (e : Edge G) (second : Bool) :
    let (paid, i) := (match e with | .inl f => (false, f.val) | .inr j => (true, j.val))
    (terminalEndMatchMachine paid second).computes (terminalEndInputWord G v i)
      [decide ((if second then (G.ends e).2 else (G.ends e).1) = v)] := by
  let address : Bool × ℕ := match e with | .inl f => (false, f.val) | .inr j => (true, j.val)
  change (terminalEndMatchMachine address.1 second).computes (terminalEndInputWord G v address.2) _
  let fields := pairCutPathGraphFieldsWord G
  let shared := slackContextWord (natWord v.val) fields
  have hIndex := keep_frame_context_machine_computes (unaryNatWord address.2) shared
  have hShared := take_frame_payload_computes (unaryNatWord address.2) shared
  have hVertex := compose_poly_machines_computes _ _ _ _ _ hShared
    (keep_frame_context_machine_computes (natWord v.val) fields)
  have hFields := compose_poly_machines_computes _ _ _ _ _ hShared
    (take_frame_payload_computes (natWord v.val) fields)
  let begin := (G.ends e).1.val
  let finish := (G.ends e).2.val
  have hEdge : (if address.1 then
      composePolyMachines (pairOutputMachine keepFrameContextMachine
        (composePolyMachines takeFramePayloadMachine takeFramePayloadMachine)) pathEntryEdgeMachine
      else composePolyMachines (concatenateOutputsMachine
        (composePolyMachines keepFrameContextMachine countFlagsMachine)
        (composePolyMachines (composePolyMachines takeFramePayloadMachine takeFramePayloadMachine)
          keepFrameContextMachine)) graphEdgeLookupMachine).computes
        (terminalEndInputWord G v address.2) (encodeEdgeWord (begin, finish)) := by
    cases e with
    | inl f =>
      have hAddr := compose_poly_machines_computes _ _ _ _ _ hIndex (count_unary_nat_word_machine_computes f.val)
      have hGraph := compose_poly_machines_computes _ _ _ _ _ hFields
        (keep_frame_context_machine_computes (graphWord G) (slackUnaryDimensionsWord G.n G.f G.m))
      exact compose_poly_machines_computes _ _ _ _ _ (concatenate_outputs_machine_computes hAddr hGraph)
        (graph_edge_lookup_machine_computes G (.inl f))
    | inr j =>
      exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hIndex hFields)
        (path_entry_edge_machine_computes G j)
  let endpoint := if second then (G.ends e).2 else (G.ends e).1
  have hTake : (if second then encodedEdgeHeadMachine else takeEncodedNatMachine).computes
      (encodeEdgeWord (begin, finish)) (natWord endpoint.val) := by
    cases second
    · exact take_encoded_nat_machine_computes begin (natWord finish)
    · change encodedEdgeHeadMachine.computes (encodeEdgeWord (begin, finish)) (natWord finish)
      simpa only [List.append_nil] using encoded_edge_head_machine_computes begin finish []
  have hEndpoint := compose_poly_machines_computes _ _ _ _ _ hEdge hTake
  have hTest := nat_equality_machine_computes endpoint.val v.val
  have hEq : decide (endpoint.val = v.val) = decide (endpoint = v) :=
    Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, Fin.val_inj])
  rw [hEq] at hTest
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hEndpoint hVertex) hTest

private theorem count_finite_flags {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    ((List.finRange n).map fun a => decide (p a)).countP id = ((univ : Finset (Fin n)).filter p).card := by
  let test := fun v : Fin n => decide (p v)
  have hList := List.toFinset_card_of_nodup ((List.nodup_finRange n).filter test)
  rw [List.toFinset_filter, List.toFinset_finRange] at hList
  rw [List.countP_map, Function.id_comp, List.countP_eq_length_filter]
  simpa only [test, decide_eq_true_eq] using hList.symm

private noncomputable def originalTerminalBitMachine : PolyMachine :=
  let dims := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let edgeCounts := composePolyMachines dims takeFramePayloadMachine
  let free := composePolyMachines edgeCounts keepFrameContextMachine
  let paid := composePolyMachines edgeCounts takeFramePayloadMachine
  let copy := mapWordMachine (fun b => [b]) []
  let starts := composePolyMachines (pairOutputMachine free copy)
    (unaryIndexedBatchMachine (terminalEndMatchMachine false false))
  let ends := composePolyMachines (pairOutputMachine free copy)
    (unaryIndexedBatchMachine (terminalEndMatchMachine false true))
  let links := composePolyMachines (pairOutputMachine paid copy)
    (unaryIndexedBatchMachine (terminalEndMatchMachine true false))
  let flags := concatenateOutputsMachine starts (concatenateOutputsMachine ends links)
  composePolyMachines (composePolyMachines flags countParityMachine) batchEntryMachine

private theorem original_terminal_bit_machine_computes (G : Instance) (v : Fin G.n) :
    originalTerminalBitMachine.computes (slackContextWord (natWord v.val) (pairCutPathGraphFieldsWord G))
      (batchEntryWord [decide (Sum.inl v ∈ G.parityTerminals)]) := by
  let fields := pairCutPathGraphFieldsWord G
  let dims := slackUnaryDimensionsWord G.n G.f G.m
  let counts := slackContextWord (unaryNatWord G.f) (unaryNatWord G.m)
  let input := slackContextWord (natWord v.val) fields
  have hFields := take_frame_payload_computes (natWord v.val) fields
  have hDims := compose_poly_machines_computes _ _ _ _ _ hFields (take_frame_payload_computes (graphWord G) dims)
  have hCounts := compose_poly_machines_computes _ _ _ _ _ hDims (take_frame_payload_computes (unaryNatWord G.n) counts)
  have hFree := compose_poly_machines_computes _ _ _ _ _ hCounts
    (keep_frame_context_machine_computes (unaryNatWord G.f) (unaryNatWord G.m))
  have hPaid := compose_poly_machines_computes _ _ _ _ _ hCounts
    (take_frame_payload_computes (unaryNatWord G.f) (unaryNatWord G.m))
  have hCopy : (mapWordMachine (fun b => [b]) []).computes input input := by
    simpa using map_word_machine_computes (fun b => [b]) [] input
  let start := fun e : Fin G.f => (G.free e).1 = v
  let finish := fun e : Fin G.f => (G.free e).2 = v
  let link := fun e : Fin G.m => (G.link e).1 = v
  have hStart := unary_indexed_batch_machine_computes (terminalEndMatchMachine false false) G.f input
    (fun e => [decide (start e)]) (fun e => terminal_end_match_machine_computes G v (.inl e) false)
  have hFinish := unary_indexed_batch_machine_computes (terminalEndMatchMachine false true) G.f input
    (fun e => [decide (finish e)]) (fun e => terminal_end_match_machine_computes G v (.inl e) true)
  have hLink := unary_indexed_batch_machine_computes (terminalEndMatchMachine true false) G.m input
    (fun e => [decide (link e)]) (fun e => terminal_end_match_machine_computes G v (.inr e) false)
  simp only [← List.map_eq_flatMap] at hStart hFinish hLink
  have hFlags := concatenate_outputs_machine_computes
    (compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hFree hCopy) hStart)
    (concatenate_outputs_machine_computes
      (compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hFree hCopy) hFinish)
      (compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hPaid hCopy) hLink))
  let flags := (List.finRange G.f).map (fun e => decide (start e)) ++
    ((List.finRange G.f).map (fun e => decide (finish e)) ++ (List.finRange G.m).map (fun e => decide (link e)))
  have hDegree : flags.countP id = G.terminalDegree (.inl v) := by
    simp only [flags, List.countP_append, count_finite_flags, start, finish, link, Instance.terminalDegree,
      Nat.add_assoc]
  have hParity := count_parity_machine_computes flags
  rw [hDegree] at hParity
  have hMember : (Sum.inl v ∈ G.parityTerminals) ↔ G.terminalDegree (.inl v) % 2 = 1 := by
    simp only [Instance.parityTerminals, mem_filter, mem_univ, true_and]
  have hBit : decide (G.terminalDegree (.inl v) % 2 = 1) = decide (Sum.inl v ∈ G.parityTerminals) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using hMember.symm
  rw [hBit] at hParity
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hFlags hParity)
    (batch_entry_machine_computes [decide (Sum.inl v ∈ G.parityTerminals)])

private noncomputable def originalTerminalEntryMachine : PolyMachine :=
  let rank := composePolyMachines keepFrameContextMachine countFlagsMachine
  composePolyMachines (pairOutputMachine rank takeFramePayloadMachine) originalTerminalBitMachine

private noncomputable def gadgetTerminalMaskMachine : PolyMachine :=
  let dims := graphUnaryDimensionsMachine
  let fields := pairOutputMachine (mapWordMachine (fun b => [b]) []) dims
  let count := composePolyMachines dims keepFrameContextMachine
  let originals := composePolyMachines (pairOutputMachine count fields)
    (unaryIndexedBatchMachine originalTerminalEntryMachine)
  let paid := composePolyMachines (composePolyMachines dims takeFramePayloadMachine) takeFramePayloadMachine
  let privateVertices := composePolyMachines paid (mapWordMachine (fun _ => batchEntryWord [true]) [])
  concatenateOutputsMachine originals privateVertices

private theorem gadget_terminal_mask_machine_computes (G : Instance) :
    gadgetTerminalMaskMachine.computes (graphWord G) (pairCutBlockMaskWord G G.parityTerminals) := by
  let dims := slackUnaryDimensionsWord G.n G.f G.m
  let fields := pairCutPathGraphFieldsWord G
  have hDims := graph_unary_dimensions_machine_computes G
  have hGraph : (mapWordMachine (fun b => [b]) []).computes (graphWord G) (graphWord G) := by
    simpa using map_word_machine_computes (fun b => [b]) [] (graphWord G)
  have hFields := pair_output_machine_computes _ _ _ _ _ hGraph hDims
  have hCounts := take_frame_payload_computes (unaryNatWord G.n)
    (slackContextWord (unaryNatWord G.f) (unaryNatWord G.m))
  have hN := compose_poly_machines_computes _ _ _ _ _ hDims
    (keep_frame_context_machine_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord G.f) (unaryNatWord G.m)))
  have hM := compose_poly_machines_computes _ _ _ _ _ (compose_poly_machines_computes _ _ _ _ _ hDims hCounts)
    (take_frame_payload_computes (unaryNatWord G.f) (unaryNatWord G.m))
  have hOriginals := unary_indexed_batch_machine_computes originalTerminalEntryMachine G.n fields
    (fun v => batchEntryWord [decide (Sum.inl v ∈ G.parityTerminals)]) (fun v => by
      have hRank := compose_poly_machines_computes _ _ _ _ _
        (keep_frame_context_machine_computes (unaryNatWord v.val) fields)
        (count_unary_nat_word_machine_computes v.val)
      exact compose_poly_machines_computes _ _ _ _ _
        (pair_output_machine_computes _ _ _ _ _ hRank (take_frame_payload_computes (unaryNatWord v.val) fields))
        (original_terminal_bit_machine_computes G v))
  have hPrivate := map_word_machine_computes (fun _ => batchEntryWord [true]) [] (unaryNatWord G.m)
  have hPrivateWord :
      (unaryNatWord G.m).flatMap (fun _ => batchEntryWord [true]) ++ [] =
        (List.finRange G.m).flatMap (fun e => batchEntryWord [decide (Sum.inr e ∈ G.parityTerminals)]) := by
    have hMember (e : Fin G.m) : Sum.inr e ∈ G.parityTerminals := by
      exact mem_filter.mpr ⟨mem_univ _, rfl⟩
    simp only [hMember, decide_true, unaryNatWord, List.append_nil, List.flatMap_replicate]
    rw [List.flatMap_def, show (fun _ : Fin G.m => batchEntryWord [true]) = Function.const _ _ from rfl,
      List.map_const, List.length_finRange]
    rfl
  rw [hPrivateWord] at hPrivate
  have hRun := concatenate_outputs_machine_computes
    (compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hN hFields) hOriginals)
    (compose_poly_machines_computes _ _ _ _ _ hM hPrivate)
  simpa only [gadgetTerminalMaskMachine, pairCutBlockMaskWord, pairCutBlockEntries, pairCutVertices,
    List.map_append, List.map_map, wordBatch, List.flatMap_append, List.flatMap_map, Function.comp_def] using hRun

end BoundedWeights.ExactLP
