module

public import Solution.Optimization.ExactLP.Slack.BinaryRationalCanonicalization
public import Solution.Optimization.ExactLP.TerminalCover.MatchingOddCutSearch
public import Solution.Optimization.ExactLP.TerminalCover.MatchingPeeling
import all Solution.Optimization.ExactLP.Slack.BinaryRationalCanonicalization
import all Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Slack.OperandLookup
import all Solution.Optimization.ExactLP.Slack.ResidualQueries
import all Solution.Optimization.ExactLP.TerminalCover.MatchingOddCutSearch
import all Solution.Optimization.ExactLP.TerminalCover.MatchingPeeling
import Solution.Optimization.ExactLP.Imports

/-! # Encoded subtraction and normalization of a matching residual -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def matchingAtomMaskWord (G : Instance) (J : Purchase G) : Word :=
  wordBatch (List.ofFn fun e : Fin G.m => [decide (e ∈ J)])

private def matchingResidualInputWord (G : Instance) (z : Option (Fin G.m) → ℚ) : Word :=
  slackContextWord (graphWord G) (slackContextWord (ratWord (z none)) (pointWord (G := G) (fun e => z (some e))))

private def matchingPeelPacketWord (G : Instance) (z : Option (Fin G.m) → ℚ) (J : Purchase G) : Word :=
  slackContextWord (matchingAtomMaskWord G J) (matchingResidualInputWord G z)

private noncomputable def matchingGraphLinkCountMachine : PolyMachine :=
  composePolyMachines graphUnaryDimensionsMachine (composePolyMachines takeFramePayloadMachine takeFramePayloadMachine)

private theorem matching_graph_link_count_machine_computes (G : Instance) :
    matchingGraphLinkCountMachine.computes (graphWord G) (unaryNatWord G.m) := by
  let counts := slackContextWord (unaryNatWord G.f) (unaryNatWord G.m)
  exact compose_poly_machines_computes _ _ _ _ _ (graph_unary_dimensions_machine_computes G)
    (compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes (unaryNatWord G.n) counts)
      (take_frame_payload_computes (unaryNatWord G.f) (unaryNatWord G.m)))

private noncomputable def unaryRationalEntryMachine : PolyMachine :=
  composePolyMachines
    (concatenateOutputsMachine (composePolyMachines keepFrameContextMachine countFlagsMachine) takeFramePayloadMachine)
    rationalLookupMachine

private theorem unary_rational_entry_machine_computes (G : Instance) (x : Point G) (e : Fin G.m) :
    unaryRationalEntryMachine.computes (slackContextWord (unaryNatWord e.val) (pointWord x)) (ratWord (x e)) := by
  have hRank := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (unaryNatWord e.val) (pointWord x))
    (count_unary_nat_word_machine_computes e.val)
  have hEntry := rational_lookup_machine_computes (List.ofFn x) e.val (by
    simpa only [List.length_ofFn] using e.isLt)
  simp only [List.getElem_ofFn, Fin.eta] at hEntry
  exact compose_poly_machines_computes _ _ _ _ _
    (concatenate_outputs_machine_computes hRank (take_frame_payload_computes (unaryNatWord e.val) (pointWord x))) hEntry

private noncomputable def matchingSubtractLabelMachine : PolyMachine :=
  let index := keepFrameContextMachine
  let fields := takeFramePayloadMachine
  let amount := composePolyMachines fields keepFrameContextMachine
  let rest := composePolyMachines fields takeFramePayloadMachine
  let mask := composePolyMachines rest keepFrameContextMachine
  let weights := composePolyMachines rest takeFramePayloadMachine
  let selected := composePolyMachines (pairOutputMachine index mask) unaryWordBatchAtMachine
  let value := composePolyMachines (pairOutputMachine index weights) unaryRationalEntryMachine
  let difference := composePolyMachines (pairOutputMachine value amount) (canonicalRationalAddSubMachine true)
  composePolyMachines (pairOutputMachine selected (pairOutputMachine difference value)) selectFramedWordMachine

private theorem matching_subtract_label_machine_computes (G : Instance) (x : Point G) (J : Purchase G) (s : ℚ)
    (e : Fin G.m) :
    matchingSubtractLabelMachine.computes
      (slackContextWord (unaryNatWord e.val)
        (slackContextWord (ratWord s) (slackContextWord (matchingAtomMaskWord G J) (pointWord x))))
      (ratWord (if e ∈ J then x e - s else x e)) := by
  let mask := matchingAtomMaskWord G J
  let rest := slackContextWord mask (pointWord x)
  let stored := slackContextWord (ratWord s) rest
  have hIndex := keep_frame_context_machine_computes (unaryNatWord e.val) stored
  have hFields := take_frame_payload_computes (unaryNatWord e.val) stored
  have hAmount := compose_poly_machines_computes _ _ _ _ _ hFields (keep_frame_context_machine_computes (ratWord s) rest)
  have hRest := compose_poly_machines_computes _ _ _ _ _ hFields (take_frame_payload_computes (ratWord s) rest)
  have hMask := compose_poly_machines_computes _ _ _ _ _ hRest (keep_frame_context_machine_computes mask (pointWord x))
  have hWeights := compose_poly_machines_computes _ _ _ _ _ hRest (take_frame_payload_computes mask (pointWord x))
  have hMember : unaryWordBatchAtMachine.computes (slackContextWord (unaryNatWord e.val) mask) [decide (e ∈ J)] := by
    let entries := List.ofFn (fun i : Fin G.m => [decide (i ∈ J)])
    have he : e.val < entries.length := by simpa only [entries, List.length_ofFn] using e.isLt
    simpa only [mask, matchingAtomMaskWord, entries, List.getElem_ofFn, Fin.eta] using
      unary_word_batch_at_machine_computes entries e.val he
  have hSelected := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hIndex hMask) hMember
  have hValue := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hIndex hWeights) (unary_rational_entry_machine_computes G x e)
  have hDiff := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hValue hAmount) (canonical_rational_add_sub_machine_computes true (x e) s)
  have hSelect := select_framed_word_machine_computes (decide (e ∈ J)) (ratWord (x e - s)) (ratWord (x e))
  have hWord : (if decide (e ∈ J) then ratWord (x e - s) else ratWord (x e)) =
      ratWord (if e ∈ J then x e - s else x e) := by
    by_cases he : e ∈ J <;> simp [he]
  rw [hWord] at hSelect
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hSelected (pair_output_machine_computes _ _ _ _ _ hDiff hValue)) hSelect

private noncomputable def matchingResidualSubtractMachine : PolyMachine :=
  let amount := keepFrameContextMachine
  let packet := takeFramePayloadMachine
  let mask := composePolyMachines packet keepFrameContextMachine
  let current := composePolyMachines packet takeFramePayloadMachine
  let graph := composePolyMachines current keepFrameContextMachine
  let residual := composePolyMachines current takeFramePayloadMachine
  let mass := composePolyMachines residual keepFrameContextMachine
  let weights := composePolyMachines residual takeFramePayloadMachine
  let nextMass := composePolyMachines (pairOutputMachine mass amount) (canonicalRationalAddSubMachine true)
  let count := composePolyMachines graph matchingGraphLinkCountMachine
  let operands := pairOutputMachine amount (pairOutputMachine mask weights)
  let nextWeights := composePolyMachines (pairOutputMachine count operands) (unaryIndexedBatchMachine matchingSubtractLabelMachine)
  pairOutputMachine graph (pairOutputMachine nextMass nextWeights)

/-- Subtract a proposed multiple of a matching, preserving its label order
and emitting canonical rational weights for the next checker or peel. -/
private theorem matching_residual_subtract_machine_computes (G : Instance) (z : Option (Fin G.m) → ℚ)
    (J : Purchase G) (s : ℚ) :
    matchingResidualSubtractMachine.computes (slackContextWord (ratWord s) (matchingPeelPacketWord G z J))
      (matchingResidualInputWord G (z - s • matchingResidualAtom J)) := by
  let x : Point G := fun e => z (some e)
  let residual := slackContextWord (ratWord (z none)) (pointWord x)
  let current := matchingResidualInputWord G z
  let mask := matchingAtomMaskWord G J
  let packet := matchingPeelPacketWord G z J
  have hAmount := keep_frame_context_machine_computes (ratWord s) packet
  have hPacket := take_frame_payload_computes (ratWord s) packet
  have hMask := compose_poly_machines_computes _ _ _ _ _ hPacket (keep_frame_context_machine_computes mask current)
  have hCurrent := compose_poly_machines_computes _ _ _ _ _ hPacket (take_frame_payload_computes mask current)
  have hGraph := compose_poly_machines_computes _ _ _ _ _ hCurrent (keep_frame_context_machine_computes (graphWord G) residual)
  have hResidual := compose_poly_machines_computes _ _ _ _ _ hCurrent (take_frame_payload_computes (graphWord G) residual)
  have hMass := compose_poly_machines_computes _ _ _ _ _ hResidual
    (keep_frame_context_machine_computes (ratWord (z none)) (pointWord x))
  have hWeights := compose_poly_machines_computes _ _ _ _ _ hResidual
    (take_frame_payload_computes (ratWord (z none)) (pointWord x))
  have hNextMass := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hMass hAmount) (canonical_rational_add_sub_machine_computes true (z none) s)
  have hCount := compose_poly_machines_computes _ _ _ _ _ hGraph (matching_graph_link_count_machine_computes G)
  have hOperands := pair_output_machine_computes _ _ _ _ _ hAmount
    (pair_output_machine_computes _ _ _ _ _ hMask hWeights)
  have hBatch := unary_indexed_batch_machine_computes matchingSubtractLabelMachine G.m
    (slackContextWord (ratWord s) (slackContextWord mask (pointWord x)))
    (fun e => ratWord (if e ∈ J then x e - s else x e)) (matching_subtract_label_machine_computes G x J s)
  have hPoint : (List.finRange G.m).flatMap (fun e => ratWord (if e ∈ J then x e - s else x e)) =
      pointWord (G := G) (fun e => (z - s • matchingResidualAtom J) (some e)) := by
    simp only [pointWord, List.ofFn_eq_map, List.flatMap_map]
    congr 1
    funext e
    by_cases he : e ∈ J <;> simp [he, x, matchingResidualAtom, matchingResidual, matchingIncidence, smul_eq_mul]
  rw [hPoint] at hBatch
  have hNextWeights := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hCount hOperands) hBatch
  have hValue : (z - s • matchingResidualAtom J) none = z none - s := by
    simp [matchingResidualAtom, matchingResidual, smul_eq_mul]
  simp only [matchingResidualInputWord, hValue]
  exact pair_output_machine_computes _ _ _ _ _ hGraph (pair_output_machine_computes _ _ _ _ _ hNextMass hNextWeights)

private noncomputable def matchingNormalizeLabelMachine : PolyMachine :=
  let fields := takeFramePayloadMachine
  let weight := composePolyMachines (pairOutputMachine keepFrameContextMachine
    (composePolyMachines fields takeFramePayloadMachine)) unaryRationalEntryMachine
  let mass := composePolyMachines fields keepFrameContextMachine
  composePolyMachines (pairOutputMachine weight mass) canonicalRationalDivideMachine

private theorem matching_normalize_label_machine_computes (G : Instance) (x : Point G) (mass : ℚ) (hm : mass ≠ 0)
    (e : Fin G.m) :
    matchingNormalizeLabelMachine.computes
      (slackContextWord (unaryNatWord e.val) (slackContextWord (ratWord mass) (pointWord x))) (ratWord (x e / mass)) := by
  let fields := slackContextWord (ratWord mass) (pointWord x)
  have hFields := take_frame_payload_computes (unaryNatWord e.val) fields
  have hMass := compose_poly_machines_computes _ _ _ _ _ hFields (keep_frame_context_machine_computes (ratWord mass) (pointWord x))
  have hWeights := compose_poly_machines_computes _ _ _ _ _ hFields (take_frame_payload_computes (ratWord mass) (pointWord x))
  have hWeight := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (keep_frame_context_machine_computes (unaryNatWord e.val) fields) hWeights)
    (unary_rational_entry_machine_computes G x e)
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hWeight hMass)
    (canonical_rational_divide_machine_computes (x e) mass hm)

private noncomputable def matchingResidualNormalizeMachine : PolyMachine :=
  let count := composePolyMachines keepFrameContextMachine matchingGraphLinkCountMachine
  let point := composePolyMachines (pairOutputMachine count takeFramePayloadMachine)
    (unaryIndexedBatchMachine matchingNormalizeLabelMachine)
  pairOutputMachine keepFrameContextMachine point

private theorem matching_residual_normalize_machine_computes (G : Instance) (z : Option (Fin G.m) → ℚ)
    (hm : z none ≠ 0) :
    matchingResidualNormalizeMachine.computes (matchingResidualInputWord G z)
      (matchingOddCutParameters G (fun e => z (some e) / z none)) := by
  let x : Point G := fun e => z (some e)
  let fields := slackContextWord (ratWord (z none)) (pointWord x)
  have hGraph := keep_frame_context_machine_computes (graphWord G) fields
  have hCount := compose_poly_machines_computes _ _ _ _ _ hGraph (matching_graph_link_count_machine_computes G)
  have hBatch := unary_indexed_batch_machine_computes matchingNormalizeLabelMachine G.m fields
    (fun e => ratWord (x e / z none)) (matching_normalize_label_machine_computes G x (z none) hm)
  have hPoint := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hCount (take_frame_payload_computes (graphWord G) fields)) hBatch
  simpa only [matchingResidualNormalizeMachine, matchingResidualInputWord, matchingOddCutParameters,
    pointWord, List.ofFn_eq_map, List.flatMap_map, x, fields]
    using pair_output_machine_computes _ _ _ _ _ hGraph hPoint

end BoundedWeights.ExactLP
