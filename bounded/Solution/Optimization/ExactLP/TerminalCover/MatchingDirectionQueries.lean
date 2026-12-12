module

public import Solution.Optimization.ExactLP.TerminalCover.MatchingTightDirections
import all Solution.Optimization.ExactLP.Slack.BinaryRationalCanonicalization
import all Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualEncoding
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualSeparation
import all Solution.Optimization.ExactLP.TerminalCover.MatchingTightDirections
import Solution.Optimization.ExactLP.Imports

/-! # Evaluating a matching residual along an encoded direction -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def matchingDirectionPacketWord (G : Instance) (z d : Option (Fin G.m) → ℚ) : Word :=
  slackContextWord (pointWord (G := G) (fun e => d (some e))) (matchingResidualInputWord G z)

private noncomputable def matchingDirectedLabelMachine : PolyMachine :=
  let index := keepFrameContextMachine
  let operands := takeFramePayloadMachine
  let amount := composePolyMachines operands keepFrameContextMachine
  let vectors := composePolyMachines operands takeFramePayloadMachine
  let d := composePolyMachines vectors keepFrameContextMachine
  let x := composePolyMachines vectors takeFramePayloadMachine
  let slope := composePolyMachines (pairOutputMachine index d) unaryRationalEntryMachine
  let start := composePolyMachines (pairOutputMachine index x) unaryRationalEntryMachine
  let product := composePolyMachines (pairOutputMachine amount slope) canonicalRationalMultiplyMachine
  composePolyMachines (pairOutputMachine start product) (canonicalRationalAddSubMachine false)

private theorem matching_directed_label_machine_computes (G : Instance) (x d : Point G) (s : ℚ) (i : Fin G.m) :
    matchingDirectedLabelMachine.computes
      (slackContextWord (unaryNatWord i.val) (slackContextWord (ratWord s) (slackContextWord (pointWord d) (pointWord x))))
      (ratWord (x i + s * d i)) := by
  let vectors := slackContextWord (pointWord d) (pointWord x)
  let operands := slackContextWord (ratWord s) vectors
  have hIndex := keep_frame_context_machine_computes (unaryNatWord i.val) operands
  have hOperands := take_frame_payload_computes (unaryNatWord i.val) operands
  have hAmount := compose_poly_machines_computes _ _ _ _ _ hOperands (keep_frame_context_machine_computes (ratWord s) vectors)
  have hVectors := compose_poly_machines_computes _ _ _ _ _ hOperands (take_frame_payload_computes (ratWord s) vectors)
  have hD := compose_poly_machines_computes _ _ _ _ _ hVectors (keep_frame_context_machine_computes (pointWord d) (pointWord x))
  have hX := compose_poly_machines_computes _ _ _ _ _ hVectors (take_frame_payload_computes (pointWord d) (pointWord x))
  have hSlope := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hIndex hD) (unary_rational_entry_machine_computes G d i)
  have hStart := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hIndex hX) (unary_rational_entry_machine_computes G x i)
  have hProduct := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hAmount hSlope) (canonical_rational_multiply_machine_computes s (d i))
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hStart hProduct) (canonical_rational_add_sub_machine_computes false (x i) (s * d i))

private noncomputable def matchingDirectedResidualMachine : PolyMachine :=
  let amount := keepFrameContextMachine
  let packet := takeFramePayloadMachine
  let direction := composePolyMachines packet keepFrameContextMachine
  let current := composePolyMachines packet takeFramePayloadMachine
  let graph := composePolyMachines current keepFrameContextMachine
  let residual := composePolyMachines current takeFramePayloadMachine
  let mass := composePolyMachines residual keepFrameContextMachine
  let weights := composePolyMachines residual takeFramePayloadMachine
  let count := composePolyMachines graph matchingGraphLinkCountMachine
  let operands := pairOutputMachine amount (pairOutputMachine direction weights)
  let next := composePolyMachines (pairOutputMachine count operands) (unaryIndexedBatchMachine matchingDirectedLabelMachine)
  pairOutputMachine graph (pairOutputMachine mass next)

private theorem matching_directed_residual_machine_computes (G : Instance) (z d : Option (Fin G.m) → ℚ)
    (s : ℚ) (hd : d none = 0) :
    matchingDirectedResidualMachine.computes (slackContextWord (ratWord s) (matchingDirectionPacketWord G z d))
      (matchingResidualInputWord G (z + s • d)) := by
  let x : Point G := fun i => z (some i)
  let slope : Point G := fun i => d (some i)
  let residual := slackContextWord (ratWord (z none)) (pointWord x)
  let current := matchingResidualInputWord G z
  let packet := matchingDirectionPacketWord G z d
  have hAmount := keep_frame_context_machine_computes (ratWord s) packet
  have hPacket := take_frame_payload_computes (ratWord s) packet
  have hD := compose_poly_machines_computes _ _ _ _ _ hPacket (keep_frame_context_machine_computes (pointWord slope) current)
  have hCurrent := compose_poly_machines_computes _ _ _ _ _ hPacket (take_frame_payload_computes (pointWord slope) current)
  have hGraph := compose_poly_machines_computes _ _ _ _ _ hCurrent (keep_frame_context_machine_computes (graphWord G) residual)
  have hResidual := compose_poly_machines_computes _ _ _ _ _ hCurrent (take_frame_payload_computes (graphWord G) residual)
  have hMass := compose_poly_machines_computes _ _ _ _ _ hResidual
    (keep_frame_context_machine_computes (ratWord (z none)) (pointWord x))
  have hWeights := compose_poly_machines_computes _ _ _ _ _ hResidual
    (take_frame_payload_computes (ratWord (z none)) (pointWord x))
  have hCount := compose_poly_machines_computes _ _ _ _ _ hGraph (matching_graph_link_count_machine_computes G)
  have hOperands := pair_output_machine_computes _ _ _ _ _ hAmount
    (pair_output_machine_computes _ _ _ _ _ hD hWeights)
  have hBatch := unary_indexed_batch_machine_computes matchingDirectedLabelMachine G.m
    (slackContextWord (ratWord s) (slackContextWord (pointWord slope) (pointWord x)))
    (fun i => ratWord (x i + s * slope i)) (matching_directed_label_machine_computes G x slope s)
  have hPoint : (List.finRange G.m).flatMap (fun i => ratWord (x i + s * slope i)) =
      pointWord (G := G) (fun i => (z + s • d) (some i)) := by
    simp only [pointWord, List.ofFn_eq_map, List.flatMap_map, Pi.add_apply, Pi.smul_apply, smul_eq_mul, x, slope]
  rw [hPoint] at hBatch
  have hNext := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hCount hOperands) hBatch
  have hValue : (z + s • d) none = z none := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd, mul_zero, add_zero]
  simp only [matchingResidualInputWord, hValue]
  exact pair_output_machine_computes _ _ _ _ _ hGraph (pair_output_machine_computes _ _ _ _ _ hMass hNext)

private noncomputable def matchingDirectionQueryMachine : PolyMachine :=
  composePolyMachines matchingDirectedResidualMachine matchingResidualSeparationMachine

private theorem matching_direction_query_machine_computes {n m : ℕ} (hn : 2 ≤ n) (hEven : Even n)
    (ends : Fin m → Fin n × Fin n) (hEnds : ∀ e, (ends e).1 ≠ (ends e).2)
    (z d : Option (Fin m) → ℚ) (hz : ScaledPerfectMatching ends z) (hd : MatchingDegreeDirection ends d) (s : ℚ) :
    let G := matchingCutInstance hn ends hEnds
    ∃ reply, MatchingSeparationReply ends (z + s • d) reply ∧
      matchingDirectionQueryMachine.computes (slackContextWord (ratWord s) (matchingDirectionPacketWord G z d))
        (matchingSeparationReplyWord G reply) := by
  let G := matchingCutInstance hn ends hEnds
  have hDegree := matching_direction_preserves_degree ends z d hz.degree hd s
  obtain ⟨reply, hReply, hRun⟩ := matching_residual_separation_machine_computes hn hEven ends hEnds (z + s • d) hDegree
  exact ⟨reply, hReply, compose_poly_machines_computes _ _ _ _ _
    (matching_directed_residual_machine_computes G z d s hd.1) hRun⟩

end BoundedWeights.ExactLP
