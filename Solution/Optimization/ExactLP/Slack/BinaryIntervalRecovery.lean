module

public import Solution.Optimization.ExactLP.Slack.BinaryIntervalFoldTrace
import all Solution.Optimization.ExactLP.Slack.BinaryIntervalFoldTrace
import Solution.Optimization.ExactLP.Imports

/-! # Complete encoded Euclidean reconstruction of a nonnegative fraction -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def intervalFoldFuel (bits : ℕ) : ℕ := 4 * bits + 3

private noncomputable def binaryIntervalFoldSetupMachine : PolyMachine :=
  let input := mapWordMachine (fun b => [b]) []
  let bits := unaryLengthMachine
  let width := unarySumMachine (unaryProductMachine (mapWordMachine (fun _ => []) (unaryNatWord 54)) bits)
    (mapWordMachine (fun _ => []) (unaryNatWord 33))
  let transform := mapWordMachine (fun _ => []) IntervalTransform.identity.wire
  let done := mapWordMachine (fun _ => []) [false]
  let initial := pairOutputMachine done (pairOutputMachine input transform)
  let framed := pairOutputMachine initial (mapWordMachine (fun _ => []) [])
  let padded := composePolyMachines (pairOutputMachine width framed) resizeBinaryWordMachine
  let fuel := unarySumMachine (unaryProductMachine (mapWordMachine (fun _ => []) (unaryNatWord 4)) bits)
    (mapWordMachine (fun _ => []) (unaryNatWord 3))
  let jobs := composePolyMachines fuel (mapWordMachine (fun _ => [false]) [])
  pairOutputMachine padded jobs

private theorem binary_interval_fold_setup_machine_computes (lo hi : IntervalFraction) :
    let input := slackContextWord lo.wire hi.wire
    let bits := input.length
    let state := paddedFramedWord (intervalFoldWidth bits) (intervalStateWord false lo hi IntervalTransform.identity)
    binaryIntervalFoldSetupMachine.computes input
      (slackContextWord state (wordBatch (List.replicate (intervalFoldFuel bits) ([] : Word)))) := by
  let input := slackContextWord lo.wire hi.wire
  let bits := input.length
  let width := intervalFoldWidth bits
  let fuel := intervalFoldFuel bits
  let initial := intervalStateWord false lo hi IntervalTransform.identity
  have hCopy := map_word_machine_computes (fun b => [b]) [] input
  rw [List.flatMap_singleton', List.append_nil] at hCopy
  have hBits := unary_length_machine_computes input
  have hWidth := unary_sum_machine_computes
    (unary_product_machine_computes (constant_word_machine_computes input (unaryNatWord 54)) hBits)
    (constant_word_machine_computes input (unaryNatWord 33))
  have hFuel := unary_sum_machine_computes
    (unary_product_machine_computes (constant_word_machine_computes input (unaryNatWord 4)) hBits)
    (constant_word_machine_computes input (unaryNatWord 3))
  have hBody := pair_output_machine_computes _ _ _ _ _ (constant_word_machine_computes input [false])
    (pair_output_machine_computes _ _ _ _ _ hCopy (constant_word_machine_computes input IntervalTransform.identity.wire))
  have hFramed := pair_output_machine_computes _ _ _ _ _ hBody (constant_word_machine_computes input [])
  have hPadded := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hWidth hFramed)
    (resize_binary_word_machine_computes width (slackContextWord initial []))
  have hJobs := map_word_machine_computes (fun _ => [false]) [] (unaryNatWord fuel)
  rw [List.append_nil, zero_ticks_machine_word, ← word_batch_empty_entries] at hJobs
  exact pair_output_machine_computes _ _ _ _ _ hPadded
    (compose_poly_machines_computes _ _ _ _ _ hFuel hJobs)

private noncomputable def binaryIntervalReadColumnMachine : PolyMachine :=
  let state := keepFrameContextMachine
  let transform := composePolyMachines (composePolyMachines state takeFramePayloadMachine) takeFramePayloadMachine
  let top := composePolyMachines transform keepFrameContextMachine
  let bottom := composePolyMachines transform takeFramePayloadMachine
  pairOutputMachine (composePolyMachines top keepFrameContextMachine) (composePolyMachines bottom keepFrameContextMachine)

private theorem binary_interval_read_column_machine_computes (width : ℕ) (lo hi : IntervalFraction) (m : IntervalTransform)
    (hFit : (slackContextWord (intervalStateWord true lo hi m) []).length ≤ width) :
    binaryIntervalReadColumnMachine.computes (paddedFramedWord width (intervalStateWord true lo hi m)) m.column.wire := by
  let state := intervalStateWord true lo hi m
  let interval := slackContextWord lo.wire hi.wire
  let fields := slackContextWord interval m.wire
  have hState := keep_padded_framed_word_computes width state hFit
  have hFields := compose_poly_machines_computes _ _ _ _ _ hState (take_frame_payload_computes [true] fields)
  have hTransform := compose_poly_machines_computes _ _ _ _ _ hFields (take_frame_payload_computes interval m.wire)
  have hTop := compose_poly_machines_computes _ _ _ _ _ hTransform (keep_frame_context_machine_computes m.top.wire m.bottom.wire)
  have hBottom := compose_poly_machines_computes _ _ _ _ _ hTransform (take_frame_payload_computes m.top.wire m.bottom.wire)
  exact pair_output_machine_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hTop
      (keep_frame_context_machine_computes (Computability.encodeNat m.top.num) (Computability.encodeNat m.top.den)))
    (compose_poly_machines_computes _ _ _ _ _ hBottom
      (keep_frame_context_machine_computes (Computability.encodeNat m.bottom.num) (Computability.encodeNat m.bottom.den)))

private theorem interval_input_bounds (lo hi : IntervalFraction) :
    let bits := (slackContextWord lo.wire hi.wire).length
    0 < bits ∧ lo.fits bits ∧ hi.fits bits ∧ lo.descentBudget + hi.descentBudget + 1 ≤ intervalFoldFuel bits := by
  let bits := (slackContextWord lo.wire hi.wire).length
  have hLength : bits = 2 * (2 * lo.num.size + 1 + lo.den.size) + 1 + (2 * hi.num.size + 1 + hi.den.size) := by
    simp only [bits, slack_context_word_length, IntervalFraction.wire, encode_nat_length]
  have hFit (n : ℕ) (hSize : n.size ≤ bits) : n < 2 ^ bits :=
    (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hSize)
  dsimp only
  change 0 < bits ∧ lo.fits bits ∧ hi.fits bits ∧ _
  refine ⟨by omega, ⟨hFit _ (by omega), hFit _ (by omega)⟩, ⟨hFit _ (by omega), hFit _ (by omega)⟩, ?_⟩
  change lo.descentBudget + hi.descentBudget + 1 ≤ intervalFoldFuel bits
  unfold IntervalFraction.descentBudget intervalFoldFuel
  split <;> split <;> omega

private noncomputable def binaryIntervalRecoverMachine : PolyMachine :=
  composePolyMachines (composePolyMachines binaryIntervalFoldSetupMachine (wordFoldMachine binaryIntervalFoldStepMachine))
    binaryIntervalReadColumnMachine

/-- Recover the exact reduced interval fraction with input-derived bounds on
both the number of Euclidean steps and the width of all encoded states. -/
private theorem binary_interval_recover_machine_computes (lo hi : IntervalFraction)
    (hl : 0 < lo.den) (hh : 0 < hi.den) (hOrder : lo.value ≤ hi.value) {steps : ℕ} {result : IntervalFraction}
    (hTrace : IntervalFractionTrace lo hi steps result) :
    binaryIntervalRecoverMachine.computes (slackContextWord lo.wire hi.wire) result.wire := by
  let input := slackContextWord lo.wire hi.wire
  let bits := input.length
  let width := intervalFoldWidth bits
  let fuel := intervalFoldFuel bits
  let m := IntervalTransform.identity
  obtain ⟨hb, hlo, hhi, hFuel⟩ := interval_input_bounds lo hi
  have hOne : 1 < 2 ^ bits := by
    change 2 ^ 0 < (2 : ℕ) ^ bits
    exact Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) hb
  have hZero : 0 < 2 ^ bits := hOne.pos
  have hm : m.fits bits := ⟨⟨hOne, hZero⟩, ⟨hZero, hOne⟩⟩
  obtain ⟨count, recovered, hLength, hProof, hCorrect⟩ := interval_fraction_recovery lo hi hl hh hOrder
  have hExact : recovered = result := interval_fraction_trace_unique hProof hTrace
  have hMin := hCorrect.minimal lo hl le_rfl hOrder
  have hResult : (m.act recovered).fits bits := by
    rw [interval_transform_identity_act]
    exact ⟨hMin.1.trans_lt hlo.1, hMin.2.trans_lt hlo.2⟩
  obtain ⟨finalLo, finalHi, final, hColumn, hFit, hFoldTrace⟩ :=
    interval_fold_trace hProof bits fuel (hLength.trans hFuel) hl hh hOrder hlo hhi m hm hResult
  rw [interval_transform_identity_act, hExact] at hColumn
  have hFold := word_fold_machine_computes binaryIntervalFoldStepMachine _ _ _ hFoldTrace
  have hRead := binary_interval_read_column_machine_computes width finalLo finalHi final hFit
  rw [hColumn] at hRead
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (binary_interval_fold_setup_machine_computes lo hi) hFold) hRead

end BoundedWeights.ExactLP
