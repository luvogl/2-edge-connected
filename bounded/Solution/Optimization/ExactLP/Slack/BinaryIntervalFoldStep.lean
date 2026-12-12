module

public import Solution.Optimization.ExactLP.Slack.BinaryIntervalDescent
public import Solution.Optimization.ExactLP.Slack.RationalIntervalTransform
import all Solution.Optimization.ExactLP.Slack.BinaryIntervalDescent
import all Solution.Optimization.ExactLP.Slack.RationalIntervalTransform
import Solution.Optimization.ExactLP.Imports

/-! # Fixed-width Euclidean interval reconstruction steps -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def IntervalTransform.wire (m : IntervalTransform) : Word :=
  slackContextWord m.top.wire m.bottom.wire

private noncomputable def binaryIntervalTransformExtendMachine : PolyMachine :=
  let k := keepFrameContextMachine
  let matrix := takeFramePayloadMachine
  let top := composePolyMachines matrix keepFrameContextMachine
  let bottom := composePolyMachines matrix takeFramePayloadMachine
  pairOutputMachine (composePolyMachines (pairOutputMachine k top) binaryIntervalPrependMachine)
    (composePolyMachines (pairOutputMachine k bottom) binaryIntervalPrependMachine)

private theorem binary_interval_transform_extend_machine_computes (m : IntervalTransform) (k : ℕ) :
    binaryIntervalTransformExtendMachine.computes (slackContextWord (Computability.encodeNat k) m.wire) (m.extend k).wire := by
  let kw := Computability.encodeNat k
  have hK := keep_frame_context_machine_computes kw m.wire
  have hMatrix := take_frame_payload_computes kw m.wire
  have hTop := compose_poly_machines_computes _ _ _ _ _ hMatrix (keep_frame_context_machine_computes m.top.wire m.bottom.wire)
  have hBottom := compose_poly_machines_computes _ _ _ _ _ hMatrix (take_frame_payload_computes m.top.wire m.bottom.wire)
  exact pair_output_machine_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hK hTop)
      (binary_interval_prepend_machine_computes m.top k))
    (compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hK hBottom)
      (binary_interval_prepend_machine_computes m.bottom k))

private def intervalStateWord (done : Bool) (lo hi : IntervalFraction) (m : IntervalTransform) : Word :=
  slackContextWord [done] (slackContextWord (slackContextWord lo.wire hi.wire) m.wire)

private def intervalNextStateWord (done : Bool) (lo hi : IntervalFraction) (m : IntervalTransform) : Word :=
  if done then intervalStateWord done lo hi m
  else
    let stop := intervalDescentStop lo hi
    let nextLo := if stop then lo else hi.invertRemainder
    let nextHi := if stop then hi else lo.invertRemainder
    intervalStateWord stop nextLo nextHi (m.extend (intervalDescentInteger lo hi))

private noncomputable def binaryIntervalNextStateMachine : PolyMachine :=
  let state := keepFrameContextMachine
  let done := composePolyMachines state keepFrameContextMachine
  let coordinates := composePolyMachines state takeFramePayloadMachine
  let interval := composePolyMachines coordinates keepFrameContextMachine
  let transform := composePolyMachines coordinates takeFramePayloadMachine
  let descent := takeFramePayloadMachine
  let stop := composePolyMachines descent keepFrameContextMachine
  let remainder := composePolyMachines descent takeFramePayloadMachine
  let k := composePolyMachines remainder keepFrameContextMachine
  let inverted := composePolyMachines remainder takeFramePayloadMachine
  let nextInterval := composePolyMachines (pairOutputMachine stop (pairOutputMachine interval inverted)) selectFramedWordMachine
  let nextTransform := composePolyMachines (pairOutputMachine k transform) binaryIntervalTransformExtendMachine
  let next := pairOutputMachine stop (pairOutputMachine nextInterval nextTransform)
  composePolyMachines (pairOutputMachine done (pairOutputMachine state next)) selectFramedWordMachine

set_option maxHeartbeats 500000 in
private theorem binary_interval_next_state_machine_computes (done : Bool) (lo hi : IntervalFraction)
    (m : IntervalTransform) :
    binaryIntervalNextStateMachine.computes (slackContextWord (intervalStateWord done lo hi m) (intervalDescentWord lo hi))
      (intervalNextStateWord done lo hi m) := by
  let interval := slackContextWord lo.wire hi.wire
  let fields := slackContextWord interval m.wire
  let state := intervalStateWord done lo hi m
  let descent := intervalDescentWord lo hi
  let stop := intervalDescentStop lo hi
  let k := intervalDescentInteger lo hi
  let inverted := slackContextWord hi.invertRemainder.wire lo.invertRemainder.wire
  let nextLo := if stop then lo else hi.invertRemainder
  let nextHi := if stop then hi else lo.invertRemainder
  let next := intervalStateWord stop nextLo nextHi (m.extend k)
  have hState := keep_frame_context_machine_computes state descent
  have hDone := compose_poly_machines_computes _ _ _ _ _ hState (keep_frame_context_machine_computes [done] fields)
  have hFields := compose_poly_machines_computes _ _ _ _ _ hState (take_frame_payload_computes [done] fields)
  have hInterval := compose_poly_machines_computes _ _ _ _ _ hFields (keep_frame_context_machine_computes interval m.wire)
  have hTransform := compose_poly_machines_computes _ _ _ _ _ hFields (take_frame_payload_computes interval m.wire)
  have hDescent := take_frame_payload_computes state descent
  let rest := slackContextWord (Computability.encodeNat k) inverted
  have hStop := compose_poly_machines_computes _ _ _ _ _ hDescent (keep_frame_context_machine_computes [stop] rest)
  have hRest := compose_poly_machines_computes _ _ _ _ _ hDescent (take_frame_payload_computes [stop] rest)
  have hInteger := compose_poly_machines_computes _ _ _ _ _ hRest
    (keep_frame_context_machine_computes (Computability.encodeNat k) inverted)
  have hInverted := compose_poly_machines_computes _ _ _ _ _ hRest
    (take_frame_payload_computes (Computability.encodeNat k) inverted)
  have hSelected := select_framed_word_machine_computes stop interval inverted
  have hWord : (if stop then interval else inverted) = slackContextWord nextLo.wire nextHi.wire := by
    dsimp only [nextLo, nextHi]
    cases stop <;> rfl
  rw [hWord] at hSelected
  have hNextInterval := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hStop (pair_output_machine_computes _ _ _ _ _ hInterval hInverted)) hSelected
  have hNextTransform := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hInteger hTransform)
    (binary_interval_transform_extend_machine_computes m k)
  have hNext := pair_output_machine_computes _ _ _ _ _ hStop (pair_output_machine_computes _ _ _ _ _ hNextInterval hNextTransform)
  have hChoose := select_framed_word_machine_computes done state next
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hDone (pair_output_machine_computes _ _ _ _ _ hState hNext)) hChoose

private noncomputable def binaryIntervalFoldBodyMachine : PolyMachine :=
  let input := mapWordMachine (fun b => [b]) []
  let interval := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let descent := composePolyMachines interval binaryIntervalDescentMachine
  composePolyMachines (pairOutputMachine input descent) binaryIntervalNextStateMachine

private theorem binary_interval_fold_body_machine_computes (done : Bool) (lo hi : IntervalFraction)
    (m : IntervalTransform) (hl : 0 < lo.den) (hh : 0 < hi.den) :
    binaryIntervalFoldBodyMachine.computes (intervalStateWord done lo hi m) (intervalNextStateWord done lo hi m) := by
  let interval := slackContextWord lo.wire hi.wire
  let fields := slackContextWord interval m.wire
  let input := intervalStateWord done lo hi m
  have hCopy := map_word_machine_computes (fun b => [b]) [] input
  rw [List.flatMap_singleton', List.append_nil] at hCopy
  have hInterval := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes [done] fields)
    (keep_frame_context_machine_computes interval m.wire)
  have hDescent := compose_poly_machines_computes _ _ _ _ _ hInterval (binary_interval_descent_machine_computes lo hi hl hh)
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hCopy hDescent)
    (binary_interval_next_state_machine_computes done lo hi m)

private noncomputable def binaryIntervalFoldStepMachine : PolyMachine :=
  let width := composePolyMachines keepFrameContextMachine unaryLengthMachine
  let body := composePolyMachines keepFrameContextMachine keepFrameContextMachine
  let next := composePolyMachines body binaryIntervalFoldBodyMachine
  let framed := pairOutputMachine next (mapWordMachine (fun _ => []) [])
  composePolyMachines (pairOutputMachine width framed) resizeBinaryWordMachine

private theorem binary_interval_fold_step_machine_computes (width : ℕ) (done : Bool)
    (lo hi : IntervalFraction) (m : IntervalTransform) (hl : 0 < lo.den) (hh : 0 < hi.den)
    (hFit : (slackContextWord (intervalStateWord done lo hi m) []).length ≤ width) :
    binaryIntervalFoldStepMachine.computes
      (slackContextWord (paddedFramedWord width (intervalStateWord done lo hi m)) [])
      (paddedFramedWord width (intervalNextStateWord done lo hi m)) := by
  let state := intervalStateWord done lo hi m
  let next := intervalNextStateWord done lo hi m
  let padded := paddedFramedWord width state
  have hKeep := keep_frame_context_machine_computes padded []
  have hWidth := compose_poly_machines_computes _ _ _ _ _ hKeep (unary_length_machine_computes padded)
  have hLength : padded.length = width := resized_binary_word_length _ _
  rw [hLength] at hWidth
  have hBody := compose_poly_machines_computes _ _ _ _ _ hKeep (keep_padded_framed_word_computes width state hFit)
  have hNext := compose_poly_machines_computes _ _ _ _ _ hBody (binary_interval_fold_body_machine_computes done lo hi m hl hh)
  have hFrame := pair_output_machine_computes _ _ _ _ _ hNext
    (constant_word_machine_computes (slackContextWord padded []) [])
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hWidth hFrame)
    (resize_binary_word_machine_computes width (slackContextWord next []))

end BoundedWeights.ExactLP
