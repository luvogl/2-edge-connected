module

public import Solution.Optimization.ExactLP.Slack.BinaryIntervalDescent
public import Solution.Optimization.ExactLP.Slack.LPObjectiveReconstruction
import all Solution.Optimization.ExactLP.Slack.BinaryIntervalDescent
import all Solution.Optimization.ExactLP.Slack.LPObjectiveReconstruction
import Solution.Optimization.ExactLP.Imports

/-! # Preparing signed LP brackets for Euclidean reconstruction -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def nonnegativeIntervalEndpoints (lo hi : ℚ) : ℚ × ℚ :=
  if hi < 0 then (-hi, -lo) else if lo < 0 then (0, 0) else (lo, hi)

private theorem interval_fraction_of_neg (q : ℚ) : IntervalFraction.ofRat (-q) = IntervalFraction.ofRat q := by
  simp only [IntervalFraction.ofRat, Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den, Int.natAbs_neg]

private noncomputable def intervalFractionOfRatMachine : PolyMachine :=
  pairOutputMachine rationalNumeratorMachine rationalDenominatorMachine

private theorem interval_fraction_of_rat_machine_computes (q : ℚ) :
    intervalFractionOfRatMachine.computes (ratWord q) (IntervalFraction.ofRat q).wire := by
  have hNum := rational_numerator_machine_computes q []
  have hDen := rational_denominator_machine_computes q []
  rw [List.append_nil] at hNum hDen
  exact pair_output_machine_computes _ _ _ _ _ hNum hDen

private theorem rational_sign_computes_negativity (q : ℚ) :
    headBitMachine.computes (ratWord q) [decide (q < 0)] := by
  have hSign := rational_sign_machine_computes q []
  rw [List.append_nil] at hSign
  have hBit : decide (q.num < 0) = decide (q < 0) :=
    Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, ← not_le, Rat.num_nonneg])
  rwa [hBit] at hSign

private noncomputable def binarySignedIntervalInputMachine : PolyMachine :=
  let lo := composePolyMachines keepFrameContextMachine intervalFractionOfRatMachine
  let hi := composePolyMachines takeFramePayloadMachine intervalFractionOfRatMachine
  let lowNegative := composePolyMachines keepFrameContextMachine headBitMachine
  let highNegative := composePolyMachines takeFramePayloadMachine headBitMachine
  let blank := mapWordMachine (fun _ => []) (slackContextWord (IntervalFraction.ofRat 0).wire (IntervalFraction.ofRat 0).wire)
  let same := pairOutputMachine lo hi
  let reversed := pairOutputMachine hi lo
  let nonnegative := composePolyMachines (pairOutputMachine lowNegative (pairOutputMachine blank same)) selectFramedWordMachine
  let range := composePolyMachines (pairOutputMachine highNegative (pairOutputMachine reversed nonnegative)) selectFramedWordMachine
  pairOutputMachine highNegative range

private theorem binary_signed_interval_input_machine_computes (lo hi : ℚ) :
    let endpoints := nonnegativeIntervalEndpoints lo hi
    binarySignedIntervalInputMachine.computes (slackContextWord (ratWord lo) (ratWord hi))
      (slackContextWord [decide (hi < 0)] (slackContextWord
        (IntervalFraction.ofRat endpoints.1).wire (IntervalFraction.ofRat endpoints.2).wire)) := by
  let low := (IntervalFraction.ofRat lo).wire
  let high := (IntervalFraction.ofRat hi).wire
  let zero := (IntervalFraction.ofRat 0).wire
  let input := slackContextWord (ratWord lo) (ratWord hi)
  have hLo := keep_frame_context_machine_computes (ratWord lo) (ratWord hi)
  have hHi := take_frame_payload_computes (ratWord lo) (ratWord hi)
  have hLow := compose_poly_machines_computes _ _ _ _ _ hLo (interval_fraction_of_rat_machine_computes lo)
  have hHigh := compose_poly_machines_computes _ _ _ _ _ hHi (interval_fraction_of_rat_machine_computes hi)
  have hLowNeg := compose_poly_machines_computes _ _ _ _ _ hLo (rational_sign_computes_negativity lo)
  have hHighNeg := compose_poly_machines_computes _ _ _ _ _ hHi (rational_sign_computes_negativity hi)
  have hBlank := constant_word_machine_computes input (slackContextWord zero zero)
  have hSame := pair_output_machine_computes _ _ _ _ _ hLow hHigh
  have hReversed := pair_output_machine_computes _ _ _ _ _ hHigh hLow
  have hRange := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hLowNeg (pair_output_machine_computes _ _ _ _ _ hBlank hSame))
    (select_framed_word_machine_computes (decide (lo < 0)) (slackContextWord zero zero) (slackContextWord low high))
  have hSelected := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hHighNeg (pair_output_machine_computes _ _ _ _ _ hReversed hRange))
    (select_framed_word_machine_computes (decide (hi < 0)) (slackContextWord high low)
      (if decide (lo < 0) then slackContextWord zero zero else slackContextWord low high))
  have hWire : (if decide (hi < 0) then slackContextWord high low
      else if decide (lo < 0) then slackContextWord zero zero else slackContextWord low high) =
      slackContextWord (IntervalFraction.ofRat (nonnegativeIntervalEndpoints lo hi).1).wire
        (IntervalFraction.ofRat (nonnegativeIntervalEndpoints lo hi).2).wire := by
    by_cases hHiNeg : hi < 0 <;> by_cases hLoNeg : lo < 0 <;>
      simp [nonnegativeIntervalEndpoints, hHiNeg, hLoNeg, low, high, zero, interval_fraction_of_neg]
  rw [hWire] at hSelected
  exact pair_output_machine_computes _ _ _ _ _ hHighNeg hSelected

private noncomputable def binarySignedIntervalFirstDescentMachine : PolyMachine :=
  composePolyMachines binarySignedIntervalInputMachine (framePolyMachine binaryIntervalDescentMachine true)

/-- Prepare the signs and execute the first Euclidean reduction from the
canonical rational endpoint words produced by the objective search. -/
private theorem binary_signed_interval_first_descent_machine_computes (lo hi : ℚ) :
    let endpoints := nonnegativeIntervalEndpoints lo hi
    binarySignedIntervalFirstDescentMachine.computes (slackContextWord (ratWord lo) (ratWord hi))
      (slackContextWord [decide (hi < 0)] (intervalDescentWord (.ofRat endpoints.1) (.ofRat endpoints.2))) := by
  let endpoints := nonnegativeIntervalEndpoints lo hi
  exact compose_poly_machines_computes _ _ _ _ _ (binary_signed_interval_input_machine_computes lo hi)
    (frame_machine_maps_payload _ _ _ _
      (binary_interval_descent_machine_computes (.ofRat endpoints.1) (.ofRat endpoints.2) endpoints.1.pos endpoints.2.pos))

end BoundedWeights.ExactLP
