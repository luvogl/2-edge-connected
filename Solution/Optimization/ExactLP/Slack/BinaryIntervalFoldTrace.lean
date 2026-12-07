module

public import Solution.Optimization.ExactLP.Slack.BinaryIntervalFoldStep
import all Solution.Optimization.ExactLP.Slack.BinaryIntervalFoldStep
import Solution.Optimization.ExactLP.Imports

/-! # The bounded execution trace for Euclidean reconstruction -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def intervalFoldWidth (bits : ℕ) : ℕ := 54 * bits + 33

private theorem interval_fraction_wire_length_le (q : IntervalFraction) (bits : ℕ) (h : q.fits bits) :
    q.wire.length ≤ 3 * bits + 1 := by
  have hn := Nat.size_le.mpr h.1
  have hd := Nat.size_le.mpr h.2
  simp only [IntervalFraction.wire, slack_context_word_length, encode_nat_length]
  omega

private theorem interval_state_fits (done : Bool) (lo hi : IntervalFraction) (m : IntervalTransform) (bits : ℕ)
    (hlo : lo.fits bits) (hhi : hi.fits bits) (hm : m.fits bits) :
    (slackContextWord (intervalStateWord done lo hi m) []).length ≤ intervalFoldWidth bits := by
  have hL := interval_fraction_wire_length_le lo bits hlo
  have hH := interval_fraction_wire_length_le hi bits hhi
  have hT := interval_fraction_wire_length_le m.top bits hm.1
  have hB := interval_fraction_wire_length_le m.bottom bits hm.2
  simp only [intervalStateWord, IntervalTransform.wire, slack_context_word_length, List.length_nil,
    List.length_singleton, intervalFoldWidth]
  omega

private theorem interval_fold_holds_finished (width fuel : ℕ) (lo hi : IntervalFraction) (m : IntervalTransform)
    (hl : 0 < lo.den) (hh : 0 < hi.den) (hFit : (slackContextWord (intervalStateWord true lo hi m) []).length ≤ width) :
    let state := paddedFramedWord width (intervalStateWord true lo hi m)
    WidthPreservingWordFold binaryIntervalFoldStepMachine state (List.replicate fuel ([] : Word)) state := by
  let state := paddedFramedWord width (intervalStateWord true lo hi m)
  have hStep : binaryIntervalFoldStepMachine.computes (slackContextWord state []) state :=
    binary_interval_fold_step_machine_computes width true lo hi m hl hh hFit
  induction fuel with
  | zero => exact .nil _
  | succ fuel ih =>
    rw [List.replicate_succ]
    exact .cons hStep rfl ih

private theorem interval_fold_terminating_trace (bits fuel k : ℕ) (lo hi : IntervalFraction) (m : IntervalTransform)
    (hl : 0 < lo.den) (hh : 0 < hi.den) (hlo : lo.fits bits) (hhi : hi.fits bits)
    (hm : m.fits bits) (hResult : (m.act ⟨k, 1⟩).fits bits)
    (hStop : intervalDescentStop lo hi = true) (hK : intervalDescentInteger lo hi = k) :
    let width := intervalFoldWidth bits
    let terminal := intervalStateWord true lo hi (m.extend k)
    (slackContextWord terminal []).length ≤ width ∧
      WidthPreservingWordFold binaryIntervalFoldStepMachine
        (paddedFramedWord width (intervalStateWord false lo hi m)) (List.replicate (fuel + 1) ([] : Word))
        (paddedFramedWord width terminal) := by
  let width := intervalFoldWidth bits
  let terminal := intervalStateWord true lo hi (m.extend k)
  have hFit := interval_state_fits true lo hi (m.extend k) bits hlo hhi (interval_transform_fits_extend_integer m k bits hm hResult)
  have hStep := binary_interval_fold_step_machine_computes width false lo hi m hl hh
    (interval_state_fits false lo hi m bits hlo hhi hm)
  have hWord : intervalNextStateWord false lo hi m = terminal := by
    simp only [intervalNextStateWord, Bool.false_eq_true, ite_false, hStop, hK, ite_true, terminal]
  rw [hWord] at hStep
  refine ⟨hFit, ?_⟩
  rw [List.replicate_succ]
  apply WordFoldTrace.cons hStep
  · simp only [paddedFramedWord, resized_binary_word_length]
  · exact interval_fold_holds_finished width fuel lo hi (m.extend k) hl hh hFit

/-- The encoded loop follows the Euclidean trace, then holds the final
transformation for the unused steps. Every accumulator has the same width. -/
private theorem interval_fold_trace {lo hi result : IntervalFraction} {steps : ℕ}
    (trace : IntervalFractionTrace lo hi steps result) (bits fuel : ℕ)
    (hFuel : steps ≤ fuel) (hl : 0 < lo.den) (hh : 0 < hi.den) (hOrder : lo.value ≤ hi.value)
    (hlo : lo.fits bits) (hhi : hi.fits bits) (m : IntervalTransform)
    (hm : m.fits bits) (hResult : (m.act result).fits bits) :
    let width := intervalFoldWidth bits
    ∃ (finalLo finalHi : IntervalFraction) (final : IntervalTransform),
      final.column = m.act result ∧
      (slackContextWord (intervalStateWord true finalLo finalHi final) []).length ≤ width ∧
      WidthPreservingWordFold binaryIntervalFoldStepMachine
        (paddedFramedWord width (intervalStateWord false lo hi m)) (List.replicate fuel ([] : Word))
        (paddedFramedWord width (intervalStateWord true finalLo finalHi final)) := by
  let width := intervalFoldWidth bits
  induction trace generalizing m fuel with
  | leftInteger lo hi hz =>
    obtain ⟨remaining, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    have hStop : intervalDescentStop lo hi = true := by simp [intervalDescentStop, hz]
    have hK : intervalDescentInteger lo hi = lo.whole := by simp [intervalDescentInteger, hz]
    obtain ⟨hf, hTrace⟩ := interval_fold_terminating_trace bits remaining lo.whole lo hi m hl hh hlo hhi hm hResult hStop hK
    exact ⟨lo, hi, m.extend lo.whole, (interval_transform_act_integer m lo.whole).symm, hf, hTrace⟩
  | nextInteger lo hi hn hNext =>
    obtain ⟨remaining, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    have hStop : intervalDescentStop lo hi = true := by simp [intervalDescentStop, hn, hNext]
    have hK : intervalDescentInteger lo hi = lo.whole + 1 := by simp [intervalDescentInteger, hn, hNext]
    obtain ⟨hf, hTrace⟩ := interval_fold_terminating_trace bits remaining (lo.whole + 1) lo hi m hl hh hlo hhi hm hResult hStop hK
    exact ⟨lo, hi, m.extend (lo.whole + 1), (interval_transform_act_integer m (lo.whole + 1)).symm, hf, hTrace⟩
  | @invert lo hi steps q hn he tail ih =>
    obtain ⟨remaining, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    let next := m.extend lo.whole
    have hp : 0 < lo.remainder := Nat.pos_of_ne_zero hn
    obtain ⟨hq, hNextOrder⟩ := interval_fraction_inverted_order lo hi hl hh hp he hOrder
    have hCorrect := interval_fraction_trace_correct tail hq hp hNextOrder
    have hValuePos : 0 < hi.invertRemainder.value := by
      change 0 < (hi.den : ℚ) / (hi.remainder : ℚ)
      positivity
    have hNumPos := interval_fraction_value_pos_num q (hValuePos.trans_le hCorrect.lower)
    have hNextResult : (next.act q).fits bits := by
      rw [← interval_transform_act_prepend]
      exact hResult
    have hFit := interval_transform_fits_of_act next q bits hNumPos hCorrect.positive hNextResult
    obtain ⟨finalLo, finalHi, final, hColumn, hf, hTrace⟩ := ih remaining (by omega) hq hp hNextOrder
      (interval_fraction_inverted_fits hi bits hh hhi) (interval_fraction_inverted_fits lo bits hl hlo) next hFit hNextResult
    have hStep := binary_interval_fold_step_machine_computes width false lo hi m hl hh (interval_state_fits false lo hi m bits hlo hhi hm)
    have hStepWire : intervalNextStateWord false lo hi m =
        intervalStateWord false hi.invertRemainder lo.invertRemainder next := by
      simp [intervalNextStateWord, intervalDescentStop, intervalDescentInteger, hn, he, next]
    rw [hStepWire] at hStep
    refine ⟨finalLo, finalHi, final, hColumn.trans (interval_transform_act_prepend m q lo.whole).symm, hf, ?_⟩
    rw [List.replicate_succ]
    exact .cons hStep (by simp only [paddedFramedWord, resized_binary_word_length, width]) hTrace

end BoundedWeights.ExactLP
