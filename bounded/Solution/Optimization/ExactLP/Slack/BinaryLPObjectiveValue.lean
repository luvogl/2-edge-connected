module

public import Solution.Optimization.ExactLP.Slack.BinaryIntervalRecovery
public import Solution.Optimization.ExactLP.Slack.BinarySignedInterval
import all Solution.Optimization.ExactLP.Slack.BinaryIntervalRecovery
import all Solution.Optimization.ExactLP.Slack.BinarySignedInterval
import Solution.Optimization.ExactLP.Imports

/-! # Computing an LP's exact rational objective value -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private theorem nonnegative_interval_endpoints_valid (lo hi : ℚ) (hOrder : lo ≤ hi) :
    let endpoints := nonnegativeIntervalEndpoints lo hi
    0 ≤ endpoints.1 ∧ endpoints.1 ≤ endpoints.2 := by
  by_cases hHi : hi < 0
  · simpa only [nonnegativeIntervalEndpoints, ite_eq_left hHi] using
      And.intro (neg_nonneg.mpr hHi.le) (neg_le_neg hOrder)
  · by_cases hLo : lo < 0
    · simp only [nonnegativeIntervalEndpoints, ite_eq_right hHi, ite_eq_left hLo, le_refl, and_self]
    · simpa only [nonnegativeIntervalEndpoints, ite_eq_right hHi, ite_eq_right hLo] using
        And.intro (le_of_not_gt hLo) hOrder

private theorem signed_interval_trace_on_prepared_endpoints (lo hi : ℚ) (hOrder : lo ≤ hi)
    {sign : Bool} {steps : ℕ} {result : IntervalFraction} (h : SignedIntervalFractionTrace lo hi sign steps result) :
    let endpoints := nonnegativeIntervalEndpoints lo hi
    sign = decide (hi < 0) ∧ ∃ count, IntervalFractionTrace (.ofRat endpoints.1) (.ofRat endpoints.2) count result := by
  have witness {a b q : IntervalFraction} {k : ℕ} (proof : IntervalFractionTrace a b k q) :
      ∃ count, IntervalFractionTrace a b count q := ⟨k, proof⟩
  cases h with
  | nonnegative hLo proof =>
    have hHi := not_lt_of_ge (hLo.trans hOrder)
    have hLo' := not_lt_of_ge hLo
    refine ⟨(decide_eq_false hHi).symm, ?_⟩
    simpa only [nonnegativeIntervalEndpoints, ite_eq_right hHi, ite_eq_right hLo'] using witness proof
  | negative hHi proof =>
    exact ⟨(decide_eq_true hHi).symm, by simpa only [nonnegativeIntervalEndpoints, ite_eq_left hHi] using witness proof⟩
  | zero hLo hHi =>
    have hn := not_lt_of_ge hHi
    have hZero : IntervalFractionTrace (IntervalFraction.ofRat 0) (IntervalFraction.ofRat 0) 1 ⟨0, 1⟩ :=
      .leftInteger _ _ rfl
    exact ⟨(decide_eq_false hn).symm, 1, by
      simpa only [nonnegativeIntervalEndpoints, ite_eq_right hn, ite_eq_left hLo] using hZero⟩

private noncomputable def binaryRecoveredRationalWordMachine : PolyMachine :=
  let result := takeFramePayloadMachine
  let numerator := composePolyMachines (composePolyMachines result keepFrameContextMachine) batchEntryMachine
  let denominator := composePolyMachines (composePolyMachines result takeFramePayloadMachine) batchEntryMachine
  concatenateOutputsMachine keepFrameContextMachine (concatenateOutputsMachine numerator denominator)

private theorem binary_recovered_rational_word_machine_computes (t : ℚ) (result : IntervalFraction) (sign : Bool)
    (hSign : sign = decide (t < 0)) (hNum : result.num = t.num.natAbs) (hDen : result.den = t.den) :
    binaryRecoveredRationalWordMachine.computes (slackContextWord [sign] result.wire) (ratWord t) := by
  let num := Computability.encodeNat result.num
  let den := Computability.encodeNat result.den
  have hKeep := keep_frame_context_machine_computes [sign] result.wire
  have hResult := take_frame_payload_computes [sign] result.wire
  have hNumerator := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hResult (keep_frame_context_machine_computes num den))
    (batch_entry_machine_computes num)
  have hDenominator := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hResult (take_frame_payload_computes num den))
    (batch_entry_machine_computes den)
  have hRun := concatenate_outputs_machine_computes hKeep (concatenate_outputs_machine_computes hNumerator hDenominator)
  have hNegative : decide (t < 0) = decide (t.num < 0) :=
    Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, ← not_le, Rat.num_nonneg])
  have hWire : [sign] ++ (batchEntryWord num ++ batchEntryWord den) = ratWord t := by
    simp only [ratWord, intWord, natWord, batchEntryWord, hSign, hNegative, num, den, hNum, hDen,
      List.append_assoc, List.cons_append, List.nil_append]
  rwa [hWire] at hRun

private noncomputable def binarySignedIntervalRecoverMachine : PolyMachine :=
  composePolyMachines (composePolyMachines binarySignedIntervalInputMachine (framePolyMachine binaryIntervalRecoverMachine true))
    binaryRecoveredRationalWordMachine

/-- When a bracket isolates one fraction within its denominator bound, emit
the canonical signed word of that fraction. -/
private theorem binary_signed_interval_recover_machine_computes (lo hi t : ℚ) (bound : ℕ)
    (hLo : lo ≤ t) (hHi : t ≤ hi) (hBound : t.den ≤ bound)
    (hUnique : ∀ q : ℚ, q.den ≤ bound → lo ≤ q → q ≤ hi → q = t) :
    binarySignedIntervalRecoverMachine.computes (slackContextWord (ratWord lo) (ratWord hi)) (ratWord t) := by
  let endpoints := nonnegativeIntervalEndpoints lo hi
  let a := IntervalFraction.ofRat endpoints.1
  let b := IntervalFraction.ofRat endpoints.2
  have hOrder := hLo.trans hHi
  obtain ⟨sign, steps, result, _, hTrace, hSign, hNum, hDen⟩ := signed_interval_recovery_exact lo hi t bound hLo hHi hBound hUnique
  obtain ⟨hSignInput, count, hPreparedTrace⟩ := signed_interval_trace_on_prepared_endpoints lo hi hOrder hTrace
  obtain ⟨hA, hEndpoints⟩ := nonnegative_interval_endpoints_valid lo hi hOrder
  have hB : 0 ≤ endpoints.2 := hA.trans hEndpoints
  have hPreparedOrder : a.value ≤ b.value := by
    change (IntervalFraction.ofRat endpoints.1).value ≤ (IntervalFraction.ofRat endpoints.2).value
    rwa [interval_fraction_of_rat_value _ hA, interval_fraction_of_rat_value _ hB]
  have hRecover := binary_interval_recover_machine_computes a b endpoints.1.pos endpoints.2.pos hPreparedOrder hPreparedTrace
  have hInput := binary_signed_interval_input_machine_computes lo hi
  dsimp only at hInput
  rw [← hSignInput] at hInput
  have hRecovered := frame_machine_maps_payload binaryIntervalRecoverMachine [sign] _ _ hRecover
  exact compose_poly_machines_computes _ _ _ _ _ (compose_poly_machines_computes _ _ _ _ _ hInput hRecovered)
    (binary_recovered_rational_word_machine_computes t result sign hSign hNum hDen)

private noncomputable def lpObjectiveValueMachine : PolyMachine :=
  composePolyMachines lpObjectiveBracketMachine binarySignedIntervalRecoverMachine

/-- Return the exact optimal objective value as a canonical rational word
from the original encoded bounded feasible LP. -/
private theorem lp_objective_value_machine_computes (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (hb : ListedLPBounded lp) (hf : ∃ values, ListedLPFeasible lp values) :
    ∃ optimum, ListedLPOptimal lp optimum ∧
      lpObjectiveValueMachine.computes (listedLPWord lp) (ratWord (listedDot lp.1 optimum)) := by
  obtain ⟨optimum, lo, hi, hOpt, hBracket, hBound, hLo, hHi, _, hUnique⟩ := lp_objective_bracket_machine_computes lp hr hb hf
  exact ⟨optimum, hOpt, compose_poly_machines_computes _ _ _ _ _ hBracket
    (binary_signed_interval_recover_machine_computes lo hi (listedDot lp.1 optimum) _ hLo hHi.le hBound hUnique)⟩

end BoundedWeights.ExactLP
