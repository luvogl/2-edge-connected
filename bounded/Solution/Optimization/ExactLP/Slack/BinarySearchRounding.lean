module

public import Solution.Optimization.ExactLP.Slack.BinaryBoundarySearch
public import Solution.Optimization.ExactLP.Slack.BinaryRationalArithmetic
import all Solution.Optimization.ExactLP.Slack.BinaryBoundarySearch
import all Solution.Optimization.ExactLP.Slack.BinaryRationalArithmetic
import Solution.Optimization.ExactLP.Imports
import Mathlib.Data.Nat.Sqrt

/-! # Polynomial-time binary searches for quotients and their square roots -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private theorem binary_search_floor_quotient (num den : ℕ) (hDen : 0 < den) (width : ℕ)
    (hNum : num < 2 ^ width) :
    binarySearchBoundary (fun trial => decide (trial * den ≤ num)) width 0 = num / den := by
  let r := binarySearchBoundary (fun trial => decide (trial * den ≤ num)) width 0
  have hTop : num < (2 ^ width) * den :=
    hNum.trans_le (Nat.le_mul_of_pos_right _ hDen)
  have hNot : decide ((0 + 2 ^ width) * den ≤ num) = false := by
    rw [Nat.zero_add, decide_eq_false_iff_not]
    exact hTop.not_ge
  obtain ⟨_, _, hLow, hHigh⟩ :=
    binary_search_boundary_spec (fun trial => decide (trial * den ≤ num)) width 0 (by simp) hNot
  have h1 : r * den ≤ num := of_decide_eq_true hLow
  have h2 : num < (r + 1) * den := Nat.lt_of_not_ge (of_decide_eq_false hHigh)
  exact le_antisymm ((Nat.le_div_iff_mul_le hDen).2 h1)
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hDen).2 h2))

private theorem binary_search_floor_sqrt_quotient (num den : ℕ) (hDen : 0 < den) (width : ℕ)
    (hNum : num < 2 ^ width) :
    binarySearchBoundary (fun trial => decide (trial ^ 2 * den ≤ num)) width 0 = (num / den).sqrt := by
  let r := binarySearchBoundary (fun trial => decide (trial ^ 2 * den ≤ num)) width 0
  have hPow : (2 : ℕ) ^ width ≤ ((2 : ℕ) ^ width) ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hTop : num < ((2 : ℕ) ^ width) ^ 2 * den :=
    hNum.trans_le (hPow.trans (Nat.le_mul_of_pos_right _ hDen))
  have hNot : decide ((0 + 2 ^ width) ^ 2 * den ≤ num) = false := by
    rw [Nat.zero_add, decide_eq_false_iff_not]
    exact hTop.not_ge
  obtain ⟨_, _, hLow, hHigh⟩ :=
    binary_search_boundary_spec (fun trial => decide (trial ^ 2 * den ≤ num)) width 0 (by simp) hNot
  have h1 : r ^ 2 * den ≤ num := of_decide_eq_true hLow
  have h2 : num < (r + 1) ^ 2 * den := Nat.lt_of_not_ge (of_decide_eq_false hHigh)
  exact le_antisymm (Nat.le_sqrt'.2 ((Nat.le_div_iff_mul_le hDen).2 h1))
    (Nat.le_of_lt_succ (Nat.sqrt_lt'.2 ((Nat.div_lt_iff_lt_mul hDen).2 h2)))

private def binaryQuotientTest (square : Bool) (num den trial : ℕ) : Bool :=
  decide ((if square then trial ^ 2 else trial) * den ≤ num)

private noncomputable def binaryTrialPowerMachine (square : Bool) : PolyMachine :=
  if square then
    composePolyMachines (pairOutputMachine keepFrameContextMachine keepFrameContextMachine) binaryMultiplicationMachine
  else keepFrameContextMachine

private theorem binary_trial_power_machine_computes (square : Bool) (trial context : Word) :
    ∃ digits : Word, binaryWordValue digits = (if square then binaryWordValue trial ^ 2 else binaryWordValue trial) ∧
      (binaryTrialPowerMachine square).computes (slackContextWord trial context) digits := by
  have hTrial := keep_frame_context_machine_computes trial context
  cases square
  · exact ⟨trial, rfl, hTrial⟩
  · obtain ⟨product, _, hValue, hRun⟩ := binary_multiplication_machine_computes trial trial
    exact ⟨product, by simpa only [ite_true, pow_two] using hValue,
      compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hTrial hTrial) hRun⟩

private noncomputable def binaryQuotientTestMachine (square : Bool) : PolyMachine :=
  let numerator := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let denominator := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let product := composePolyMachines (pairOutputMachine (binaryTrialPowerMachine square) denominator)
    binaryMultiplicationMachine
  let exceeds := composePolyMachines (pairOutputMachine numerator product) binaryLessMachine
  composePolyMachines exceeds complementBinaryWordMachine

private theorem binary_quotient_test_machine_computes (square : Bool) (trial num den : Word) :
    (binaryQuotientTestMachine square).computes (slackContextWord trial (slackContextWord num den))
      [binaryQuotientTest square (binaryWordValue num) (binaryWordValue den) (binaryWordValue trial)] := by
  let context := slackContextWord num den
  obtain ⟨power, hPowerValue, hPower⟩ := binary_trial_power_machine_computes square trial context
  obtain ⟨product, _, hProductValue, hProduct⟩ := binary_multiplication_machine_computes power den
  have hContext := take_frame_payload_computes trial context
  have hNum := compose_poly_machines_computes _ _ _ _ _ hContext (keep_frame_context_machine_computes num den)
  have hDen := compose_poly_machines_computes _ _ _ _ _ hContext (take_frame_payload_computes num den)
  have hEstimate := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hPower hDen) hProduct
  have hLess := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hNum hEstimate) (binary_less_machine_computes num product)
  let exceeds := decide (binaryWordValue num < binaryWordValue product)
  have hNot : (!exceeds) =
      binaryQuotientTest square (binaryWordValue num) (binaryWordValue den) (binaryWordValue trial) := by
    apply Bool.eq_iff_iff.mpr
    simp only [exceeds, Bool.not_eq_true', decide_eq_false_iff_not, binaryQuotientTest, decide_eq_true_eq,
      not_lt, hProductValue, hPowerValue]
  have hComplement := complement_binary_word_machine_computes [exceeds]
  change complementBinaryWordMachine.computes [exceeds] [!exceeds] at hComplement
  rw [hNot] at hComplement
  exact compose_poly_machines_computes _ _ _ _ _ hLess hComplement

private noncomputable def binaryFloorQuotientMachine (squareRoot : Bool) : PolyMachine :=
  let width := composePolyMachines keepFrameContextMachine unaryLengthMachine
  let operands := mapWordMachine (fun b => [b]) []
  composePolyMachines (pairOutputMachine width operands)
    (binaryBoundarySearchMachine (binaryQuotientTestMachine squareRoot))

/-- A polynomial-time machine computes either the floor of an unsigned
quotient or the floor of its square root, using one comparison per input bit. -/
private theorem binary_floor_quotient_machine_computes (squareRoot : Bool) (num den : Word)
    (hDen : 0 < binaryWordValue den) :
    ∃ digits : Word, digits.length = num.length ∧
      binaryWordValue digits =
        (if squareRoot then (binaryWordValue num / binaryWordValue den).sqrt
        else binaryWordValue num / binaryWordValue den) ∧
      (binaryFloorQuotientMachine squareRoot).computes (slackContextWord num den) digits := by
  let input := slackContextWord num den
  let test := binaryQuotientTest squareRoot (binaryWordValue num) (binaryWordValue den)
  have hWidth := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes num den) (unary_length_machine_computes num)
  have hInput := map_word_machine_computes (fun b => [b]) [] input
  rw [List.flatMap_singleton', List.append_nil] at hInput
  obtain ⟨digits, hLength, hValue, hRun⟩ := binary_boundary_search_machine_computes
    (binaryQuotientTestMachine squareRoot) test num.length input
    (fun trial => binary_quotient_test_machine_computes squareRoot trial num den)
  refine ⟨digits, hLength, ?_, compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hWidth hInput) hRun⟩
  rw [hValue]
  have hNum := binary_word_value_lt_pow num
  cases squareRoot
  · exact binary_search_floor_quotient _ _ hDen _ hNum
  · exact binary_search_floor_sqrt_quotient _ _ hDen _ hNum

end BoundedWeights.ExactLP
