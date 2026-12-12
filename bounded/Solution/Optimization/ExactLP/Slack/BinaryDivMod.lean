module

public import Solution.Optimization.ExactLP.Slack.BinaryCanonicalWords
public import Solution.Optimization.ExactLP.Slack.BinarySearchRounding
import all Solution.Optimization.ExactLP.Slack.BinaryCanonicalWords
import all Solution.Optimization.ExactLP.Slack.BinarySearchRounding
import Solution.Optimization.ExactLP.Imports

/-! # Exact quotient and remainder on encoded natural numbers -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private noncomputable def binaryCanonicalQuotientMachine : PolyMachine :=
  composePolyMachines (binaryFloorQuotientMachine false) canonicalBinaryDigitsMachine

private theorem binary_canonical_quotient_machine_computes (num den : Word) (hDen : 0 < binaryWordValue den) :
    binaryCanonicalQuotientMachine.computes (slackContextWord num den)
      (Computability.encodeNat (binaryWordValue num / binaryWordValue den)) := by
  obtain ⟨digits, _, hValue, hCompute⟩ := binary_floor_quotient_machine_computes false num den hDen
  simp only [Bool.false_eq_true, ite_false] at hValue
  have hCanonical := canonical_binary_digits_machine_computes digits
  rw [hValue] at hCanonical
  exact compose_poly_machines_computes _ _ _ _ _ hCompute hCanonical

private noncomputable def binaryDivModMachine : PolyMachine :=
  let product := composePolyMachines (pairOutputMachine binaryCanonicalQuotientMachine takeFramePayloadMachine)
    binaryMultiplicationMachine
  let remainder := composePolyMachines (pairOutputMachine keepFrameContextMachine product)
    (composePolyMachines binaryWordSubtractionMachine canonicalBinaryDigitsMachine)
  pairOutputMachine binaryCanonicalQuotientMachine remainder

/-- Return both outputs canonically, so repeated Euclidean steps keep their
encoded field lengths bounded by the initial bit lengths. -/
private theorem binary_div_mod_machine_computes (num den : Word) (hDen : 0 < binaryWordValue den) :
    binaryDivModMachine.computes (slackContextWord num den)
      (slackContextWord (Computability.encodeNat (binaryWordValue num / binaryWordValue den))
        (Computability.encodeNat (binaryWordValue num % binaryWordValue den))) := by
  let a := binaryWordValue num
  let b := binaryWordValue den
  let quotient := Computability.encodeNat (a / b)
  have hQuotient := binary_canonical_quotient_machine_computes num den hDen
  obtain ⟨product, _, hValue, hProduct⟩ := binary_multiplication_machine_computes quotient den
  simp only [quotient, binary_word_value_encode] at hValue
  have hValue' : binaryWordValue product = a / b * b := hValue
  have hMul := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hQuotient (take_frame_payload_computes num den)) hProduct
  obtain ⟨digits, _, hDiff, hSubtract⟩ := binary_word_subtraction_machine_computes num product
  have hLe : binaryWordValue product ≤ binaryWordValue num := by rw [hValue']; exact Nat.div_mul_le_self _ _
  have hRemainder : binaryWordValue digits = a % b := by
    rw [hDiff hLe, hValue', Nat.mod_eq_sub_div_mul]
  have hCanonical := canonical_binary_digits_machine_computes digits
  rw [hRemainder] at hCanonical
  have hRem := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (keep_frame_context_machine_computes num den) hMul)
    (compose_poly_machines_computes _ _ _ _ _ hSubtract hCanonical)
  exact pair_output_machine_computes _ _ _ _ _ hQuotient hRem

end BoundedWeights.ExactLP
