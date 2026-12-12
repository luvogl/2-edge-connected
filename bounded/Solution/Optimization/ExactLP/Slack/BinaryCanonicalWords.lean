module

public import Solution.Optimization.ExactLP.Slack.BinaryWordResize
public import Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Slack.BinaryWordResize
import all Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import Solution.Optimization.ExactLP.Imports

/-! # Removing zero padding from binary integer fields -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private noncomputable def reverseIndexedBitMachine : PolyMachine :=
  let bits := takeFramePayloadMachine
  let width := composePolyMachines bits unaryLengthMachine
  let skipped := composePolyMachines keepFrameContextMachine (addWordPrefixMachine [true])
  let offset := composePolyMachines (pairOutputMachine skipped width) trimSuffixMachine
  let one := mapWordMachine (fun _ => []) (unaryNatWord 1)
  composePolyMachines (pairOutputMachine offset (pairOutputMachine one bits)) sliceCountedWordMachine

private theorem reverse_indexed_bit_machine_computes (bits : Word) (i : Fin bits.length) :
    reverseIndexedBitMachine.computes (slackContextWord (unaryNatWord i.val) bits)
      [bits.reverse[i.val]'(by rw [List.length_reverse]; exact i.isLt)] := by
  let j := bits.length - 1 - i.val
  have hj : j < bits.length := by dsimp only [j]; omega
  let output := [bits[j]]
  let before := bits.take j
  let after := bits.drop (j + 1)
  have hBits : bits = before ++ (output ++ after) := by
    have h := List.take_append_drop j bits
    rw [List.drop_eq_getElem_cons hj] at h
    exact h.symm
  have hBefore : before.length = j := List.length_take_of_le hj.le
  have hOffset : j + (i.val + 1) = bits.length := by dsimp only [j]; omega
  have hSplit : unaryNatWord j ++ unaryNatWord (i.val + 1) = unaryNatWord bits.length := by
    rw [unary_nat_word_append, hOffset]
  let input := slackContextWord (unaryNatWord i.val) bits
  have hRaw := take_frame_payload_computes (unaryNatWord i.val) bits
  have hIndex := keep_frame_context_machine_computes (unaryNatWord i.val) bits
  have hSkip := add_word_prefix_machine_computes [true] (unaryNatWord i.val)
  change (addWordPrefixMachine [true]).computes (unaryNatWord i.val) (unaryNatWord (i.val + 1)) at hSkip
  have hWidth := compose_poly_machines_computes _ _ _ _ _ hRaw (unary_length_machine_computes bits)
  have hTrim := trim_suffix_machine_computes (unaryNatWord (i.val + 1)) (unaryNatWord j) (unaryNatWord (i.val + 1)) rfl
  rw [hSplit] at hTrim
  have hIndexCount := compose_poly_machines_computes _ _ _ _ _ hIndex hSkip
  have hOff := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hIndexCount hWidth) hTrim
  have hSlice := slice_counted_word_machine_computes before output after
  rw [hBefore, ← hBits] at hSlice
  have hRun := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hOff
    (pair_output_machine_computes _ _ _ _ _ (constant_word_machine_computes input (unaryNatWord 1)) hRaw)) hSlice
  simpa only [reverseIndexedBitMachine, List.getElem_reverse, output, j] using hRun

private noncomputable def reverseBinaryWordMachine : PolyMachine :=
  let copy := mapWordMachine (fun b => [b]) []
  composePolyMachines (pairOutputMachine unaryLengthMachine copy) (unaryIndexedBatchMachine reverseIndexedBitMachine)

private theorem reverse_binary_word_machine_computes (bits : Word) :
    reverseBinaryWordMachine.computes bits bits.reverse := by
  let bit := fun i : Fin bits.length => bits.reverse[i.val]'(by rw [List.length_reverse]; exact i.isLt)
  have hEntries := unary_indexed_batch_machine_computes reverseIndexedBitMachine bits.length bits
    (fun i => [bit i]) (reverse_indexed_bit_machine_computes bits)
  have hCopy := map_word_machine_computes (fun b => [b]) [] bits
  rw [List.flatMap_singleton', List.append_nil] at hCopy
  have hWire : (List.finRange bits.length).flatMap (fun i => [bit i]) = bits.reverse := by
    have hMap : (List.finRange bits.length).map bit = bits.reverse := by
      apply List.ext_getElem
      · simp only [List.length_map, List.length_finRange, List.length_reverse]
      · intro j hj hrev
        simp only [List.getElem_map, List.getElem_finRange, bit, Fin.val_cast]
    rw [← hMap]
    simpa only [List.flatMap_map, Function.comp_def] using List.flatMap_singleton' ((List.finRange bits.length).map bit)
  rw [hWire] at hEntries
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (unary_length_machine_computes bits) hCopy) hEntries

private noncomputable def leadingFalseTicksMachine : PolyMachine :=
  composePolyMachines (mapWordMachine (fun b => [!b]) [false]) unarySelectorTicksMachine

private theorem leading_false_ticks_machine_computes (k : ℕ) (tail : Word)
    (hTail : tail = [] ∨ ∃ after, tail = true :: after) :
    leadingFalseTicksMachine.computes (List.replicate k false ++ tail) (unaryNatWord k) := by
  let bits := List.replicate k false ++ tail
  have hMap := map_word_machine_computes (fun b => [!b]) [false] bits
  have hPrefix : (List.replicate k false).flatMap (fun b => [!b]) = List.replicate k true := by
    simp only [List.flatMap_replicate, Bool.not_false, List.flatten_replicate_singleton]
  have hFrame : bits.flatMap (fun b => [!b]) ++ [false] =
      shoreSelectorIndex k ++ (tail.drop 1).flatMap (fun b => [!b]) ++ (if tail.isEmpty then [] else [false]) := by
    rcases hTail with rfl | ⟨after, rfl⟩ <;>
      simp only [bits, List.flatMap_append, hPrefix, List.flatMap_nil, List.drop_nil,
        List.isEmpty_nil, List.isEmpty_cons, Bool.false_eq_true, ite_true, ite_false, shoreSelectorIndex, List.append_nil,
        List.flatMap_cons, Bool.not_true, List.drop_succ_cons, List.drop_zero, List.append_assoc, List.singleton_append]
  rw [hFrame, List.append_assoc] at hMap
  exact compose_poly_machines_computes _ _ _ _ _ hMap (unary_selector_ticks_machine_computes k _)

private theorem binary_word_value_has_canonical_prefix (bits : Word) :
    bits = Computability.encodeNat (binaryWordValue bits) ++
      List.replicate (bits.length - (binaryWordValue bits).size) false := by
  let value := binaryWordValue bits
  have hSize : value.size ≤ bits.length := Nat.size_le.mpr (binary_word_value_lt_pow bits)
  apply binary_word_eq_of_length_eq_of_value_eq
  · simp only [List.length_append, encode_nat_length, List.length_replicate]
    exact (Nat.add_sub_of_le hSize).symm
  · simp only [binary_word_value_padding, binary_word_value_encode]

private theorem canonical_binary_reverse_starts_true (n : ℕ) :
    (Computability.encodeNat n).reverse = [] ∨ ∃ tail, (Computability.encodeNat n).reverse = true :: tail := by
  cases h : (Computability.encodeNat n).reverse with
  | nil => exact Or.inl rfl
  | cons bit tail =>
    cases bit
    · have hBits : Computability.encodeNat n = tail.reverse ++ [false] := by
        have he := congrArg List.reverse h
        simpa only [List.reverse_reverse, List.reverse_cons] using he
      have hValue : n = binaryWordValue tail.reverse := by
        rw [← binary_word_value_encode n, hBits]
        exact binary_word_value_padding tail.reverse 1
      have hSize : n.size ≤ tail.reverse.length := by rw [hValue]; exact Nat.size_le.mpr (binary_word_value_lt_pow _)
      rw [← encode_nat_length, hBits, List.length_append, List.length_singleton] at hSize
      omega
    · exact Or.inr ⟨tail, rfl⟩

private noncomputable def canonicalBinaryDigitsMachine : PolyMachine :=
  let highZeros := composePolyMachines reverseBinaryWordMachine leadingFalseTicksMachine
  let bits := mapWordMachine (fun b => [b]) []
  composePolyMachines (pairOutputMachine highZeros bits) trimSuffixMachine

/-- Return the canonical little-endian magnitude, even on a padded zero. -/
private theorem canonical_binary_digits_machine_computes (bits : Word) :
    canonicalBinaryDigitsMachine.computes bits (Computability.encodeNat (binaryWordValue bits)) := by
  let value := binaryWordValue bits
  let core := Computability.encodeNat value
  let k := bits.length - value.size
  have hBits : bits = core ++ List.replicate k false := binary_word_value_has_canonical_prefix bits
  have hReverse : bits.reverse = List.replicate k false ++ core.reverse := by
    rw [hBits, List.reverse_append, List.reverse_replicate]
  have hZeros := leading_false_ticks_machine_computes k core.reverse (canonical_binary_reverse_starts_true value)
  rw [← hReverse] at hZeros
  have hCount := compose_poly_machines_computes _ _ _ _ _ (reverse_binary_word_machine_computes bits) hZeros
  have hCopy := map_word_machine_computes (fun b => [b]) [] bits
  rw [List.flatMap_singleton', List.append_nil] at hCopy
  have hTrim := trim_suffix_machine_computes (unaryNatWord k) core (List.replicate k false) (by simp only [unaryNatWord,
    List.length_replicate])
  rw [← hBits] at hTrim
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hCount hCopy) hTrim

end BoundedWeights.ExactLP
