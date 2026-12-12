module

public import Solution.Machines.BinaryPairs
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.WordTransforms

/-! Add two binary words using the paired carry scan.

Adapted from `forest-augmentation/Solution/Machines/BinaryAddition.lean` at revision `ff10561`.
-/

public section
set_option autoImplicit false

namespace BoundedWeights

private noncomputable def prependBit (b : Bool) : Machine :=
  (Machine.reverseAppend [b]).compose (Machine.reverseAppend [])

private lemma runs_prependBit (b : Bool) (w : Word) :
    (prependBit b).runs w (b :: w) := by
  have h := Machine.runs_reverseAppend [] (w.reverse ++ [b])
  rw [List.reverse_append,List.reverse_singleton,List.reverse_reverse,List.append_nil,List.singleton_append] at h
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_reverseAppend [b] w) h

private def binaryPairedSum (pairs : List (Bool × Bool)) : Word :=
  (multiplyBitPairs true false false (pairs ++ [(false, false)])).map Prod.fst

private noncomputable def binaryPairedAdditionMachine : Machine :=
  let pad := Machine.mapWord (fun b => [b]) [false, false]
  let active := Machine.compose pad (prependBit true)
  let add := Machine.compose active (binaryPairMachine false)
  Machine.compose add (binaryPairMachine true)

private theorem binary_paired_sum_length (pairs : List (Bool × Bool)) :
    (binaryPairedSum pairs).length = pairs.length + 1 := by
  simp only [binaryPairedSum, List.length_map, multiply_bit_pairs_length, List.length_append, List.length_cons,
    List.length_nil, Nat.zero_add]

private theorem binary_paired_sum_value (pairs : List (Bool × Bool)) :
    binaryValue (binaryPairedSum pairs) =
      binaryValue (pairs.map Prod.fst) + binaryValue (pairs.map Prod.snd) := by
  let padded := pairs ++ [(false, false)]
  obtain ⟨carry, _, hAdd, _⟩ := multiply_bit_pairs_values true false false padded
  have hFst : binaryValue (padded.map Prod.fst) = binaryValue (pairs.map Prod.fst) := by
    simpa only [padded, List.map_append, List.map_cons, List.map_nil, Prod.fst,
      List.replicate_succ, List.replicate_zero] using binary_word_value_padding (pairs.map Prod.fst) 1
  have hSnd : binaryValue (padded.map Prod.snd) = binaryValue (pairs.map Prod.snd) := by
    simpa only [padded, List.map_append, List.map_cons, List.map_nil, Prod.snd,
      List.replicate_succ, List.replicate_zero] using binary_word_value_padding (pairs.map Prod.snd) 1
  have hSmall : binaryValue (pairs.map Prod.fst) + binaryValue (pairs.map Prod.snd) <
      2 ^ padded.length := by
    have hL := binary_word_value_lt_pow (pairs.map Prod.fst)
    have hR := binary_word_value_lt_pow (pairs.map Prod.snd)
    simp only [List.length_map] at hL hR
    simp only [padded, List.length_append, List.length_cons, List.length_nil, Nat.zero_add, pow_succ']
    omega
  change binaryValue (binaryPairedSum pairs) + 2 ^ padded.length * carry.toNat =
    (binaryValue (padded.map Prod.fst) + (if true then binaryValue (padded.map Prod.snd) else 0)) +
      false.toNat at hAdd
  simp only [hFst, hSnd, ite_true, Bool.toNat_false, Nat.add_zero] at hAdd
  cases carry <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at hAdd
  · exact hAdd
  · omega

/-- Both operands occupy the paired input slots. The extra output slot
records any carry from the most significant input pair. -/
private theorem binary_paired_addition_machine_computes (pairs : List (Bool × Bool)) :
    binaryPairedAdditionMachine.runs (binaryPairWord pairs) (binaryPairedSum pairs) := by
  let padded := pairs ++ [(false, false)]
  have hPad := Machine.runs_mapWord (fun b => [b]) [false, false] (binaryPairWord pairs)
  have hEncoded : binaryPairWord padded = binaryPairWord pairs ++ [false, false] := by
    simp [padded, binaryPairWord]
  rw [List.flatMap_singleton', ← hEncoded] at hPad
  have hActive := Machine.runs_compose _ _ _ _ _ hPad
    (runs_prependBit true (binaryPairWord padded))
  have hAdd := Machine.runs_compose _ _ _ _ _ hActive (binary_pair_machine_computes false true padded)
  exact Machine.runs_compose _ _ _ _ _ hAdd
    (extract_binary_pairs_computes (multiplyBitPairs true false false padded))

/-- Add words of the same width, retaining the final carry. -/
noncomputable def Machine.addBinary : Machine := (Machine.pairBinary false).compose binaryPairedAdditionMachine

theorem Machine.runs_addBinary (a b : Word) (h : a.length = b.length) :
    ∃ out : Word, out.length = a.length + 1 ∧ binaryValue out = binaryValue a + binaryValue b ∧
      Machine.addBinary.runs (frameWord a b) out := by
  let pairs := a.zip b
  have hl : pairs.length = a.length := by simp [pairs,List.length_zip,h]
  have ha : pairs.map Prod.fst = a := by simp [pairs,List.map_fst_zip,h]
  have hb : pairs.map Prod.snd = b := by simp [pairs,List.map_snd_zip,h]
  have hp := Machine.runs_pairBinary false a b h
  simp only [Bool.false_eq_true,ite_false,List.map_id'] at hp
  exact ⟨binaryPairedSum pairs,(binary_paired_sum_length pairs).trans (congrArg (·+1) hl),
    by simpa only [ha,hb] using binary_paired_sum_value pairs,
    Machine.runs_compose _ _ _ _ _ hp (binary_paired_addition_machine_computes pairs)⟩

end BoundedWeights
