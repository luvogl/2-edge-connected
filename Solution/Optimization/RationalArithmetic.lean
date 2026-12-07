module

public import Solution.Machines.Batch
public import Solution.Machines.Framing
import Solution.Optimization.ExactLPBridge
import all Solution.Optimization.ExactLP.WordEncoding
import all Solution.Optimization.ExactLP.Slack.BinaryRationalArithmetic
import all Solution.Optimization.ExactLP.Slack.BinaryRationalSum
import all Solution.Optimization.ExactLP.Slack.BinaryRationalCanonicalization
import Solution.Machines.Composition
import Solution.Machines.SharedBatches
import Solution.Machines.WordTransforms

/-! Signed rational arithmetic on the shared reduced encoding. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

noncomputable def Machine.addRat : Machine := (ExactLP.canonicalRationalAddSubMachine false).toBoundedMachine
noncomputable def Machine.subtractRat : Machine := (ExactLP.canonicalRationalAddSubMachine true).toBoundedMachine
noncomputable def Machine.multiplyRat : Machine := ExactLP.canonicalRationalMultiplyMachine.toBoundedMachine
noncomputable def Machine.divideRat : Machine := ExactLP.canonicalRationalDivideMachine.toBoundedMachine

theorem Machine.runs_addRat (a b : ℚ) :
    Machine.addRat.runs (frameWord (ratWord a) (ratWord b)) (ratWord (a+b)) := by
  have h := (ExactLP.canonicalRationalAddSubMachine false).runs_toBoundedMachine
    (ExactLP.canonical_rational_add_sub_machine_computes false a b)
  simpa only [Machine.addRat,ExactLP.slackContextWord,frameWord,ExactLP.ratWord_eq,Bool.false_eq_true,ite_false] using h

theorem Machine.runs_subtractRat (a b : ℚ) :
    Machine.subtractRat.runs (frameWord (ratWord a) (ratWord b)) (ratWord (a-b)) := by
  have h := (ExactLP.canonicalRationalAddSubMachine true).runs_toBoundedMachine
    (ExactLP.canonical_rational_add_sub_machine_computes true a b)
  simpa only [Machine.subtractRat,ExactLP.slackContextWord,frameWord,ExactLP.ratWord_eq,ite_true] using h

theorem Machine.runs_multiplyRat (a b : ℚ) :
    Machine.multiplyRat.runs (frameWord (ratWord a) (ratWord b)) (ratWord (a*b)) := by
  simpa only [Machine.multiplyRat,ExactLP.slackContextWord,frameWord,ExactLP.ratWord_eq] using ExactLP.canonicalRationalMultiplyMachine.runs_toBoundedMachine
    (ExactLP.canonical_rational_multiply_machine_computes a b)

theorem Machine.runs_divideRat (a b : ℚ) (hb : b ≠ 0) :
    Machine.divideRat.runs (frameWord (ratWord a) (ratWord b)) (ratWord (a/b)) := by
  simpa only [Machine.divideRat,ExactLP.slackContextWord,frameWord,ExactLP.ratWord_eq] using ExactLP.canonicalRationalDivideMachine.runs_toBoundedMachine
    (ExactLP.canonical_rational_divide_machine_computes a b hb)

private noncomputable def frameBinaryRat : Machine :=
  ExactLP.binaryRationalWordOfRatMachine.toBoundedMachine.compose Machine.frameEntry

private lemma runs_frameBinaryRat (q : ℚ) :
    frameBinaryRat.runs (ratWord q) (batchEntryWord (ExactLP.binaryRationalWordOfRat q).wire) := by
  have h := ExactLP.binaryRationalWordOfRatMachine.runs_toBoundedMachine (ExactLP.binary_rational_word_of_rat_machine_computes q [])
  simp only [ExactLP.ratWord_eq,List.append_nil] at h
  exact Machine.runs_compose _ _ _ _ _ h (by
    simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry (ExactLP.binaryRationalWordOfRat q).wire)

noncomputable def Machine.sumRat : Machine :=
  (Machine.batch frameBinaryRat).compose
    (ExactLP.binaryRationalSumMachine.toBoundedMachine.compose ExactLP.canonicalBinaryRationalMachine.toBoundedMachine)

theorem Machine.runs_sumRat (qs : List ℚ) :
    Machine.sumRat.runs (wordBatch (qs.map ratWord)) (ratWord qs.sum) := by
  let terms := qs.map ExactLP.binaryRationalWordOfRat
  have hb := Machine.runs_batch_map frameBinaryRat qs ratWord (fun q => batchEntryWord (ExactLP.binaryRationalWordOfRat q).wire)
    (fun q _ => runs_frameBinaryRat q)
  have he : qs.flatMap (fun q => batchEntryWord (ExactLP.binaryRationalWordOfRat q).wire) =
      ExactLP.wordBatch (terms.map ExactLP.BinaryRationalWord.wire) := by
    simp only [ExactLP.wordBatch,terms,List.map_map,List.flatMap_map,Function.comp_def]
    rfl
  rw [he] at hb
  have hv (q : ExactLP.BinaryRationalWord) (hq : q ∈ terms) : q.valid := by
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hq
    exact ExactLP.binary_rational_word_of_rat_valid r
  obtain ⟨total,hValid,hValue,hSum⟩ := ExactLP.binary_rational_sum_machine_computes terms hv
  have hCanon := ExactLP.canonicalBinaryRationalMachine.runs_toBoundedMachine
    (ExactLP.canonical_binary_rational_machine_computes total hValid)
  have hs : total.value = qs.sum := by
    simp only [terms,List.map_map,Function.comp_def,ExactLP.binary_rational_word_of_rat_value] at hValue
    rwa [show (fun x : ℚ => x) = id from rfl,List.map_id] at hValue
  rw [ExactLP.ratWord_eq,hs] at hCanon
  exact Machine.runs_compose _ _ _ _ _ hb
    (Machine.runs_compose _ _ _ _ _ (ExactLP.binaryRationalSumMachine.runs_toBoundedMachine hSum) hCanon)

end BoundedWeights
