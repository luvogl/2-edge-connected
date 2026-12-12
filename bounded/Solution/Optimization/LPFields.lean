module

public import Solution.Optimization.LinearProgram
public import Solution.Machines.BoundedIndices
public import Solution.Machines.Framing
import all Solution.Optimization.LinearProgram
import Solution.Optimization.ExactLPBridge
import all Solution.Optimization.ExactLP.Slack.LPCertificate
import all Solution.Optimization.ExactLP.Slack.ObjectiveCoordinateEncoding
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.WordEncoding
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.TrimSuffix
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Read bounded rational LP dimensions and rows. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

@[expose] def RationalLP.rowWord (row : ℚ × List ℚ) : Word :=
  ratWord row.1 ++ row.2.flatMap ratWord

@[expose] def RationalLP.records (lp : RationalLP) : List ℚ := lp.1 ++ lp.2.flatMap (fun row => row.1 :: row.2)

@[expose] def RationalLP.fields (lp : RationalLP) : Word :=
  frameWord (List.replicate lp.1.length true) (frameWord (List.replicate lp.2.length true) (lp.records.flatMap ratWord))

lemma RationalLP.word_eq (lp : RationalLP) :
    lp.word = natWord lp.1.length ++ natWord lp.2.length ++ lp.1.flatMap ratWord ++ lp.2.flatMap RationalLP.rowWord := rfl

noncomputable def Machine.readLPFields : Machine := ExactLP.listedLPFieldsMachine.toBoundedMachine

theorem Machine.runs_readLPFields (lp : RationalLP) : Machine.readLPFields.runs lp.word lp.fields := by
  have hRat : ExactLP.ratWord = ratWord := funext ExactLP.ratWord_eq
  have h := ExactLP.listedLPFieldsMachine.runs_toBoundedMachine (ExactLP.listed_lp_fields_machine_computes lp)
  rw [lp_word_eq] at h
  simpa only [Machine.readLPFields,ExactLP.listedLPFieldsWord,ExactLP.listedLPRecords,ExactLP.unaryNatWord,ExactLP.slackContextWord,
    frameWord,RationalLP.fields,RationalLP.records,hRat] using h

noncomputable def Machine.lpRowAt : Machine := ExactLP.listedLPRowAtMachine.toBoundedMachine

theorem Machine.runs_lpRowAt (lp : RationalLP) (hRect : ∀ row ∈ lp.2, row.2.length = lp.1.length) (i : Fin lp.2.length) :
    Machine.lpRowAt.runs (unaryIndexWord i.val ++ frameWord (List.replicate lp.1.length true) (lp.records.flatMap ratWord))
      (RationalLP.rowWord lp.2[i.val]) := by
  have hRat : ExactLP.ratWord = ratWord := funext ExactLP.ratWord_eq
  have h := ExactLP.listedLPRowAtMachine.runs_toBoundedMachine (ExactLP.listed_lp_row_at_machine_computes lp hRect i)
  simpa only [Machine.lpRowAt,ExactLP.shoreSelectorIndex,unaryIndexWord,ExactLP.listedLPRecords,RationalLP.records,ExactLP.unaryNatWord,
    ExactLP.slackContextWord,frameWord,ExactLP.encodeListedLPRow,RationalLP.rowWord,hRat] using h

noncomputable def Machine.takeRatWords : Machine :=
  (Machine.dropRatWords.pairOutput Machine.takeFramePayload).compose Machine.trimSuffix

theorem Machine.runs_takeRatWords (qs rest : List ℚ) :
    Machine.takeRatWords.runs (frameWord (List.replicate qs.length true) ((qs ++ rest).flatMap ratWord)) (qs.flatMap ratWord) := by
  let w := (qs ++ rest).flatMap ratWord
  let k := List.replicate qs.length true
  have h := Machine.runs_dropRatWords (qs ++ rest) [] qs.length (by simp)
  simp only [List.append_nil,List.drop_left] at h
  have ht := Machine.runs_trimSuffix (rest.flatMap ratWord) (qs.flatMap ratWord) (rest.flatMap ratWord) rfl
  rw [← List.flatMap_append] at ht
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ (frameWord k w) _ _ h (Machine.runs_takeFramePayload k w))
    ht

end BoundedWeights
