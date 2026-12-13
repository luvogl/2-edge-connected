module

public import Solution.Frontier.ColumnMemo
import Solution.Machines.BinaryFields
import Solution.Machines.Conditional
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Read full deficient shores and test flags for the sorted columns.
The complement of a returned cut is taken only among surviving leaves. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.FrontierInput.GuessJob
open Graph

variable (x : GuessJob)

@[expose] def enabled (i : x.Column) : Bool := x.keep (x.source i)

@[expose] def test (i : x.Column) : Bool :=
  x.enabled i && (x.columnRecord i).removable && (x.columnRecord i).cut.reply.isSome

@[expose] def leftSide (i : x.Column) : Shore x.a.Expanded :=
  (x.columnRecord i).cut.reply.elim ∅ (fun s => s.left)

@[expose] def rightSide (i : x.Column) : Shore x.a.Expanded :=
  (x.columnRecord i).cut.reply.elim ∅ (fun s => s.right)

@[expose] def cutRecord (i : x.Column) : Word :=
  let c := x.columnRecord i
  frameWord [x.enabled i] (frameWord [x.test i] (frameWord (setWord c.shore) (frameWord (setWord c.physical)
    (frameWord (setWord (x.leftSide i)) (frameWord (setWord (x.rightSide i)) (ratWord c.price))))))

@[reducible, expose] def cutData : Word :=
  frameWord (List.replicate (x.a.columns x.guess).card true)
    (frameWord x.context (wordBatch (List.ofFn x.cutRecord)))

abbrev ReadColumn := (x : GuessJob) × x.Column

@[reducible, expose] def columnRead (r : ReadColumn) : Word :=
  frameWord (List.replicate r.2.val true) r.1.columnData

private def entry : WordQuery columnRead recordWithFlag :=
  let raw := WordQuery.id columnRead
  raw.left.batchLookup (i := fun x : ReadColumn => x.2)
    (record := fun x i => recordWithFlag ⟨x.1,i⟩) raw.right.right.right

private def cutReply : WordQuery columnRead (fun r => (r.1.columnRecord r.2).cut.replyWord) := entry.right.right.right.right.right.right.right

private def hasCut : WordQuery columnRead (fun r => [(r.1.columnRecord r.2).cut.reply.isSome]) :=
  cutReply.mapOutput Machine.firstBit fun r => by
    unfold DeficiencyInput.replyWord
    cases (r.1.columnRecord r.2).cut.reply
    · exact Machine.runs_firstBit false []
    · exact Machine.runs_firstBit true _

private def atRoot : WordQuery columnRead (fun r => setWord r.1.a.expandedRoot) :=
  (WordQuery.id columnRead).right.right.left.left.right.left.right

private def leftQuery : WordQuery columnRead (fun r => setWord (r.1.leftSide r.2)) := by
  let choice := hasCut
  let read := cutReply.machine.compose Machine.dropBit
  let zero := atRoot.diffMask atRoot
  refine ⟨choice.machine.chooseQuery read zero.machine,fun r => ?_⟩
  apply Machine.runs_chooseQuery _ _ _ (choice.runs r)
  · intro h
    cases he : (r.1.columnRecord r.2).cut.reply with
    | none => rw [he] at h; contradiction
    | some b =>
      have hR := cutReply.runs r
      rw [DeficiencyInput.replyWord,he] at hR
      change cutReply.machine.runs (columnRead r) (true :: setWord b.left) at hR
      rw [leftSide,he]
      exact Machine.runs_compose _ _ _ _ _ hR (Machine.runs_dropBit true (setWord b.left))
  · intro h
    cases he : (r.1.columnRecord r.2).cut.reply with
    | none =>
      rw [leftSide,he]
      change zero.machine.runs (columnRead r) (setWord (∅ : Shore r.1.a.Expanded))
      simpa only [sdiff_self,bot_eq_empty] using zero.runs r
    | some b => rw [he] at h; contradiction

private lemma remaining_right {Q : Graph} {u : Point Q} {C F : Shore Q}
    (b : DeficientSplit Q u C F) : (C \ F) \ b.left = b.right := by
  ext v
  rw [← b.covers,mem_sdiff,mem_union]
  have h (hv : v ∈ b.left) (hw : v ∈ b.right) := disjoint_left.mp b.disjoint hv hw
  tauto

private def rightQuery : WordQuery columnRead (fun r => setWord (r.1.rightSide r.2)) :=
  let candidate := (atRoot.diffMask entry.right.left).diffMask leftQuery
  let zero := atRoot.diffMask atRoot
  (hasCut.choose candidate zero).castOutput fun r => by
    cases he : (r.1.columnRecord r.2).cut.reply with
    | none =>
      rw [rightSide,he]
      change setWord (r.1.a.expandedRoot \ r.1.a.expandedRoot) = setWord (∅ : Shore r.1.a.Expanded)
      rw [sdiff_self,bot_eq_empty]
    | some b =>
      simp only [rightSide,leftSide,he,Option.isSome_some,ite_true,Option.elim_some]
      exact congrArg setWord (remaining_right b)

private def testQuery : WordQuery columnRead (fun r => [r.1.test r.2]) :=
  let possible := entry.left
  let removable := entry.right.right.right.right.right.left
  (possible.andBit removable).andBit hasCut

private def fullRecord : WordQuery columnRead (fun r => r.1.cutRecord r.2) :=
  let price := entry.right.right.right.right.right.right.left
  entry.left.pair (testQuery.pair (entry.right.left.pair (entry.right.right.left.pair
    (leftQuery.pair (rightQuery.pair price)))))

def cutDataQuery : WordQuery columnData cutData :=
  let raw := WordQuery.id columnData
  let rows := (raw.left.pair raw).indexedFramed (dataWord := columnData)
    (entry := fun x i => x.cutRecord i) fullRecord
  raw.left.pair (raw.right.left.pair rows)

end WeightedECSS.Frontier.FrontierInput.GuessJob
