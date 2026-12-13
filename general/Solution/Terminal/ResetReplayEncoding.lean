module

public import Solution.Terminal.BandReplayEncoding
import all Solution.Terminal.ReplayFields
import all Solution.Terminal.BandReplayEncoding
import Solution.Machines.FamilyContainment
import Mathlib.Tactic

/-! Read the reset action using the latest deferred crossing and its first eligible receiver. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.TerminalReplay
open Graph

private structure Reset where
  x : Input
  i : ℕ
  bound : i ≤ x.count

private def Reset.word (r : Reset) : Word := frameWord (List.replicate r.i true) r.x.word

private abbrev ResetPast := (r : Reset) × Fin r.i

private def resetPastWord (z : ResetPast) : Word := frameWord (List.replicate z.2.val true) z.1.word

private def resetBand (z : ResetPast) : Band := ⟨z.1.x,⟨z.2.val,z.2.isLt.trans_le z.1.bound⟩⟩

private def resetBandQuery : WordQuery resetPastWord (fun z => bandWord (resetBand z)) :=
  let raw := WordQuery.id resetPastWord
  raw.left.pair raw.right.right

private def fromResetBand {f : Band → Word} (q : WordQuery bandWord f) : WordQuery resetPastWord (fun z => f (resetBand z)) :=
  resetBandQuery.pipe (q.reindex resetBand)

private def fromResetInput {f : Input → Word} (q : WordQuery Input.word f) : WordQuery resetPastWord (fun z => f z.1.x) :=
  (WordQuery.id resetPastWord).right.right.pipe (q.reindex fun z : ResetPast => z.1.x)

private def resetEntry : WordQuery resetPastWord (fun z => traceEntryFields z.1.x.G z.1.x.t z.1.i) :=
  (fromResetInput historyQuery).traceEntryAt (G := fun z : ResetPast => z.1.x.G) (a := fun z => z.1.x.a) (t := fun z => z.1.x.t)
    (i := fun z => z.1.x.count) (j := fun z => z.1.i) (fun z => z.1.bound) (WordQuery.id resetPastWord).right.left

private def deferredBit : WordQuery resetPastWord (fun z => [decide (z.1.x.a.deferredAt z.1.x.t z.1.i z.2.val z.1.x.S z.1.x.f)]) :=
  let labels := (fromResetBand exteriorQuery).diffMask resetEntry.right.left
  let cut := (fromResetInput graphQuery).cutMask (G := fun z : ResetPast => z.1.x.G) labels (fromResetInput shoreQuery)
  cut.maskHas.castOutput fun z => by
    simp only [Climb.deferredAt,resetBand]
    congr 1
    exact decide_eq_decide.mpr Iff.rfl

private theorem forcedTrue (P : Prop) (d : Decidable P) (h : P) : @decide P d = true := by
  cases d with
  | isTrue => rfl
  | isFalse hn => exact (hn h).elim

private theorem forcedFalse (P : Prop) (d : Decidable P) (h : ¬ P) : @decide P d = false := by
  cases d with
  | isFalse => rfl
  | isTrue hp => exact (h hp).elim

private def stopBit : WordQuery resetPastWord (fun z => [decide (z.1.x.a.stopAt z.1.x.t z.1.i z.2.val z.1.x.S z.1.x.f)]) :=
  let width := (fromResetInput graphQuery).vertexTicks (G := fun z : ResetPast => z.1.x.G)
  let marked := (width.pair ((fromResetBand parentQuery).pair resetEntry.right.right.left)).mapOutput Machine.coveredByMaskFamily
    (fun z => Machine.runs_coveredByMaskFamily (z.1.x.a.crossingParent z.2.val z.1.x.f) (z.1.x.t.flags z.1.i) z.1.x.positive)
  (((fromResetBand parentSaving).andBit (fromResetBand longQuery).maskHas).andBit marked.notBit).castOutput fun z => by
    let C := z.1.x.a.crossingParent z.2.val z.1.x.f
    let L := bandLong (resetBand z)
    have he : z.1.x.a.stopAt z.1.x.t z.1.i z.2.val z.1.x.S z.1.x.f ↔
        C ∈ z.1.x.t.saving z.2.val ∧ L.Nonempty ∧ ¬ (∃ U ∈ z.1.x.t.flags z.1.i, C ⊆ U) := Iff.rfl
    by_cases hS : C ∈ z.1.x.t.saving z.2.val <;>
      by_cases hL : L.Nonempty <;> by_cases hF : ∃ U ∈ z.1.x.t.flags z.1.i, C ⊆ U <;>
      simp_all only [C,L,resetBand,he,decide_true,decide_false,Bool.and_true,Bool.and_false,Bool.true_and,Bool.false_and,
        Bool.not_true,Bool.not_false,true_and,false_and,not_true_eq_false,not_false_eq_true]
    all_goals congr 1 <;> first | (apply forcedTrue; exact hS) | (apply forcedFalse; exact hS)

private abbrev Receiver := (z : ResetPast) × Fin z.1.i

private def receiverWord (y : Receiver) : Word := frameWord (List.replicate y.2.val true) (resetPastWord y.1)

private def receiverBand (y : Receiver) : Band := ⟨y.1.1.x,⟨y.2.val,y.2.isLt.trans_le y.1.1.bound⟩⟩

private def receiverData : WordQuery receiverWord (fun y => bandWord (receiverBand y)) :=
  let raw := WordQuery.id receiverWord
  raw.left.pair raw.right.right.right

private def receivesBit : WordQuery receiverWord (fun y => [decide (y.1.1.x.a.receivesAt y.1.2.val y.2.val y.1.1.x.f)]) :=
  let raw := WordQuery.id receiverWord
  let after := raw.right.left.natValue.compareNat raw.left.natValue
  let large := receiverData.pipe (parentLarge.reindex receiverBand)
  let eligible := receiverData.pipe (oldChildEligible.reindex receiverBand)
  (after.andBit (large.andBit eligible)).castOutput fun y => by
    let b := receiverBand y
    have he : y.1.1.x.a.receivesAt y.1.2.val y.2.val y.1.1.x.f ↔
        y.1.2.val < y.2.val ∧ b.1.a.large b.2.val (b.1.a.crossingParent b.2.val b.1.f) ∧
          b.1.a.eligibleChild b.2.val (b.1.a.splitChild b.2.val b.1.f) := Iff.rfl
    by_cases hA : y.1.2.val < y.2.val <;>
      by_cases hL : b.1.a.large b.2.val (b.1.a.crossingParent b.2.val b.1.f) <;>
      by_cases hE : b.1.a.eligibleChild b.2.val (b.1.a.splitChild b.2.val b.1.f) <;>
      simp_all only [b,receiverBand,he,decide_true,decide_false,Bool.and_true,Bool.and_false,Bool.true_and,Bool.false_and,
        true_and,false_and]

private def emptyPacket : Word := frameWord [] (frameWord [] (natWord 0))

private def shiftedReceiver : WordQuery resetPastWord (fun z => penaltyPacket
    (match z.1.x.a.receiverIndex z.1.i z.2.val z.1.x.f with
    | none => ⟨[],[]⟩
    | some k => ⟨[],[z.1.x.a.splitChild k.val z.1.x.f]⟩)) :=
  let raw := WordQuery.id resetPastWord
  let rows := (emptyCoords (receiverData.pipe (oldChild.reindex receiverBand)))
  ((raw.right.left.pair raw).firstOr (dataWord := resetPastWord)
    (p := fun z (k : Fin z.1.i) => decide (z.1.x.a.receivesAt z.2.val k.val z.1.x.f))
    (v := fun z k => penaltyPacket (⟨[],[z.1.x.a.splitChild k.val z.1.x.f]⟩ : Penalty z.1.x.G)) receivesBit rows
    (WordQuery.const resetPastWord emptyPacket)).castOutput (fun z => by
      unfold Climb.receiverIndex
      cases he : (List.finRange z.1.i).find? (fun k => decide (z.1.x.a.receivesAt z.2.val k.val z.1.x.f)) <;>
        simp only [he,Option.elim,emptyPacket,penaltyPacket,penaltyEmpty,List.length_nil,List.replicate_zero,List.flatMap_nil,listWord,List.append_nil])

private def resetPastPenalty : WordQuery resetPastWord (fun z => penaltyPacket (z.1.x.a.resetReplayAt z.1.x.t z.1.i z.2.val z.1.x.S z.1.x.f)) :=
  ((fromResetBand parentLarge).choose (stopBit.choose shiftedReceiver (fromResetBand freshReplayQuery))
    (emptyCoords (fromResetBand parentQuery))).castOutput fun z => by
      by_cases hl : z.1.x.a.large z.2.val (z.1.x.a.crossingParent z.2.val z.1.x.f) <;>
        by_cases hs : z.1.x.a.stopAt z.1.x.t z.1.i z.2.val z.1.x.S z.1.x.f <;>
        simp only [Climb.resetReplayAt,resetBand,decide_eq_true_eq,hl,hs,not_true_eq_false,not_false_eq_true,ite_true,ite_false]
      cases z.1.x.a.receiverIndex z.1.i z.2.val z.1.x.f <;> rfl

private def reversePast (z : ResetPast) : ResetPast := ⟨z.1,z.2.rev⟩

private def reversedPastQuery : WordQuery resetPastWord (fun z => resetPastWord (reversePast z)) :=
  let raw := WordQuery.id resetPastWord
  ((raw.right.left.reverseTicks (v := fun z : ResetPast => z.2) raw.left).pair raw.right)

private def resetReplayQuery : WordQuery Reset.word (fun r => penaltyPacket (r.x.a.resetReplay r.x.t r.i r.x.S r.x.f)) :=
  let raw := WordQuery.id Reset.word
  let jobs := raw.left.pair raw
  let test := reversedPastQuery.pipe (deferredBit.reindex reversePast)
  let row := reversedPastQuery.pipe (resetPastPenalty.reindex reversePast)
  (jobs.firstOr (dataWord := Reset.word) (p := fun r (j : Fin r.i) => decide (r.x.a.deferredAt r.x.t r.i j.rev.val r.x.S r.x.f))
    (v := fun r j => penaltyPacket (r.x.a.resetReplayAt r.x.t r.i j.rev.val r.x.S r.x.f))
    test row (WordQuery.const Reset.word emptyPacket)).castOutput (fun r => by
      unfold Climb.resetReplay
      cases he : (List.finRange r.i).find? (fun j => decide (r.x.a.deferredAt r.x.t r.i j.rev.val r.x.S r.x.f)) <;>
        simp only [he,Option.elim,emptyPacket,penaltyPacket,List.length_nil,List.replicate_zero,List.flatMap_nil,listWord,List.append_nil])

end WeightedECSS.TerminalReplay
