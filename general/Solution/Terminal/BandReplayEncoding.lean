module

public import Solution.Terminal.PenaltyPackets
import all Solution.Terminal.ReplayFields
import Solution.Ascending.EligibilityEncoding
import Mathlib.Tactic

/-! Serialize the elementary transfers and replacements without carrying a growing penalty through the local tests. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.WordQuery

variable {T : Type} {input : T → Word} {n : T → ℕ} {S : (x : T) → Finset (Fin (n x))}

def maskClear (q : WordQuery input (fun x => setWord (S x))) : WordQuery input (fun x => [decide (S x = ∅)]) :=
  (q.maskCard.eqNat (WordQuery.const input (natWord 0))).castOutput fun x => by simp only [card_eq_zero]

def maskHas (q : WordQuery input (fun x => setWord (S x))) : WordQuery input (fun x => [decide (S x).Nonempty]) :=
  q.maskClear.notBit.castOutput fun x => by simp only [← decide_not,nonempty_iff_ne_empty]

end WeightedECSS.WordQuery

namespace WeightedECSS.TerminalReplay
open Graph

private def crossingEndTicks (outside : Bool) : WordQuery bandWord
    (fun b => List.replicate (Climb.crossingEnd b.1.S b.1.f outside).val true) :=
  let ticks := fromInput endsQuery
  let inside := ticks.left.maskBit (i := fun b : Band => (b.1.G.ends b.1.f).1) (fromInput shoreQuery)
  match outside with
  | false => (inside.choose ticks.left ticks.right).castOutput (fun b => by by_cases h : (b.1.G.ends b.1.f).1 ∈ b.1.S <;> simp [Climb.crossingEnd,h])
  | true => (inside.choose ticks.right ticks.left).castOutput (fun b => by by_cases h : (b.1.G.ends b.1.f).1 ∈ b.1.S <;> simp [Climb.crossingEnd,h])

private def bankChildAt (outside : Bool) : WordQuery bandWord
    (fun b => setWord (b.1.a.partAt b.2.val (Climb.crossingEnd b.1.S b.1.f outside))) :=
  bandAt.bandPartAt (v := fun b : Band => Climb.crossingEnd b.1.S b.1.f outside) (crossingEndTicks outside)

private def bankCuts : WordQuery bandWord (fun b => listWord setWord
    [b.1.a.partAt b.2.val (Climb.crossingEnd b.1.S b.1.f false), b.1.a.partAt b.2.val (Climb.crossingEnd b.1.S b.1.f true)]) :=
  ((WordQuery.const bandWord (natWord 2)).append ((bankChildAt false).append (bankChildAt true))).castOutput
    (fun _ => by simp only [listWord,List.length_cons,List.length_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil])

private def oneCut {T : Type} {input : T → Word} {G : T → Graph} {S : (x : T) → Shore (G x)} (q : WordQuery input (fun x => setWord (S x))) :
    WordQuery input (fun x => listWord setWord [S x]) :=
  ((WordQuery.const input (natWord 1)).append q).castOutput
    (fun _ => by simp only [listWord,List.length_cons,List.length_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil])

private def emptyCoords {T : Type} {input : T → Word} {G : T → Graph} {S : (x : T) → Shore (G x)} (q : WordQuery input (fun x => setWord (S x))) :
    WordQuery input (fun x => penaltyPacket (⟨[],[S x]⟩ : Penalty (G x))) :=
  (WordQuery.const input []).pair ((WordQuery.const input []).pair (oneCut q))

private def awayFromChild : WordQuery bandWord (fun b => setWord (b.1.G.away (bandLong b) (b.1.a.splitChild b.2.val b.1.f))) :=
  ((fromInput graphQuery).internalMask (G := fun b : Band => b.1.G) longQuery oldChild.complementMask).castOutput fun b => by
    congr 1
    ext e
    simp only [Graph.internal,Graph.away,mem_filter,mem_sdiff,mem_univ,true_and]

private def noCuts {T : Type} (word : T → Word) {G : T → Graph} : WordQuery word
    (fun x => listWord (setWord (n := (G x).n)) []) :=
  (WordQuery.const word (natWord 0)).castOutput (fun _ => by simp [listWord])

private def freshReplayQuery : WordQuery bandWord (fun b => penaltyPacket (b.1.a.freshReplay b.1.t b.2.val b.1.S b.1.f)) :=
  let box := longQuery.maskPenalty (G := fun b : Band => b.1.G) (noCuts bandWord (G := fun b : Band => b.1.G))
  let bank := longQuery.maskPenalty (G := fun b : Band => b.1.G) bankCuts
  let shift := awayFromChild.maskPenalty (G := fun b : Band => b.1.G) (oneCut oldChild)
  (oldCut.maskClear.choose ((freshQuery.equalMaskBit longQuery).choose box bank) shift).castOutput fun b => by
    have hDefine : bandLong b = b.1.a.longLabels b.2.val (b.1.a.crossingParent b.2.val b.1.f)
        (b.1.t.connectors b.2.val (b.1.a.crossingParent b.2.val b.1.f))
        (b.1.a.fresh b.1.t b.2.val (b.1.a.crossingParent b.2.val b.1.f) b.1.S) := rfl
    simp only [decide_eq_true_eq,Climb.freshReplay]
    rw [← hDefine]
    by_cases hCut : b.1.G.cut (b.1.t.entry b.2.val) b.1.S = ∅ <;>
      by_cases hLong : b.1.a.fresh b.1.t b.2.val (b.1.a.crossingParent b.2.val b.1.f) b.1.S = bandLong b <;>
      simp only [hCut,hLong,decide_eq_true_eq,ite_true,ite_false]

private def bandAction (b : Band) : Action b.1.G :=
  let C := b.1.a.crossingParent b.2.val b.1.f
  let v := b.1.a.splitChild b.2.val b.1.f
  let D := b.1.a.fresh b.1.t b.2.val C b.1.S
  if b.1.a.large b.2.val C ∧ D.Nonempty then ⟨false,b.1.a.freshReplay b.1.t b.2.val b.1.S b.1.f⟩
  else if b.1.G.cut (b.1.t.entry b.2.val) b.1.S = ∅ then ⟨false,penaltyEmpty _⟩
  else if b.1.a.large b.2.val C ∧ b.1.a.eligibleChild b.2.val v then ⟨false,⟨[],[v]⟩⟩
  else ⟨true,⟨D.sort,[]⟩⟩

private theorem bandAction_apply (b : Band) (P : Penalty b.1.G) :
    (bandAction b).apply P = b.1.a.stepReplay b.1.t b.2.val b.1.S b.1.f P := by
  simp only [bandAction,Climb.stepReplay]
  split_ifs <;> rfl

private def bandActionQuery : WordQuery bandWord (fun b => (bandAction b).word) :=
  let replace := WordQuery.const bandWord [false]
  let add := WordQuery.const bandWord [true]
  let fresh := replace.pair freshReplayQuery
  let shifted := replace.pair (emptyCoords oldChild)
  let zero := replace.pair (WordQuery.const bandWord (frameWord [] (frameWord [] (natWord 0))))
  let more := add.pair (freshQuery.maskPenalty (G := fun b : Band => b.1.G) (noCuts bandWord (G := fun b : Band => b.1.G)))
  ((parentLarge.andBit freshQuery.maskHas).choose fresh
    (oldCut.maskClear.choose zero ((parentLarge.andBit oldChildEligible).choose shifted more))).castOutput fun b => by
      simp only [← Bool.decide_and,decide_eq_true_eq,bandAction,Action.word]
      split_ifs <;> rfl

end WeightedECSS.TerminalReplay
