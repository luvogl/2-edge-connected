module

public import Solution.Machines.SelectionQueries
public import Solution.Terminal.ReplayActions
public import Solution.Machines.WordFolds
import all Solution.Machines.WordQueries
import all Solution.Machines.QueryFields
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FrameOperations
import Solution.Machines.UnaryBounds
import Mathlib.Tactic

/-! Serialize replay penalties with an appendable coordinate payload and a fixed list of cut masks. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.TerminalReplay
open Graph

@[expose] def penaltyPacket {G : Graph} (P : Penalty G) : Word :=
  frameWord (List.replicate P.coords.length true)
    (frameWord (P.coords.flatMap (fun f => natWord f.val)) (listWord setWord P.cuts))

@[expose] def penaltyEmpty (G : Graph) : Penalty G := ⟨[],[]⟩

@[expose] def penaltyAdd {G : Graph} (P Q : Penalty G) : Penalty G := ⟨P.coords ++ Q.coords,P.cuts⟩

@[expose] def penaltyWord {G : Graph} (P : Penalty G) : Word := listWord (fun f => natWord f.val) P.coords ++ listWord setWord P.cuts

private def fullPacketQuery {G : Graph} : WordQuery (penaltyPacket (G := G)) (penaltyWord (G := G)) :=
  let raw := WordQuery.id (penaltyPacket (G := G))
  (raw.left.natValue.append (raw.right.left.append raw.right.right)).castOutput fun P => by simp only [penaltyWord,listWord,List.append_assoc]

def Machine.finishPenalty : Machine :=
  let raw := Machine.identityWord
  let count := (raw.compose Machine.keepFrameContext).compose Machine.unaryToNat
  let rest := raw.compose Machine.takeFramePayload
  count.concatOutput ((rest.compose Machine.keepFrameContext).concatOutput (rest.compose Machine.takeFramePayload))

-- The machine depends only on the delimiters, and its typed proof is uniform in the graph.
theorem Machine.runs_finishPenalty {G : Graph} (P : Penalty G) : Machine.finishPenalty.runs (penaltyPacket P) (penaltyWord P) :=
  fullPacketQuery.runs P

structure Action (G : Graph) where
  transfer : Bool
  penalty : Penalty G

@[expose] def Action.word {G : Graph} (s : Action G) : Word := frameWord [s.transfer] (penaltyPacket s.penalty)

@[expose] def Action.apply {G : Graph} (s : Action G) (P : Penalty G) : Penalty G :=
  if s.transfer then penaltyAdd P s.penalty else s.penalty

private def applyInput {G : Graph} (x : Penalty G × Action G) : Word := frameWord (penaltyPacket x.1) x.2.word

private def applyAction {G : Graph} : WordQuery (applyInput (G := G)) (fun x => penaltyPacket (x.2.apply x.1)) :=
  let raw := WordQuery.id (applyInput (G := G))
  let prev := raw.left
  let next := raw.right.right
  let add := (prev.left.append next.left).pair ((prev.right.left.append next.right.left).pair prev.right.right)
  (raw.right.left.choose add next).castOutput fun x => by
    cases hs : x.2.transfer <;> simp only [hs,Bool.false_eq_true,ite_false,ite_true,Action.apply,penaltyAdd,penaltyPacket,
      List.length_append,List.replicate_append_replicate,List.flatMap_append]

def Machine.applyPenaltyAction : Machine :=
  let raw := Machine.identityWord
  let before := raw.compose Machine.keepFrameContext
  let job := raw.compose Machine.takeFramePayload
  let next := job.compose Machine.takeFramePayload
  let count := (before.compose Machine.keepFrameContext).concatOutput (next.compose Machine.keepFrameContext)
  let old := before.compose Machine.takeFramePayload
  let delta := next.compose Machine.takeFramePayload
  let coords := (old.compose Machine.keepFrameContext).concatOutput (delta.compose Machine.keepFrameContext)
  (job.compose Machine.keepFrameContext).chooseQuery (count.pairOutput (coords.pairOutput (old.compose Machine.takeFramePayload))) next

theorem Machine.runs_applyPenaltyAction {G : Graph} (P : Penalty G) (s : Action G) :
    Machine.applyPenaltyAction.runs (frameWord (penaltyPacket P) s.word) (penaltyPacket (s.apply P)) :=
  applyAction.runs ⟨P,s⟩

theorem action_length {G : Graph} (P : Penalty G) (s : Action G) :
    (penaltyPacket (s.apply P)).length ≤ (penaltyPacket P).length + s.word.length := by
  cases hs : s.transfer <;> simp only [Action.apply,Action.word,hs,Bool.false_eq_true,ite_false,ite_true,penaltyAdd,penaltyPacket,
    frameWord_length,List.length_replicate,List.length_cons,List.length_nil,List.length_append,List.flatMap_append] <;> omega

theorem action_trace {G : Graph} (P : Penalty G) (ss : List (Action G)) :
    InputBoundedWordFold Machine.applyPenaltyAction (penaltyPacket P) (ss.map Action.word)
      (penaltyPacket (ss.foldl (fun Q s => s.apply Q) P)) := by
  induction ss generalizing P with
  | nil => exact .nil _
  | cons s ss ih => exact .cons (Machine.runs_applyPenaltyAction P s) (action_length P s) (ih (s.apply P))

end WeightedECSS.TerminalReplay

namespace WeightedECSS.WordQuery

open Graph TerminalReplay

variable {T : Type} {input : T → Word} {G : T → Graph}

def maskPenalty {S : (x : T) → Edges (G x)} {cuts : (x : T) → List (Shore (G x))}
    (mask : WordQuery input (fun x => setWord (S x))) (cutWords : WordQuery input (fun x => listWord setWord (cuts x))) :
    WordQuery input (fun x => penaltyPacket (⟨(S x).sort, cuts x⟩ : Penalty (G x))) :=
  (mask.maskTicks.pair (mask.maskCoords.pair cutWords)).castOutput (fun x => by simp only [penaltyPacket,length_sort])

end WeightedECSS.WordQuery
