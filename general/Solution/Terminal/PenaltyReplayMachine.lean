module

public import Solution.Terminal.ResetReplayEncoding
import all Solution.Terminal.ResetReplayEncoding
import all Solution.Terminal.BandReplayEncoding
import all Solution.Terminal.ReplayFields
import Solution.Machines.NaturalRemainder
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-! Run the local replay actions in prefix order, retaining the exact physical label sequence. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.TerminalReplay
open Graph

private def resetBit : WordQuery bandWord (fun b => [decide (Climb.resetAt b.1.t (b.2.val+1))]) :=
  let next := (WordQuery.id bandWord).left.nextTicks.natValue
  let r : WordQuery bandWord (fun b => natWord ((b.2.val+1)%periodB)) :=
    (next.pair (WordQuery.const bandWord (natWord periodB))).mapOutput Machine.naturalRemainder
      (fun b => Machine.runs_naturalRemainder (b.2.val+1) periodB (by norm_num [periodB]))
  (r.eqNat (fromInput residueQuery)).castOutput fun b => by
    congr 1
    exact decide_eq_decide.mpr Iff.rfl

private def stageReset (b : Band) : Reset := ⟨b.1,b.2.val+1,b.2.isLt⟩

private def stageAction (b : Band) : Action b.1.G :=
  if Climb.resetAt b.1.t (b.2.val+1) then ⟨false,b.1.a.resetReplay b.1.t (b.2.val+1) b.1.S b.1.f⟩
  else bandAction b

private def stageActionQuery : WordQuery bandWord (fun b => (stageAction b).word) :=
  let raw := WordQuery.id bandWord
  let reset := (raw.left.nextTicks.pair raw.right).pipe (resetReplayQuery.reindex stageReset)
  let replacement := (WordQuery.const bandWord [false]).pair reset
  (resetBit.choose replacement bandActionQuery).castOutput fun b => by
    simp only [decide_eq_true_eq,stageAction,Function.comp_def,stageReset]
    split <;> rfl

private theorem stageAction_apply {x : Input} (k : Fin x.count) :
    (stageAction ⟨x,k⟩).apply (x.a.replay x.t x.S x.f k.val) = x.a.replay x.t x.S x.f (k.val+1) := by
  simp only [stageAction,Graph.Climb.replay]
  split
  · rfl
  · exact bandAction_apply _ _

private theorem replay_fold (x : Input) (n : ℕ) (hn : n ≤ x.count) :
    (List.ofFn fun j : Fin n => stageAction ⟨x,⟨j.val,j.isLt.trans_le hn⟩⟩).foldl (fun Q (s : Action x.G) => s.apply Q) (penaltyEmpty x.G) =
      x.a.replay x.t x.S x.f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ',List.concat_eq_append,List.foldl_append]
    have he : (List.ofFn (α := Action x.G) fun i : Fin n => (stageAction ⟨x,⟨i.castSucc.val,i.castSucc.isLt.trans_le hn⟩⟩ : Action x.G)) =
        (List.ofFn (α := Action x.G) fun i : Fin n => (stageAction ⟨x,⟨i.val,i.isLt.trans_le (Nat.le_of_succ_le hn)⟩⟩ : Action x.G)) := by
      simp only [Fin.val_castSucc]
    rw [he,ih (Nat.le_of_succ_le hn)]
    exact stageAction_apply ⟨n,hn⟩

private def replayQuery : WordQuery Input.word (fun x => penaltyPacket (x.a.replay x.t x.S x.f x.count)) :=
  let raw := WordQuery.id Input.word
  let jobs := (countQuery.pair raw).indexedFramed (dataWord := Input.word) (entry := fun x j => (stageAction ⟨x,j⟩).word) stageActionQuery
  ((WordQuery.const Input.word emptyPacket).pair jobs).mapOutput (Machine.foldWords Machine.applyPenaltyAction) fun x => by
    let ss : List (Action x.G) := List.ofFn (fun j : Fin x.count => stageAction ⟨x,j⟩)
    have h := Machine.runs_foldWords_inputBounded _ _ _ _ (action_trace (penaltyEmpty x.G) ss)
    have hEq : ss.foldl (fun Q (s : Action x.G) => s.apply Q) (penaltyEmpty x.G) = x.a.replay x.t x.S x.f x.count := replay_fold x x.count le_rfl
    rw [hEq] at h
    simpa only [ss,List.map_ofFn,Function.comp_def,penaltyPacket,penaltyEmpty,List.length_nil,List.replicate_zero,List.flatMap_nil,listWord,List.append_nil,emptyPacket] using h

end WeightedECSS.TerminalReplay
