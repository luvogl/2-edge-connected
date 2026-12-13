module

public import Solution.Ascending.ParentPurchaseMachine
import Solution.Machines.BitFolds
import Solution.Machines.IndexedBatches
import Solution.Machines.SelectionQueries
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameOperations
import Solution.Machines.Composition
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Collect the replies of the parent purchases and detect a violated row
before assembling the next trace entry. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph Climb

@[expose] def ActiveBand.jobWord (d : ActiveBand) : Word := frameWord d.x.word d.word

structure BandReplies where
  band : ActiveBand
  answers : V band.x.G → ParentReply band.x.G
  valid : ∀ v, BandVertex.validReply ⟨band,v⟩ (answers v)

@[expose] def BandReplies.table (b : BandReplies) : Word :=
  wordBatch (List.ofFn fun v : V b.band.x.G =>
    (b.answers v).word (b.band.x.climb.partAt (b.band.i+1) v))

@[expose] def BandReplies.word (b : BandReplies) : Word := frameWord b.band.word b.table

private def jobs : WordQuery ActiveBand.jobWord
    (fun d => frameWord (List.replicate d.x.G.n true) d.jobWord) :=
  let raw := WordQuery.id ActiveBand.jobWord
  let graph := raw.right.pipe (prefixGraph.reindex ActiveBand.state)
  (graph.vertexTicks (G := fun d : ActiveBand => d.x.G)).pair raw

theorem purchase_replies : ∃ M : Machine, ∀ d : ActiveBand, ∃ b : BandReplies, b.band = d ∧
    M.runs d.jobWord b.word := by
  obtain ⟨M,hM⟩ := parent_purchase
  let step := M.compose Machine.frameEntry
  let collect := jobs.machine.compose (Machine.indexedBatch step)
  refine ⟨Machine.takeFramePayload.pairOutput collect,fun d => ?_⟩
  choose answer hRun hValid using fun v : V d.x.G => hM (⟨d,v⟩ : BandVertex)
  let b : BandReplies := ⟨d,answer,hValid⟩
  have hFrame (v : V d.x.G) : step.runs (parentJobWord ⟨d,v⟩)
      (batchEntryWord ((answer v).word (d.x.climb.partAt (d.i+1) v))) := by
    exact Machine.runs_compose _ _ _ _ _ (hRun v)
      (by simpa only [frameWord,batchEntryWord,List.append_nil] using
        Machine.runs_frameEntry ((answer v).word (d.x.climb.partAt (d.i+1) v)))
  have hr := Machine.runs_indexedBatch step d.x.G.n d.jobWord
    (fun v => batchEntryWord ((answer v).word (d.x.climb.partAt (d.i+1) v))) hFrame
  have hTable : b.table = (List.ofFn fun v : V d.x.G => batchEntryWord
      ((answer v).word (d.x.climb.partAt (d.i+1) v))).flatten := by
    simp only [BandReplies.table,b,wordBatch,List.flatMap_def,List.map_ofFn,Function.comp_def]
  rw [← hTable] at hr
  refine ⟨b,rfl,?_⟩
  exact Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_takeFramePayload d.x.word d.word)
    (Machine.runs_compose _ _ _ _ _ (jobs.runs d) hr)

abbrev ReplyVertex := (b : BandReplies) × V b.band.x.G

@[expose] def replyVertexWord (r : ReplyVertex) : Word := frameWord (List.replicate r.2.val true) r.1.word

abbrev ReplyVertex.C (r : ReplyVertex) := r.1.band.x.climb.partAt (r.1.band.i+1) r.2
abbrev ReplyVertex.reply (r : ReplyVertex) := r.1.answers r.2

def replyAt : WordQuery replyVertexWord (fun r => r.reply.word r.C) :=
  let raw := WordQuery.id replyVertexWord
  raw.left.batchLookup (i := fun r : ReplyVertex => r.2)
    (record := fun r v => (r.1.answers v).word (r.1.band.x.climb.partAt (r.1.band.i+1) v)) raw.right.right

@[expose] def ParentReply.failed {G : Graph} : ParentReply G → Bool
  | .violation _ => true
  | _ => false

private def failedBit : WordQuery replyVertexWord (fun r => [r.reply.failed]) :=
  (replyAt.mapOutput Machine.firstBit (output := fun r => [!r.reply.failed]) (fun r => by
    cases h : r.reply <;> simpa only [h,ParentReply.word,ParentReply.failed,Bool.not_false,Bool.not_true] using
      Machine.runs_firstBit _ _)).notBit.castOutput (fun r => by simp only [Bool.not_not])

@[expose] def BandReplies.failure (b : BandReplies) : Option (V b.band.x.G) :=
  (List.finRange b.band.x.G.n).find? fun v => (b.answers v).failed

def firstFailure : WordQuery BandReplies.word
    (fun b => b.failure.elim [true] (fun v => (b.answers v).word (b.band.x.climb.partAt (b.band.i+1) v))) :=
  let raw := WordQuery.id BandReplies.word
  let graph := raw.left.pipe (prefixGraph.reindex (fun b : BandReplies => b.band.state))
  ((graph.vertexTicks (G := fun b : BandReplies => b.band.x.G)).pair raw).firstOr
    (dataWord := BandReplies.word) (p := fun b v => (b.answers v).failed) failedBit replyAt
    (WordQuery.const BandReplies.word [true])

theorem BandReplies.check_failure (b : BandReplies) (v : V b.band.x.G) (h : b.failure = some v) :
    ∃ w, b.answers v = .violation w ∧
      ∃ T, b.band.x.G.hist b.band.x.d b.band.x.p T ∧ b.band.x.G.violates T b.band.x.climb.x w := by
  have he := List.find?_some h
  have hv := b.valid v
  cases hr : b.answers v with
  | skipped => simp [ParentReply.failed,hr] at he
  | purchased q => simp [ParentReply.failed,hr] at he
  | violation w =>
    rw [hr] at hv
    exact ⟨w,rfl,hv⟩

structure SuccessfulBand where
  replies : BandReplies
  successful : replies.failure = none

abbrev SuccessfulBand.band (s : SuccessfulBand) := s.replies.band
@[expose] def SuccessfulBand.word (s : SuccessfulBand) : Word := s.replies.word

@[expose] def ParentReply.purchase {G : Graph} : ParentReply G → LocalPurchase G
  | .purchased b => b
  | _ => LocalPurchase.empty G

theorem SuccessfulBand.no_failure (s : SuccessfulBand) (v : V s.band.x.G) :
    (s.replies.answers v).failed = false := by
  have h := List.find?_eq_none.mp s.successful v (List.mem_finRange v)
  exact Bool.eq_false_iff.mpr h

theorem SuccessfulBand.by_rep (s : SuccessfulBand) (v : V s.band.x.G)
    (h : BandVertex.rep ⟨s.band,v⟩) :
    s.replies.answers v = .purchased (s.replies.answers v).purchase ∧
      s.band.x.climb.localRule s.band.t s.band.i (s.band.x.climb.partAt (s.band.i+1) v)
        (s.replies.answers v).purchase ∧
      ∀ u ∈ s.band.x.climb.partAt (s.band.i+1) v, ∀ w ∈ s.band.x.climb.partAt (s.band.i+1) v,
        s.band.x.G.joined (s.band.t.entry s.band.i ∪ (s.replies.answers v).purchase.bought) u w := by
  have hs := s.replies.valid v
  have hf := s.no_failure v
  cases he : s.replies.answers v with
  | skipped => exact False.elim ((he ▸ hs) h)
  | purchased b => exact ⟨rfl,(he ▸ hs).2⟩
  | violation w => simp [he,ParentReply.failed] at hf

theorem SuccessfulBand.skipped (s : SuccessfulBand) (v : V s.band.x.G)
    (h : ¬ BandVertex.rep ⟨s.band,v⟩) : s.replies.answers v = .skipped := by
  have hs := s.replies.valid v
  have hf := s.no_failure v
  cases he : s.replies.answers v with
  | skipped => rfl
  | purchased b => exact (h (he ▸ hs).1).elim
  | violation w => simp [he,ParentReply.failed] at hf

@[expose] def SuccessfulBand.repOf (s : SuccessfulBand) (C : Shore s.band.x.G)
    (hC : C ∈ s.band.x.climb.parts (s.band.i+1)) : V s.band.x.G :=
  ((s.band.parent_representative C).mp hC).choose

private theorem SuccessfulBand.repOf_spec (s : SuccessfulBand) (C : Shore s.band.x.G)
    (hC : C ∈ s.band.x.climb.parts (s.band.i+1)) :
    BandVertex.rep ⟨s.band,s.repOf C hC⟩ ∧
      s.band.x.climb.partAt (s.band.i+1) (s.repOf C hC) = C :=
  ((s.band.parent_representative C).mp hC).choose_spec

@[expose] def SuccessfulBand.buy (s : SuccessfulBand) (C : Shore s.band.x.G) : LocalPurchase s.band.x.G :=
  if h : C ∈ s.band.x.climb.parts (s.band.i+1) then (s.replies.answers (s.repOf C h)).purchase
  else LocalPurchase.empty s.band.x.G

theorem SuccessfulBand.buy_at (s : SuccessfulBand) (v : V s.band.x.G) (h : BandVertex.rep ⟨s.band,v⟩) :
    s.buy (s.band.x.climb.partAt (s.band.i+1) v) = (s.replies.answers v).purchase := by
  let C := s.band.x.climb.partAt (s.band.i+1) v
  have hC : C ∈ s.band.x.climb.parts (s.band.i+1) := s.band.x.climb.partAt_mem _ _
  change s.buy C = _
  rw [SuccessfulBand.buy,dite_eq_left hC]
  have hs := s.repOf_spec C hC
  rw [s.band.parent_rep_injective hs.1 h hs.2]

@[expose] def SuccessfulBand.bought (s : SuccessfulBand) : Edges s.band.x.G :=
  s.band.x.climb.boughtBand s.band.t s.band.i s.buy

@[expose] def SuccessfulBand.trace (s : SuccessfulBand) : Trace s.band.x.G :=
  s.band.x.climb.extendBand s.band.i s.band.t s.bought
    (fun C => (s.buy C).stored) (fun C => (s.buy C).connectors)

theorem SuccessfulBand.correct (s : SuccessfulBand) :
    s.band.x.climb.bandStep s.trace s.band.i ∧ s.band.x.climb.plan s.trace ∧
      s.band.x.climb.history s.trace (s.band.i+1) := by
  apply s.band.x.climb.purchase_band s.band.ready s.buy
  · intro C hC
    have hs := s.repOf_spec C hC
    have h := (s.by_rep _ hs.1).2.1
    rw [← s.buy_at _ hs.1,hs.2] at h
    exact h
  · intro C hC
    have hs := s.repOf_spec C hC
    have h := (s.by_rep _ hs.1).2.2
    rw [← s.buy_at _ hs.1,hs.2] at h
    exact h

end WeightedECSS
