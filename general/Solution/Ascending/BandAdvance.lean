module

public import Solution.Ascending.BandRecordEncoding
import Solution.Ascending.SavingEncoding
import Solution.Ascending.BandAccounting
import Solution.Ascending.EligibilityEncoding
import Solution.Graph.RestrictedComponents
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Mathlib.Tactic

/-! Advance the encoded prefix after a successful band, or preserve its
first violated terminal row. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph Climb

private theorem saving_final_empty (x : AscendingInput) :
    x.climb.savingColor x.climb.savingSide x.p.count = ∅ := by
  let a := x.climb
  let i := x.p.count
  have hRest : a.rest i = ∅ := x.G.pending_final_empty x.valid.2.1 x.valid.2.2.1
  have hNext := subset_empty.mp ((a.rest_succ_subset x.valid i).trans_eq hRest)
  have hParts : a.parts (i+1) = a.parts i := by
    change x.G.components (univ \ a.rest (i+1)) = x.G.components (univ \ a.rest i)
    rw [hRest,hNext]
  apply eq_empty_iff_forall_notMem.mpr
  intro C hC
  change C ∈ a.savingColor a.savingSide i at hC
  have hl := (mem_filter.mp hC).2.1
  have hP := hParts ▸ hl.1
  have hKids : a.kids i C = {C} := x.G.subcomponents_self hP
  have h := hl.2
  rw [hKids,card_singleton] at h
  norm_num [largeL] at h

private def AscendingInput.savingsThroughLast (x : AscendingInput) : Word :=
  wordBatch (List.ofFn fun i : Fin (x.p.count+1) =>
    familyWord (x.climb.savingColor x.climb.savingSide i.val))

private def savingsThroughLast : WordQuery AscendingInput.context AscendingInput.savingsThroughLast :=
  (savingFamilies.append (WordQuery.const AscendingInput.context (batchEntryWord (natWord 0)))).castOutput fun x => by
    simp only [AscendingInput.savingsThroughLast,List.ofFn_succ',List.concat_eq_append,wordBatch,
      List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,Fin.val_castSucc,Fin.val_last]
    rw [saving_final_empty x]
    simp [AscendingInput.savingTable,wordBatch,familyWord,listWord]

private def nextSavingFamily : WordQuery ActiveBand.word (fun d => familyWord (d.t.saving (d.i+1))) :=
  let raw := WordQuery.id ActiveBand.word
  let idx := raw.pipe (prefixIndex.reindex ActiveBand.state)
  let savings := raw.left.pipe (savingsThroughLast.reindex ActiveBand.x)
  (idx.nextTicks.batchLookup (i := fun d : ActiveBand => ⟨d.i+1,Nat.add_lt_add_right d.ready.2.2.1 1⟩)
    (record := fun d j => familyWord (d.x.climb.savingColor d.x.climb.savingSide j.val)) savings).castOutput fun d => by
      simp only [← d.state.saving_eq]

@[expose] def SuccessfulBand.nextTrace (s : SuccessfulBand) : Trace s.band.x.G :=
  updateEntry s.trace (s.band.i+1) s.bought

@[reducible, expose] def SuccessfulBand.nextPrefix (s : SuccessfulBand) : PrefixInput where
  x := s.band.x
  i := s.band.i+1
  bound := Nat.succ_le_of_lt s.band.ready.2.2.1
  t := s.nextTrace
  plan := (updateEntry_same s.trace (s.band.i+1) s.bought).plan _ s.correct.2.1
  hist := (updateEntry_same s.trace (s.band.i+1) s.bought).history _ s.correct.2.2
  saving_eq := s.band.state.saving_eq

@[expose] def PrefixInput.payload (d : PrefixInput) : Word :=
  frameWord (List.replicate d.i true) (d.x.climb.traceWord d.t d.i)

private def encodeNext : WordQuery SuccessfulBand.word
    (fun s => true :: s.nextPrefix.payload) :=
  let raw := WordQuery.id SuccessfulBand.word
  let work := raw.left
  let idx := work.pipe (prefixIndex.reindex (fun s : SuccessfulBand => s.band.state))
  let fields := work.pipe (prefixFields.reindex (fun s : SuccessfulBand => s.band.state))
  let history := work.pipe (prefixPast.reindex (fun s : SuccessfulBand => s.band.state))
  let flags := work.pipe (nextFlagFamily.reindex (fun s : SuccessfulBand => s.band))
  let saving := work.pipe (nextSavingFamily.reindex (fun s : SuccessfulBand => s.band))
  let old := (work.pipe (prefixBought.reindex (fun s : SuccessfulBand => s.band.state))).append
    ((work.pipe (prefixEntry.reindex (fun s : SuccessfulBand => s.band.state))).append
      ((work.pipe (prefixFlags.reindex (fun s : SuccessfulBand => s.band.state))).append
        (work.pipe (prefixSaving.reindex (fun s : SuccessfulBand => s.band.state)))))
  let updated := bandBought.append (bandBought.append (flags.append saving))
  let body := fields.left.append (idx.nextTicks.natValue.append (history.append (old.append (bandRecords.append updated))))
  ((WordQuery.const SuccessfulBand.word [true]).append (idx.nextTicks.pair body)).castOutput fun s => by
    have h := (s.band.x.climb.extendBand_same s.band.i s.band.t s.bought
      (fun C => (s.buy C).stored) (fun C => (s.buy C).connectors)).bandWords s.band.x.climb
    have hSame := (updateEntry_same s.trace (s.band.i+1) s.bought).bandWords s.band.x.climb
    change (List.range s.band.i).flatMap (s.band.x.climb.traceBandWord s.band.t) =
      (List.range s.band.i).flatMap (s.band.x.climb.traceBandWord s.trace) at h
    change (List.range (s.band.i+1)).flatMap (s.band.x.climb.traceBandWord s.trace) =
      (List.range (s.band.i+1)).flatMap (s.band.x.climb.traceBandWord s.nextTrace) at hSame
    have hEntry : traceEntryWord s.band.x.G s.trace s.band.i = traceEntryWord s.band.x.G s.band.t s.band.i := by
      simp [traceEntryWord,SuccessfulBand.trace,extendBand]
    change _ = true :: frameWord (List.replicate (s.band.i+1) true)
      (s.band.x.climb.traceWord s.nextTrace (s.band.i+1))
    rw [traceWord_parts]
    simp only [listWord,List.length_range]
    rw [← hSame]
    simp only [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,← h]
    have hBand : s.band.x.climb.traceBandWord s.trace s.band.i =
        traceEntryWord s.band.x.G s.band.t s.band.i ++
          listWord id (s.band.x.climb.traceClusterRows s.trace s.band.i) := by
      rw [traceBandWord,hEntry]
    rw [hBand]
    simp only [traceEntryWord,SuccessfulBand.nextTrace,updateEntry,SuccessfulBand.trace,extendBand,
      Function.update_self,Function.comp_def,listWord,List.append_assoc,List.singleton_append]

def advanceReply : Machine :=
  (firstFailure.machine.compose Machine.firstBit).chooseQuery encodeNext.machine firstFailure.machine

theorem advance_reply (b : BandReplies) :
    (∃ T w, b.band.x.G.hist b.band.x.d b.band.x.p T ∧ b.band.x.G.violates T b.band.x.climb.x w ∧
      advanceReply.runs b.word (false :: w)) ∨
    ∃ s : SuccessfulBand, s.replies = b ∧ advanceReply.runs b.word (true :: s.nextPrefix.payload) := by
  have h := firstFailure.runs b
  cases he : b.failure with
  | none =>
    simp only [he,Option.elim_none] at h
    let s : SuccessfulBand := ⟨b,he⟩
    refine Or.inr ⟨s,rfl,?_⟩
    have hb := Machine.runs_compose _ _ _ _ _ h (Machine.runs_firstBit true [])
    exact Machine.runs_chooseQuery _ _ _ hb (fun _ => encodeNext.runs s) (fun h => by contradiction)
  | some v =>
    obtain ⟨w,hw,T,hT,hBad⟩ := b.check_failure v he
    simp only [he,Option.elim_some,hw,ParentReply.word] at h
    refine Or.inl ⟨T,w,hT,hBad,?_⟩
    have hb := Machine.runs_compose _ _ _ _ _ h (Machine.runs_firstBit false w)
    exact Machine.runs_chooseQuery _ _ _ hb (fun h => by contradiction) (fun _ => h)

end WeightedECSS
