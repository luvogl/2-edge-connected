module

public import Solution.Ascending.BandReplies
import Solution.Ascending.SavingEncoding
import Solution.Ascending.BandAccounting
import Solution.Graph.RestrictedComponents
import Solution.Machines.Batch
import Solution.Machines.BinaryFields
import Solution.Machines.BitFolds
import all Solution.Machines.FamilyEncoding
import Solution.Machines.Determinism
import Solution.Machines.BatchLength
import Solution.Machines.MaskSortMachine
import Solution.Machines.MaskRadixSort
import Solution.Machines.FiniteLookup
import Solution.Machines.WordTransforms
import Solution.Machines.FrameOperations
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Mathlib.Tactic

/-! Sum the purchases of a successful band and write its cluster records
in the order used by the terminal history encoding. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph Climb

private abbrev SuccessVertex := (s : SuccessfulBand) × V s.band.x.G

private def successVertexWord (v : SuccessVertex) : Word :=
  frameWord (List.replicate v.2.val true) v.1.word

private abbrev SuccessVertex.reply (v : SuccessVertex) := v.1.replies.answers v.2
private abbrev SuccessVertex.C (v : SuccessVertex) := v.1.band.x.climb.partAt (v.1.band.i+1) v.2

private def successReply : WordQuery successVertexWord (fun v => v.reply.word v.C) :=
  replyAt.reindex (fun v : SuccessVertex => (⟨v.1.replies,v.2⟩ : ReplyVertex))

private def successTail : WordQuery successVertexWord (fun v => (v.reply.word v.C).drop 1) :=
  successReply.mapOutput Machine.dropBit fun v => by
    have h := v.1.no_failure v.2
    change v.reply.failed = false at h
    cases hv : v.reply with
    | skipped => exact Machine.runs_dropBit true [false]
    | purchased b => exact Machine.runs_dropBit true (true :: frameWord (setWord b.bought)
        (setWord v.C ++ setWord b.stored ++ setWord b.connectors))
    | violation w => simp [hv,ParentReply.failed] at h

private def successRep : WordQuery successVertexWord (fun v => [decide (BandVertex.rep ⟨v.1.band,v.2⟩)]) :=
  successTail.mapOutput Machine.firstBit fun v => by
    by_cases h : BandVertex.rep ⟨v.1.band,v.2⟩
    · have he := (v.1.by_rep v.2 h).1
      change v.reply = .purchased v.reply.purchase at he
      rw [decide_eq_true h]
      have hWord : (v.reply.word v.C).drop 1 = true ::
          frameWord (setWord v.reply.purchase.bought) (setWord v.C ++ setWord v.reply.purchase.stored ++ setWord v.reply.purchase.connectors) :=
        congrArg (fun r => (r.word v.C).drop 1) he
      rw [hWord]
      exact Machine.runs_firstBit true _
    · have he := v.1.skipped v.2 h
      change v.reply = .skipped at he
      rw [decide_eq_false h]
      simpa only [he,ParentReply.word,List.drop_succ_cons,List.drop_zero] using Machine.runs_firstBit false []

private def purchaseData (v : SuccessVertex) : Word :=
  frameWord (setWord v.reply.purchase.bought) (setWord v.C ++ setWord v.reply.purchase.stored ++ setWord v.reply.purchase.connectors)

private def readPurchase : WordQuery successVertexWord (fun v => (v.reply.word v.C).drop 2) :=
  successTail.mapOutput Machine.dropBit fun v => by
    have h := v.1.no_failure v.2
    change v.reply.failed = false at h
    cases hv : v.reply with
    | skipped => exact Machine.runs_dropBit false []
    | purchased b =>
      exact Machine.runs_dropBit true (frameWord (setWord b.bought) (setWord v.C ++ setWord b.stored ++ setWord b.connectors))
    | violation w => simp [hv,ParentReply.failed] at h

private def purchaseOrEmpty : WordQuery successVertexWord (fun v => setWord v.reply.purchase.bought) :=
  let raw := WordQuery.id successVertexWord
  let B := raw.right.left.pipe (prefixBought.reindex (fun v : SuccessVertex => v.1.band.state))
  let empty : WordQuery successVertexWord (fun v => setWord (∅ : Edges v.1.band.x.G)) :=
    (B.diffMask B).castOutput fun _ => by rw [sdiff_self]; rfl
  let paint := readPurchase.machine.compose Machine.keepFrameContext
  ⟨successRep.machine.chooseQuery paint empty.machine,fun v => by
    apply Machine.runs_chooseQuery _ _ _ (successRep.runs v)
    · intro h
      have he := (v.1.by_rep v.2 (of_decide_eq_true h)).1
      change v.reply = .purchased v.reply.purchase at he
      have hr := readPurchase.runs v
      have hWord : (v.reply.word v.C).drop 2 = purchaseData v := by
        conv_lhs => rw [he]
        rfl
      rw [hWord] at hr
      exact Machine.runs_compose _ _ _ _ _ hr (Machine.runs_keepFrameContext _ _)
    · intro h
      have he := v.1.skipped v.2 (of_decide_eq_false h)
      change v.reply = .skipped at he
      rw [he]
      exact empty.runs v⟩

private abbrev BandEdge := (s : SuccessfulBand) × E s.band.x.G
private abbrev BoughtJob := (e : BandEdge) × V e.1.band.x.G

private def bandEdgeWord (e : BandEdge) : Word := frameWord (List.replicate e.2.val true) e.1.word
private def boughtJobWord (j : BoughtJob) : Word := frameWord (List.replicate j.2.val true) (bandEdgeWord j.1)

private def boughtJobBit : WordQuery boughtJobWord
    (fun j => [decide (j.1.2 ∈ (j.1.1.replies.answers j.2).purchase.bought)]) :=
  let raw := WordQuery.id boughtJobWord
  let vertex := raw.left.pair raw.right.right
  raw.right.left.maskBit (i := fun j : BoughtJob => j.1.2) (vertex.pipe (purchaseOrEmpty.reindex
    (fun j : BoughtJob => (⟨j.1.1,j.2⟩ : SuccessVertex))))

private def boughtEdgeBit : WordQuery bandEdgeWord
    (fun e => [decide (∃ v : V e.1.band.x.G, e.2 ∈ (e.1.replies.answers v).purchase.bought)]) :=
  let raw := WordQuery.id bandEdgeWord
  let graph := raw.right.left.pipe (prefixGraph.reindex (fun e : BandEdge => e.1.band.state))
  ((graph.vertexTicks (G := fun e : BandEdge => e.1.band.x.G)).pair raw).checkExists
    (dataWord := bandEdgeWord) (p := fun e (v : V e.1.band.x.G) => e.2 ∈ (e.1.replies.answers v).purchase.bought) boughtJobBit

def bandBought : WordQuery SuccessfulBand.word (fun s => setWord s.bought) :=
  let raw := WordQuery.id SuccessfulBand.word
  let graph := raw.left.pipe (prefixGraph.reindex (fun s : SuccessfulBand => s.band.state))
  let entry := raw.left.pipe (prefixEntry.reindex (fun s : SuccessfulBand => s.band.state))
  let extra := ((graph.edgeTicks (G := fun s : SuccessfulBand => s.band.x.G)).pair raw).writeMask
    (dataWord := SuccessfulBand.word) (p := fun s (e : E s.band.x.G) =>
      ∃ v : V s.band.x.G, e ∈ (s.replies.answers v).purchase.bought) boughtEdgeBit
  (entry.unionMask extra).castOutput fun s => by
    congr 1
    ext e
    simp only [mem_union,mem_filter,mem_univ,true_and,SuccessfulBand.bought,boughtBand,mem_biUnion]
    apply or_congr_right
    constructor
    · rintro ⟨v,hv⟩
      by_cases h : BandVertex.rep ⟨s.band,v⟩
      · exact ⟨_,s.band.x.climb.partAt_mem _ _,(s.buy_at v h).symm ▸ hv⟩
      · rw [s.skipped v h] at hv
        exact (notMem_empty e hv).elim
    · rintro ⟨C,hC,he⟩
      obtain ⟨v,hRep,rfl⟩ := (s.band.parent_representative C).mp hC
      exact ⟨v,s.buy_at v hRep ▸ he⟩

private def recordRow (v : SuccessVertex) : Word :=
  traceClusterRecord v.1.trace v.1.band.i v.C

private def framedRecord : WordQuery successVertexWord (fun v =>
    if BandVertex.rep ⟨v.1.band,v.2⟩ then batchEntryWord (recordRow v) else []) :=
  let emit := (readPurchase.machine.compose Machine.takeFramePayload).compose Machine.frameEntry
  ⟨successRep.machine.chooseQuery emit (Machine.constantWord []),fun v => by
    apply Machine.runs_chooseQuery _ _ _ (successRep.runs v)
    · intro h
      have hRep := of_decide_eq_true h
      have he := (v.1.by_rep v.2 hRep).1
      change v.reply = .purchased v.reply.purchase at he
      have hr := readPurchase.runs v
      have hWord : (v.reply.word v.C).drop 2 = purchaseData v := by
        conv_lhs => rw [he]
        rfl
      rw [hWord] at hr
      have hRecord : recordRow v = setWord v.C ++ setWord v.reply.purchase.stored ++ setWord v.reply.purchase.connectors := by
        unfold recordRow traceClusterRecord SuccessfulBand.trace extendBand
        simp only [Function.update_self]
        rw [show v.1.buy v.C = v.reply.purchase from v.1.buy_at v.2 hRep]
      rw [ite_eq_left hRep,hRecord]
      exact Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ hr (Machine.runs_takeFramePayload _ _))
        (by simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry _)
    · intro h
      rw [ite_eq_right (of_decide_eq_false h)]
      exact Machine.runs_constantWord _ _⟩

private def pickedRows (s : SuccessfulBand) : List Word :=
  ((List.finRange s.band.x.G.n).filter (fun v => decide (BandVertex.rep ⟨s.band,v⟩))).map
    (fun v => recordRow ⟨s,v⟩)

private theorem pickedRows_multiset (s : SuccessfulBand) :
    (↑(pickedRows s) : Multiset Word) =
      (s.band.x.climb.parts (s.band.i+1)).val.map (traceClusterRecord s.trace s.band.i) := by
  let x := s.band.x
  let p := s.band.x.climb.partAt (s.band.i+1)
  let r := traceClusterRecord s.trace s.band.i
  have hr : Function.Injective r := by
    intro C D h
    apply setWord_injective
    have he := congrArg (List.take x.G.n) h
    have hTake (C : Shore x.G) (w : Word) : (setWord C ++ w).take x.G.n = setWord C := by
      simpa only [setWord,List.length_ofFn] using (List.take_left (l₁ := setWord C) (l₂ := w))
    simpa only [r,traceClusterRecord,List.append_assoc,hTake] using he
  have hN : (pickedRows s).Nodup := by
    apply (List.nodup_finRange _ |>.filter _).map_on
    intro u hu v hv he
    exact s.band.parent_rep_injective (of_decide_eq_true (List.mem_filter.mp hu).2)
      (of_decide_eq_true (List.mem_filter.mp hv).2) (hr he)
  apply (Multiset.Nodup.ext (Multiset.coe_nodup.mpr hN) (Finset.nodup _ |>.map hr)).mpr
  intro w
  simp only [pickedRows,Multiset.mem_coe,List.mem_map,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,
    Multiset.mem_map,Finset.mem_val,recordRow,s.band.parent_representative]
  exact ⟨fun ⟨v,hv,he⟩ => ⟨p v,⟨v,hv,rfl⟩,he⟩,
    fun ⟨C,⟨v,hv,he⟩,hw⟩ => ⟨v,hv,(congrArg r he).trans hw⟩⟩

private def recordBatch : WordQuery SuccessfulBand.word (fun s => wordBatch (pickedRows s)) :=
  let raw := WordQuery.id SuccessfulBand.word
  let graph := raw.left.pipe (prefixGraph.reindex (fun s : SuccessfulBand => s.band.state))
  ((graph.vertexTicks (G := fun s : SuccessfulBand => s.band.x.G)).pair raw).indexed
    (dataWord := SuccessfulBand.word)
    (entry := fun s (v : V s.band.x.G) => if BandVertex.rep ⟨s.band,v⟩ then batchEntryWord (recordRow ⟨s,v⟩) else [])
    framedRecord |>.castOutput fun s => by
      simp only [List.ofFn_eq_map,List.flatten_eq_flatMap,List.flatMap_map,Function.comp_def,id_eq,pickedRows,wordBatch]
      generalize List.finRange s.band.x.G.n = xs
      induction xs with
      | nil => rfl
      | cons v xs ih => by_cases hv : BandVertex.rep ⟨s.band,v⟩ <;> simp [hv,ih]

def bandRecords : WordQuery SuccessfulBand.word (fun s => listWord id (s.band.x.climb.traceClusterRows s.trace s.band.i)) :=
  let raw := WordQuery.id SuccessfulBand.word
  let graph := raw.left.pipe (prefixGraph.reindex (fun s : SuccessfulBand => s.band.state))
  let m := graph.edgeTicks (G := fun s : SuccessfulBand => s.band.x.G)
  let n := graph.vertexTicks (G := fun s : SuccessfulBand => s.band.x.G)
  let width := ((n.append m).append m).castOutput
    (right := fun s => List.replicate (s.band.x.G.n+s.band.x.G.m+s.band.x.G.m) true)
    (fun s => by simp only [List.replicate_append_replicate])
  let sorted : WordQuery SuccessfulBand.word (fun s => wordBatch (s.band.x.climb.traceClusterRows s.trace s.band.i)) :=
    (width.pair recordBatch).mapOutput Machine.sortMasks fun s => by
      have hw : ∀ w ∈ pickedRows s, w.length = s.band.x.G.n+s.band.x.G.m+s.band.x.G.m := by
        intro w h
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
        simp only [recordRow,traceClusterRecord,List.length_append,setWord,List.length_ofFn]
      have hr := Machine.runs_sortMasks _ (pickedRows s) hw
      rw [maskSort_eq_sort _ _ hw,pickedRows_multiset s] at hr
      exact hr
  sorted.mapOutput Machine.unframeFamily fun s => by
    unfold Machine.unframeFamily listWord
    apply Machine.runs_concatOutput
    · exact Machine.runs_batchLength _
    · simpa only [List.flatMap_def,List.map_id] using
        Machine.runs_batch_map Machine.identityWord (s.band.x.climb.traceClusterRows s.trace s.band.i) id id
          (fun w _ => Machine.runs_identityWord w)

end WeightedECSS
