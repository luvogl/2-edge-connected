module

public import Solution.Terminal.TraceBatch
public import Solution.Graph.QueryOperations
import Solution.Ascending.EligibilityEncoding
import Solution.Machines.BinaryFields
import Solution.Machines.CountedWords
import Solution.Machines.Determinism
import Solution.Machines.FixedRecords
import Solution.Machines.IndexedChoice
import Solution.Machines.UnaryLookups
import Solution.Terminal.Records
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-! Read any entry of the prepared trace, and the repair and connector masks of a named parent. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

@[expose] def Graph.Climb.historyField {G : Graph} (a : Climb G) (t : Trace G) (i j : ℕ) : Word :=
  if j < i then a.traceBandFields t j else frameWord (traceEntryFields G t j) []

@[expose] def Graph.Climb.historyTable {G : Graph} (a : Climb G) (t : Trace G) (i : ℕ) : Word :=
  wordBatch (List.ofFn fun j : Fin (i+1) => a.historyField t i j.val)

namespace WordQuery

variable {T : Type} {input : T → Word} {G : T → Graph} {a : (x : T) → Climb (G x)} {t : (x : T) → Trace (G x)}
  {i j : T → ℕ}

def traceTable (q : WordQuery input (fun x => (a x).traceFields (t x) (i x))) :
    WordQuery input (fun x => (a x).historyTable (t x) (i x)) :=
  (q.right.left.append ((q.right.right.pair (WordQuery.const input [])).frame)).castOutput fun x => by
    simp only [Graph.Climb.historyTable,List.ofFn_succ',List.concat_eq_append,wordBatch,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    have he : (List.ofFn fun j : Fin (i x) => (a x).historyField (t x) (i x) j.castSucc.val) =
        (List.range (i x)).map ((a x).traceBandFields (t x)) := by
      apply List.ext_getElem
      · simp
      · intro k hk hk'
        have hK : k < i x := by simpa only [List.length_ofFn] using hk
        simp only [List.getElem_ofFn,List.getElem_map,List.getElem_range,Fin.val_castSucc,Graph.Climb.historyField,hK,ite_true]
    rw [he]
    simp [Graph.Climb.historyField,wordBatch]

def historyAt (table : WordQuery input (fun x => (a x).historyTable (t x) (i x))) (hj : ∀ x, j x ≤ i x)
    (idx : WordQuery input (fun x => List.replicate (j x) true)) : WordQuery input (fun x => (a x).historyField (t x) (i x) (j x)) :=
  idx.batchLookup (i := fun x => ⟨j x,Nat.lt_succ_of_le (hj x)⟩) (record := fun x k => (a x).historyField (t x) (i x) k.val) table

def traceEntryAt (table : WordQuery input (fun x => (a x).historyTable (t x) (i x))) (hj : ∀ x, j x ≤ i x)
    (idx : WordQuery input (fun x => List.replicate (j x) true)) : WordQuery input (fun x => traceEntryFields (G x) (t x) (j x)) :=
  ((table.historyAt hj idx).castOutput (right := fun x => frameWord (traceEntryFields (G x) (t x) (j x))
    (if j x < i x then listWord _root_.id ((a x).traceClusterRows (t x) (j x)) else [])) (fun x => by
      by_cases h : j x < i x <;> simp [h,Graph.Climb.historyField,Graph.Climb.traceBandFields])).left

def traceClusterTable (table : WordQuery input (fun x => (a x).historyTable (t x) (i x))) (hj : ∀ x, j x < i x)
    (idx : WordQuery input (fun x => List.replicate (j x) true)) : WordQuery input (fun x => listWord _root_.id ((a x).traceClusterRows (t x) (j x))) :=
  ((table.historyAt (fun x => (hj x).le) idx).castOutput
    (right := fun x => (a x).traceBandFields (t x) (j x)) (fun x => by rw [Graph.Climb.historyField,if_pos (hj x)])).right

end WordQuery

private structure ClusterLookup where
  G : Graph
  a : Climb G
  t : Trace G
  j : ℕ
  C : Shore G
  parent : C ∈ a.parts (j+1)

private def ClusterLookup.rows (x : ClusterLookup) : List Word := x.a.traceClusterRows x.t x.j

private def ClusterLookup.word (x : ClusterLookup) : Word :=
  frameWord (List.replicate x.G.n true) (frameWord (List.replicate x.G.m true) (frameWord (setWord x.C) (listWord _root_.id x.rows)))

private def ClusterLookup.packet (x : ClusterLookup) : Word :=
  frameWord (List.replicate x.G.n true) (frameWord (List.replicate x.G.m true) (frameWord (setWord x.C) x.rows.flatten))

private abbrev ClusterIndex := (x : ClusterLookup) × Fin x.rows.length

private def clusterIndexWord (x : ClusterIndex) : Word := frameWord (List.replicate x.2.val true) x.1.packet

private def clusterShore (x : ClusterIndex) : Shore x.1.G := by
  have hw : x.1.rows.get x.2 ∈ x.1.rows := List.get_mem _ _
  change _ ∈ x.1.a.traceClusterRows x.1.t x.1.j at hw
  rw [Graph.Climb.traceClusterRows,Multiset.mem_sort] at hw
  exact (Multiset.mem_map.mp hw).choose

private theorem clRow_eq (x : ClusterIndex) : x.1.rows.get x.2 = Graph.Climb.traceClusterRecord x.1.t x.1.j (clusterShore x) := by
  have hw : x.1.rows.get x.2 ∈ x.1.rows := List.get_mem _ _
  change _ ∈ x.1.a.traceClusterRows x.1.t x.1.j at hw
  rw [Graph.Climb.traceClusterRows,Multiset.mem_sort] at hw
  exact (Multiset.mem_map.mp hw).choose_spec.2.symm

private def clusterRowQuery : WordQuery clusterIndexWord (fun x =>
    frameWord (setWord (clusterShore x)) (frameWord (setWord (x.1.t.stored x.1.j (clusterShore x))) (setWord (x.1.t.connectors x.1.j (clusterShore x))))) :=
  let raw := WordQuery.id clusterIndexWord
  let width := (raw.right.left.append raw.right.right.left).append raw.right.right.left |>.castOutput
    (right := fun x => List.replicate (x.1.G.n+x.1.G.m+x.1.G.m) true) (fun _ => by simp only [List.replicate_append_replicate])
  let row : WordQuery clusterIndexWord (fun x => Graph.Climb.traceClusterRecord x.1.t x.1.j (clusterShore x)) :=
    (raw.left.pair (width.pair raw.right.right.right.right)).mapOutput Machine.fixedRecordAt fun x => by
      rw [← clRow_eq]
      exact Machine.runs_fixedRecordAt x.1.rows x.2.val _ x.2.isLt (x.1.a.traceClusterRows_width _ _)
  let shore := (raw.right.left.pair row).mapOutput Machine.frameCountedPrefix (fun x => by
    simpa only [Graph.Climb.traceClusterRecord,List.append_assoc,setWord,List.length_ofFn] using
      Machine.runs_frameCountedPrefix (setWord (clusterShore x)) (setWord (x.1.t.stored x.1.j (clusterShore x)) ++ setWord (x.1.t.connectors x.1.j (clusterShore x))))
  let entries := (raw.right.right.left.pair shore.right).mapOutput Machine.frameCountedPrefix (fun x => by
    simpa only [setWord,List.length_ofFn] using
      Machine.runs_frameCountedPrefix (setWord (x.1.t.stored x.1.j (clusterShore x))) (setWord (x.1.t.connectors x.1.j (clusterShore x))))
  shore.left.pair entries

private def clusterMatch : WordQuery clusterIndexWord (fun x => [decide (clusterShore x = x.1.C)]) :=
  clusterRowQuery.left.equalMaskBit (WordQuery.id clusterIndexWord).right.right.right.left

private def clusterPacket : WordQuery ClusterLookup.word (fun x => frameWord (List.replicate x.rows.length true) x.packet) :=
  let raw := WordQuery.id ClusterLookup.word
  let records := raw.right.right.right
  let count := records.mapOutput Machine.listCount (fun x => by
    rw [listWord_id]
    have hn : 0 < x.G.n := (x.G.components_nonempty _ x.parent).choose.isLt.pos
    have hl := fixed_width_list_length x.rows (x.G.n+x.G.m+x.G.m) (x.a.traceClusterRows_width x.t x.j)
    exact Machine.runs_listCount _ _ (by rw [hl]; exact Nat.le_mul_of_pos_right _ (by omega)))
  let flat := records.mapOutput Machine.dropNatWord (fun x => by rw [listWord_id]; exact Machine.runs_dropNatWord _ _)
  count.pair (raw.left.pair (raw.right.left.pair (raw.right.right.left.pair flat)))

private theorem clusterLookup_exists (x : ClusterLookup) : ∃ k : Fin x.rows.length, clusterShore ⟨x,k⟩ = x.C := by
  have hx : Graph.Climb.traceClusterRecord x.t x.j x.C ∈ x.rows := by
    simp only [ClusterLookup.rows,Graph.Climb.traceClusterRows,Multiset.mem_sort]
    exact Multiset.mem_map.mpr ⟨x.C,x.parent,rfl⟩
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp hx
  refine ⟨k,setWord_injective ?_⟩
  have he := (clRow_eq ⟨x,k⟩).symm.trans hk
  have h := congrArg (List.take x.G.n) he
  have htake (S : Shore x.G) (rest : Word) : (setWord S ++ rest).take x.G.n = setWord S := by
    simpa only [setWord,List.length_ofFn] using (List.take_left (l₁ := setWord S) (l₂ := rest))
  simpa only [Graph.Climb.traceClusterRecord,List.append_assoc,htake] using h

private def clusterLookupQuery : WordQuery ClusterLookup.word (fun x =>
    frameWord (setWord (x.t.stored x.j x.C)) (setWord (x.t.connectors x.j x.C))) :=
  clusterPacket.mapOutput (Machine.indexedFirst clusterMatch.machine clusterRowQuery.right.machine) fun x => by
    let p (k : Fin x.rows.length) := decide (clusterShore ⟨x,k⟩ = x.C)
    cases he : (List.finRange x.rows.length).find? p with
    | none =>
      obtain ⟨k,hk⟩ := clusterLookup_exists x
      exact (List.find?_eq_none.mp he k (List.mem_finRange k) (decide_eq_true hk)).elim
    | some k =>
      have hr := Machine.runs_indexedFirst clusterMatch.machine clusterRowQuery.right.machine x.rows.length x.packet p
        (fun k => frameWord (setWord (x.t.stored x.j (clusterShore ⟨x,k⟩))) (setWord (x.t.connectors x.j (clusterShore ⟨x,k⟩)))) k
        (fun k => clusterMatch.runs ⟨x,k⟩) (fun k _ => clusterRowQuery.right.runs ⟨x,k⟩) he
      have hk : p k = true := List.find?_some he
      have hC : clusterShore ⟨x,k⟩ = x.C := of_decide_eq_true hk
      simpa only [hC] using hr

def Machine.traceClusterAt : Machine := clusterLookupQuery.machine

theorem Machine.runs_traceClusterAt {G : Graph} (a : Climb G) (t : Trace G) (j : ℕ) (C : Shore G) (hC : C ∈ a.parts (j+1)) :
    Machine.traceClusterAt.runs (frameWord (List.replicate G.n true) (frameWord (List.replicate G.m true)
      (frameWord (setWord C) (listWord _root_.id (a.traceClusterRows t j)))))
      (frameWord (setWord (t.stored j C)) (setWord (t.connectors j C))) := clusterLookupQuery.runs ⟨G,a,t,j,C,hC⟩

end WeightedECSS
