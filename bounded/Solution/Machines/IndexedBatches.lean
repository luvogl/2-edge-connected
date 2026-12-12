module

public import Solution.Machines.Framing
public import Solution.Machines.Batch
public import Solution.Machines.BoundedIndices
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.SharedBatches
import Solution.Machines.UnaryIndices
import Solution.Machines.WordTransforms
import Mathlib.Data.List.FinRange

/-! Run an indexed family of queries on a shared word. -/

public section
set_option autoImplicit false

namespace BoundedWeights

lemma flatten_ofFn_singleton {α : Type} {n : ℕ} (f : Fin n → α) :
    (List.ofFn (fun i => [f i])).flatten = List.ofFn f := by
  have hmap : List.ofFn (fun i => [f i]) = (List.ofFn f).map (fun b => [b]) := by
    simp only [List.map_ofFn,Function.comp_def]
  rw [hmap,List.flatten_eq_flatMap,List.flatMap_map]
  exact List.flatMap_singleton' _

noncomputable def Machine.frameUnaryIndex : Machine :=
  Machine.takeUnaryPrefix.pairOutput Machine.dropUnaryPrefix

theorem Machine.runs_frameUnaryIndex (i : ℕ) (shared : Word) :
    Machine.frameUnaryIndex.runs (unaryIndexWord i ++ shared) (frameWord (List.replicate i true) shared) := by
  simpa only [frameUnaryIndex,unaryIndexWord,List.append_assoc,List.singleton_append] using
    Machine.runs_pairOutput Machine.takeUnaryPrefix Machine.dropUnaryPrefix
      (List.replicate i true ++ false :: shared) (List.replicate i true) shared
      (Machine.runs_takeUnaryPrefix i shared) (Machine.runs_dropUnaryPrefix i shared)

private noncomputable def indexedJobs : Machine :=
  (Machine.takeFramePayload.pairOutput (Machine.keepFrameContext.compose Machine.listUnaryIndices)).compose
    Machine.shareBatch

private lemma runs_indexedJobs (n : ℕ) (shared : Word) :
    indexedJobs.runs (frameWord (List.replicate n true) shared)
      (wordBatch (List.ofFn fun i : Fin n => unaryIndexWord i.val ++ shared)) := by
  have h₀ := Machine.runs_keepFrameContext (List.replicate n true) shared
  have h₁ := Machine.runs_takeFramePayload (List.replicate n true) shared
  have h₂ := Machine.runs_listUnaryIndices n
  have h₃ := Machine.runs_shareBatch shared ((List.range n).map unaryIndexWord)
  have hrange : List.ofFn (fun i : Fin n => i.val) = List.range n := by
    apply List.ext_getElem
    · simp [List.length_ofFn,List.length_range]
    · intro i _ _
      simp
  have h₄ : sharedBatchWord shared ((List.range n).map unaryIndexWord) =
      wordBatch (List.ofFn fun i : Fin n => unaryIndexWord i.val ++ shared) := by
    rw [← hrange]
    simp only [sharedBatchWord,List.map_ofFn,Function.comp_def]
  rw [h₄] at h₃
  exact Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ _ _ _ h₁ (Machine.runs_compose _ _ _ _ _ h₀ h₂)) h₃

/-- Enumerate the indices below the unary count and feed each index and the
shared payload to the query machine. -/
noncomputable def Machine.indexedBatch (query : Machine) : Machine :=
  indexedJobs.compose (Machine.batch (Machine.frameUnaryIndex.compose query))

theorem Machine.runs_indexedBatch (query : Machine) (n : ℕ) (shared : Word)
    (answer : Fin n → Word)
    (h : ∀ i, query.runs (frameWord (List.replicate i.val true) shared) (answer i)) :
    (Machine.indexedBatch query).runs (frameWord (List.replicate n true) shared) (List.ofFn answer).flatten := by
  let indices := List.ofFn (fun i : Fin n => i)
  have hb := Machine.runs_batch_map (Machine.frameUnaryIndex.compose query) indices
    (fun i => unaryIndexWord i.val ++ shared) answer (fun i _ =>
      Machine.runs_compose _ _ _ _ _ (Machine.runs_frameUnaryIndex i.val shared) (h i))
  simp only [indices,List.map_ofFn,Function.comp_def,List.flatMap_def] at hb
  exact Machine.runs_compose _ _ _ _ _ (runs_indexedJobs n shared) hb

@[expose] def indexPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i,j)

@[expose] def indexPairWord {n : ℕ} (p : Fin n × Fin n) : Word :=
  frameWord (List.replicate p.1.val true) (List.replicate p.2.val true)

private noncomputable def pairIndexEntry : Machine :=
  ((Machine.takeFramePayload.compose Machine.keepFrameContext).pairOutput Machine.keepFrameContext).compose Machine.frameEntry

private lemma runs_pairIndexEntry {n : ℕ} (i j : Fin n) :
    pairIndexEntry.runs (frameWord (List.replicate j.val true)
      (frameWord (List.replicate i.val true) (List.replicate n true))) (batchEntryWord (indexPairWord (i,j))) := by
  let earlier := frameWord (List.replicate i.val true) (List.replicate n true)
  have hi := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (List.replicate j.val true) earlier)
    (Machine.runs_keepFrameContext (List.replicate i.val true) (List.replicate n true))
  have hj := Machine.runs_keepFrameContext (List.replicate j.val true) earlier
  have hp := Machine.runs_pairOutput _ _ _ _ _ hi hj
  have h := Machine.runs_frameEntry (indexPairWord (i,j))
  have he : frameWord (indexPairWord (i,j)) [] = batchEntryWord (indexPairWord (i,j)) := by
    simp only [frameWord,batchEntryWord,List.append_nil]
  rw [he] at h
  exact Machine.runs_compose _ _ _ _ _ hp h

private noncomputable def pairIndexRow : Machine :=
  (Machine.takeFramePayload.pairOutput Machine.identityWord).compose (Machine.indexedBatch pairIndexEntry)

private lemma runs_pairIndexRow {n : ℕ} (i : Fin n) :
    pairIndexRow.runs (frameWord (List.replicate i.val true) (List.replicate n true))
      (wordBatch ((List.finRange n).map fun j => indexPairWord (i,j))) := by
  let input := frameWord (List.replicate i.val true) (List.replicate n true)
  have hp := Machine.runs_pairOutput _ _ input _ _
    (Machine.runs_takeFramePayload (List.replicate i.val true) (List.replicate n true)) (Machine.runs_identityWord input)
  have h := Machine.runs_indexedBatch pairIndexEntry n input (fun j => batchEntryWord (indexPairWord (i,j)))
    (fun j => runs_pairIndexEntry i j)
  simpa only [pairIndexRow,input,wordBatch,List.flatMap_def,← List.ofFn_id,List.map_ofFn,Function.comp_def,id_eq] using
    Machine.runs_compose _ _ _ _ _ hp h

/-- Enumerate all ordered pairs of indices below the unary input count. -/
noncomputable def Machine.listIndexPairs : Machine :=
  (Machine.identityWord.pairOutput Machine.identityWord).compose (Machine.indexedBatch pairIndexRow)

theorem Machine.runs_listIndexPairs (n : ℕ) :
    Machine.listIndexPairs.runs (List.replicate n true) (wordBatch ((indexPairs n).map indexPairWord)) := by
  let word := List.replicate n true
  let row (i : Fin n) := wordBatch ((List.finRange n).map (fun j => indexPairWord (i,j)))
  have h₀ := Machine.runs_pairOutput _ _ word word word (Machine.runs_identityWord word) (Machine.runs_identityWord word)
  have h₁ := Machine.runs_indexedBatch pairIndexRow n word row (fun i => runs_pairIndexRow i)
  have hOut : (List.ofFn row).flatten = wordBatch ((indexPairs n).map indexPairWord) := by
    rw [show List.ofFn row = (List.finRange n).map row by rw [← List.ofFn_id,List.map_ofFn]; rfl]
    simp only [wordBatch,indexPairs,List.flatten_eq_flatMap,List.flatMap_map,row,List.flatMap_assoc,id_eq]
  rw [hOut] at h₁
  exact Machine.runs_compose _ _ _ _ _ h₀ h₁

end BoundedWeights
