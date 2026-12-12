module

public import Solution.Machines.Framing
public import Solution.Machines.Batch
import Solution.Machines.BinaryFields
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.TrimSuffix
import Solution.Machines.WordFolds
import Solution.Machines.WordTransforms

/-! Retrieve a bit or a framed record by a unary index. -/

public section
set_option autoImplicit false

namespace BoundedWeights

noncomputable def skipCounted (drop : Machine) : Machine :=
  let ticks := Machine.keepFrameContext.compose (Machine.mapWord (fun _ => [false]) [])
  let jobs := Machine.takeFramePayload.pairOutput ticks
  jobs.compose (Machine.foldWords (Machine.keepFrameContext.compose drop))

private lemma tick_word (n : ℕ) : wordBatch (List.replicate n []) = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,wordBatch,List.flatMap_cons,batchEntryWord,List.length_nil,List.replicate_zero,
      List.nil_append,List.cons_append] at ih ⊢
    rw [ih]

private lemma skipTrace {α : Type} (drop : Machine) (enc : α → Word)
    (h : ∀ a w, drop.runs (enc a ++ w) w) (records : List α) (suffix : Word)
    (i : ℕ) (hi : i ≤ records.length) :
    NonincreasingWordFold (Machine.keepFrameContext.compose drop) (records.flatMap enc ++ suffix)
      (List.replicate i []) ((records.drop i).flatMap enc ++ suffix) := by
  induction i generalizing records with
  | zero => exact .nil _
  | succ i ih =>
    cases records with
    | nil => simp at hi
    | cons a records =>
      have hnext := ih records (by simpa only [List.length_cons,Nat.succ_le_succ_iff] using hi)
      let state := enc a ++ (records.flatMap enc ++ suffix)
      let next := records.flatMap enc ++ suffix
      have hs := Machine.runs_keepFrameContext state []
      have hstep := Machine.runs_compose _ _ _ _ _ hs (h a next)
      have hwidth : next.length ≤ state.length := by
        change (records.flatMap enc ++ suffix).length ≤ (enc a ++ (records.flatMap enc ++ suffix)).length
        simpa only [List.length_append] using
          Nat.le_add_left (records.flatMap enc ++ suffix).length (enc a).length
      simpa only [state,next,List.flatMap_cons,List.append_assoc,List.drop_succ_cons,List.replicate_succ] using
        WordFoldTrace.cons hstep hwidth hnext

theorem runs_skipCounted {α : Type} (drop : Machine) (enc : α → Word)
    (h : ∀ a w, drop.runs (enc a ++ w) w) (records : List α) (suffix : Word)
    (i : ℕ) (hi : i ≤ records.length) :
    (skipCounted drop).runs (frameWord (List.replicate i true) (records.flatMap enc ++ suffix))
      ((records.drop i).flatMap enc ++ suffix) := by
  let count := List.replicate i true
  let state := records.flatMap enc ++ suffix
  have ht := Machine.runs_mapWord (fun _ => [false]) [] count
  have hbits : count.flatMap (fun _ => [false]) = List.replicate i false := by
    simp [count,← List.map_eq_flatMap,List.map_replicate]
  rw [hbits,List.append_nil,← tick_word] at ht
  have hlen := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext count state) ht
  have hp := Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_takeFramePayload count state) hlen
  exact Machine.runs_compose _ _ _ _ _ hp
    (Machine.runs_foldWords_nonincreasing _ _ _ _ (skipTrace drop enc h records suffix i hi))

/-- Read the record at a unary index inside a batch. -/
noncomputable def Machine.batchAt : Machine :=
  (skipCounted Machine.takeFramePayload).compose Machine.keepFrameContext

theorem Machine.runs_batchAt (entries : List Word) (i : ℕ) (hi : i < entries.length) :
    Machine.batchAt.runs (frameWord (List.replicate i true) (wordBatch entries)) entries[i] := by
  have hdrop (w tail : Word) : Machine.takeFramePayload.runs (batchEntryWord w ++ tail) tail := by
    simpa only [batchEntryWord,frameWord,List.append_assoc,List.cons_append] using Machine.runs_takeFramePayload w tail
  have hs := runs_skipCounted Machine.takeFramePayload batchEntryWord hdrop entries [] i hi.le
  rw [List.append_nil,List.append_nil,List.drop_eq_getElem_cons hi,List.flatMap_cons] at hs
  have hr : Machine.keepFrameContext.runs (batchEntryWord entries[i] ++ wordBatch (entries.drop (i+1))) entries[i] := by
    simpa only [batchEntryWord,frameWord,List.append_assoc,List.cons_append] using
      Machine.runs_keepFrameContext entries[i] (wordBatch (entries.drop (i+1)))
  exact Machine.runs_compose _ _ _ _ _ hs hr

/-- Read one bit at a unary index inside a payload. -/
noncomputable def Machine.bitAt : Machine := (skipCounted Machine.dropBit).compose Machine.firstBit

theorem Machine.runs_bitAt (w : Word) (i : ℕ) (hi : i < w.length) :
    Machine.bitAt.runs (frameWord (List.replicate i true) w) [w[i]] := by
  have hs := runs_skipCounted Machine.dropBit (fun b => [b])
    (fun b tail => Machine.runs_dropBit b tail) w [] i hi.le
  rw [List.flatMap_singleton',List.flatMap_singleton',List.append_nil,List.append_nil,List.drop_eq_getElem_cons hi] at hs
  exact Machine.runs_compose _ _ _ _ _ hs (Machine.runs_firstBit w[i] (w.drop (i+1)))

/-- Drop the given number of binary natural-number fields. -/
noncomputable def Machine.dropNatWords : Machine := skipCounted Machine.dropNatWord

theorem Machine.runs_dropNatWords (records : List ℕ) (suffix : Word) (i : ℕ) (hi : i ≤ records.length) :
    Machine.dropNatWords.runs (frameWord (List.replicate i true) (records.flatMap natWord ++ suffix))
      ((records.drop i).flatMap natWord ++ suffix) :=
  runs_skipCounted Machine.dropNatWord natWord Machine.runs_dropNatWord records suffix i hi

/-- Read the complete binary word for the first natural-number field. -/
noncomputable def Machine.readNatWord : Machine :=
  (Machine.dropNatWord.pairOutput Machine.identityWord).compose Machine.trimSuffix

theorem Machine.runs_readNatWord (n : ℕ) (suffix : Word) :
    Machine.readNatWord.runs (natWord n ++ suffix) (natWord n) :=
  Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_dropNatWord n suffix)
    (Machine.runs_identityWord (natWord n ++ suffix))) (Machine.runs_trimSuffix suffix (natWord n) suffix rfl)

noncomputable def Machine.natWordAt : Machine := Machine.dropNatWords.compose Machine.readNatWord

theorem Machine.runs_natWordAt (records : List ℕ) (suffix : Word) (i : ℕ) (hi : i < records.length) :
    Machine.natWordAt.runs (frameWord (List.replicate i true) (records.flatMap natWord ++ suffix))
      (natWord records[i]) := by
  have h := Machine.runs_dropNatWords records suffix i hi.le
  rw [List.drop_eq_getElem_cons hi,List.flatMap_cons,List.append_assoc] at h
  exact Machine.runs_compose _ _ _ _ _ h (Machine.runs_readNatWord _ _)

/-- Drop the specified number of reduced rational fields. -/
noncomputable def Machine.dropRatWords : Machine := skipCounted Machine.dropRatWord

theorem Machine.runs_dropRatWords (records : List ℚ) (suffix : Word) (i : ℕ) (hi : i ≤ records.length) :
    Machine.dropRatWords.runs (frameWord (List.replicate i true) (records.flatMap ratWord ++ suffix))
      ((records.drop i).flatMap ratWord ++ suffix) :=
  runs_skipCounted Machine.dropRatWord ratWord Machine.runs_dropRatWord records suffix i hi

noncomputable def Machine.readRatWord : Machine :=
  (Machine.dropRatWord.pairOutput Machine.identityWord).compose Machine.trimSuffix

theorem Machine.runs_readRatWord (q : ℚ) (suffix : Word) :
    Machine.readRatWord.runs (ratWord q ++ suffix) (ratWord q) :=
  Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_dropRatWord q suffix)
    (Machine.runs_identityWord (ratWord q ++ suffix))) (Machine.runs_trimSuffix suffix (ratWord q) suffix rfl)

noncomputable def Machine.ratWordAt : Machine := Machine.dropRatWords.compose Machine.readRatWord

theorem Machine.runs_ratWordAt (records : List ℚ) (suffix : Word) (i : ℕ) (hi : i < records.length) :
    Machine.ratWordAt.runs (frameWord (List.replicate i true) (records.flatMap ratWord ++ suffix))
      (ratWord records[i]) := by
  have h := Machine.runs_dropRatWords records suffix i hi.le
  rw [List.drop_eq_getElem_cons hi,List.flatMap_cons,List.append_assoc] at h
  exact Machine.runs_compose _ _ _ _ _ h (Machine.runs_readRatWord _ _)

@[expose] def edgeRowWord (G : Graph) (e : E G) : Word :=
  natWord (G.ends e).1.val ++ natWord (G.ends e).2.val ++ ratWord (G.c e)

/-- Read an indexed graph row from its unframed row list. -/
noncomputable def Machine.edgeRowAt : Machine :=
  (skipCounted Machine.dropEdgeRow).compose
    ((Machine.dropEdgeRow.pairOutput Machine.identityWord).compose Machine.trimSuffix)

theorem Machine.runs_edgeRowAt (G : Graph) (es : List (E G)) (suffix : Word) (i : ℕ) (hi : i < es.length) :
    Machine.edgeRowAt.runs (frameWord (List.replicate i true) (es.flatMap (edgeRowWord G) ++ suffix))
      (edgeRowWord G es[i]) := by
  have hd (e : E G) (w : Word) : Machine.dropEdgeRow.runs (edgeRowWord G e ++ w) w :=
    Machine.runs_dropEdgeRow G e w
  have h := runs_skipCounted Machine.dropEdgeRow (edgeRowWord G) hd es suffix i hi.le
  rw [List.drop_eq_getElem_cons hi,List.flatMap_cons,List.append_assoc] at h
  let record := edgeRowWord G es[i]
  let rest := (es.drop (i+1)).flatMap (edgeRowWord G) ++ suffix
  have hr := Machine.runs_pairOutput _ _ (record ++ rest) _ _ (hd es[i] rest)
    (Machine.runs_identityWord (record ++ rest))
  exact Machine.runs_compose _ _ _ _ _ h
    (Machine.runs_compose _ _ _ _ _ hr (Machine.runs_trimSuffix rest record rest rfl))

end BoundedWeights
