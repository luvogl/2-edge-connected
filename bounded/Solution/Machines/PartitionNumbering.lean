module

public import Solution.Machines.Batch
public import Solution.Machines.Framing
import Solution.Machines.Composition
import Solution.Machines.FilterWords
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedBatches
import Solution.Machines.MaskMinimum
import Solution.Machines.MaskRanks
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Number the parts of a finite partition by the least label in each mask. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

structure FinPartition (n : ℕ) where
  part : Fin n → Finset (Fin n)
  self_mem : ∀ v, v ∈ part v
  part_eq : ∀ {u v}, v ∈ part u → part v = part u

namespace FinPartition

variable {n : ℕ} (P : FinPartition n)

@[expose] def representative (v : Fin n) : Fin n := (P.part v).min' ⟨v,P.self_mem v⟩

lemma representative_mem_part (v : Fin n) : P.representative v ∈ P.part v := min'_mem _ _

lemma representative_eq_of_mem {u v : Fin n} (h : v ∈ P.part u) :
    P.representative u = P.representative v := by
  apply le_antisymm
  · exact min'_le _ _ (P.part_eq h ▸ P.representative_mem_part v)
  · exact min'_le _ _ ((P.part_eq h).symm ▸ P.representative_mem_part u)

@[expose] def representatives : Finset (Fin n) := univ.filter fun v => P.representative v = v

lemma representative_mem (v : Fin n) : P.representative v ∈ P.representatives :=
  mem_filter.mpr ⟨mem_univ _, (P.representative_eq_of_mem (P.representative_mem_part v)).symm⟩

@[expose] def rank (v : Fin n) : Fin P.representatives.card :=
  (P.representatives.orderIsoOfFin rfl).symm ⟨P.representative v,P.representative_mem v⟩

lemma rank_val (v : Fin n) :
    (P.rank v).val = (P.representatives.sort).idxOf (P.representative v) :=
  orderIsoOfFin_symm_apply _ _ _

end FinPartition

open FinPartition

private local instance {n : ℕ} (A : Finset (Fin n)) (e : Fin n) : Decidable (firstSelected A e) := by
  unfold firstSelected
  infer_instance

private lemma first_selected_rep {n : ℕ} (P : FinPartition n) (u i : Fin n) :
    firstSelected (P.part u) i ↔ P.representative u = i := by
  constructor
  · intro h
    apply le_antisymm (min'_le _ _ h.1)
    exact le_of_not_gt (fun ht => h.2 ⟨P.representative u,P.representative_mem_part u,ht⟩)
  · rintro rfl
    exact ⟨P.representative_mem_part u,
      fun ⟨v,hv,hlt⟩ => (not_lt_of_ge (min'_le _ _ hv)) hlt⟩

@[expose] def partitionRows {n : ℕ} (P : FinPartition n) : List Word :=
  List.ofFn fun u : Fin n => setWord (P.part u)

@[expose] def partitionInput {n : ℕ} (P : FinPartition n) : Word :=
  frameWord (List.replicate n true) (wordBatch (partitionRows P))

private noncomputable def representativeFlag : Machine :=
  let index := Machine.keepFrameContext
  let table := Machine.takeFramePayload.compose Machine.takeFramePayload
  let row := (index.pairOutput table).compose Machine.batchAt
  (index.pairOutput row).compose Machine.firstSelectedBit

private lemma runs_representativeFlag {n : ℕ} (P : FinPartition n) (v : Fin n) :
    representativeFlag.runs (frameWord (List.replicate v.val true) (partitionInput P))
      [decide (v ∈ P.representatives)] := by
  let n := List.replicate n true
  let i := List.replicate v.val true
  let table := wordBatch (partitionRows P)
  let input := frameWord i (partitionInput P)
  have hi := Machine.runs_keepFrameContext i (partitionInput P)
  have ht := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload i (partitionInput P))
    (Machine.runs_takeFramePayload n table)
  have hAt := Machine.runs_batchAt (partitionRows P) v.val (by simp [partitionRows])
  simp only [partitionRows,List.getElem_ofFn,Fin.eta] at hAt
  have hRow := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi ht) hAt
  have hp := Machine.runs_pairOutput _ _ input _ _ hi hRow
  have h := Machine.runs_compose _ _ _ _ _ hp (Machine.runs_firstSelectedBit (P.part v) v)
  have he : decide (firstSelected (P.part v) v) = decide (v ∈ P.representatives) :=
    decide_eq_decide.mpr (by rw [first_selected_rep]; simp [representatives])
  rw [he] at h
  exact h

private noncomputable def representativeMask : Machine :=
  (Machine.keepFrameContext.pairOutput Machine.identityWord).compose (Machine.indexedBatch representativeFlag)

private lemma runs_representativeMask {n : ℕ} (P : FinPartition n) :
    representativeMask.runs (partitionInput P) (setWord P.representatives) := by
  let width := List.replicate n true
  let table := wordBatch (partitionRows P)
  let input := partitionInput P
  have hn := Machine.runs_keepFrameContext width table
  have h := Machine.runs_indexedBatch representativeFlag n input
    (fun v => [decide (v ∈ P.representatives)]) (runs_representativeFlag P)
  rw [flatten_ofFn_singleton] at h
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hn (Machine.runs_identityWord _)) h

private def vertexLookupArgs {n : ℕ} (P : FinPartition n) (v : Fin n) : Word :=
  frameWord (setWord (P.part v)) (setWord P.representatives)

private noncomputable def selectVertexRank : Machine :=
  let index := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let row := args.compose Machine.keepFrameContext
  let flags := args.compose Machine.takeFramePayload
  let choose := (index.pairOutput row).compose Machine.firstSelectedBit
  let rank := (index.pairOutput flags).compose Machine.maskRank
  (choose.concatOutput rank).compose Machine.keepWhenBit

private lemma runs_selectVertexRank {n : ℕ} (P : FinPartition n) (v i : Fin n) :
    selectVertexRank.runs (frameWord (List.replicate i.val true) (vertexLookupArgs P v))
      (if P.representative v = i then natWord (P.rank v).val else []) := by
  let row := setWord (P.part v)
  let flags := setWord P.representatives
  let index := List.replicate i.val true
  let args := vertexLookupArgs P v
  let input := frameWord index args
  have hi := Machine.runs_keepFrameContext index args
  have ha := Machine.runs_takeFramePayload index args
  have hr := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext row flags)
  have hf := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload row flags)
  have hc := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hr)
    (Machine.runs_firstSelectedBit (P.part v) i)
  rw [decide_eq_decide.mpr (first_selected_rep P v i)] at hc
  have hraw := Machine.runs_maskPrefixCount flags i.val (by simp [flags,setWord])
  let rank := natWord ((flags.take i.val).countP id)
  have hRank := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hf) hraw
  have hOut := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ input _ _ hc hRank)
    (Machine.runs_keepWhenBit (decide (P.representative v = i)) rank)
  by_cases he : P.representative v = i
  · subst i
    have hExact := Machine.runs_maskRank P.representatives (P.representative v) (P.representative_mem v)
    rw [← P.rank_val] at hExact
    have hRank' := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hf) hExact
    rw [decide_eq_true rfl] at hc
    simpa only [selectVertexRank,input,index,args,ite_true] using Machine.runs_compose _ _ _ _ _
      (Machine.runs_concatOutput _ _ input _ _ hc hRank')
      (Machine.runs_keepWhenBit true (natWord (P.rank v).val))
  · simpa only [selectVertexRank,input,index,args,ite_eq_right he,decide_eq_false he,
      Bool.false_eq_true,ite_false] using hOut

private noncomputable def vertexRankRow : Machine :=
  let index := Machine.keepFrameContext
  let dataWord := Machine.takeFramePayload
  let payload := dataWord.compose Machine.keepFrameContext
  let width := payload.compose Machine.keepFrameContext
  let table := payload.compose Machine.takeFramePayload
  let row := (index.pairOutput table).compose Machine.batchAt
  let reps := dataWord.compose Machine.takeFramePayload
  (width.pairOutput (row.pairOutput reps)).compose (Machine.indexedBatch selectVertexRank)

private lemma only_rank {n : ℕ} (P : FinPartition n) (v : Fin n) :
    (List.ofFn fun i : Fin n => if P.representative v = i then natWord (P.rank v).val else []).flatten =
      natWord (P.rank v).val := by
  rw [List.ofFn_eq_map,List.flatten_eq_flatMap,List.flatMap_map]
  let key := P.representative v
  let rank := natWord (P.rank v).val
  change (List.finRange n).flatMap (fun i => if key = i then rank else []) = rank
  have h (l : List (Fin n)) (hn : l.Nodup) :
      l.flatMap (fun i => if key = i then rank else []) = if key ∈ l then rank else [] := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have hl := List.nodup_cons.mp hn
      by_cases he : key = i
      · subst i
        simp [hl.1,ih hl.2]
      · simp [he,ih hl.2]
  rw [h _ (List.nodup_finRange _),ite_eq_left (List.mem_finRange _)]

private lemma runs_vertexRankRow {n : ℕ} (P : FinPartition n) (v : Fin n) :
    vertexRankRow.runs (frameWord (List.replicate v.val true) (frameWord (partitionInput P) (setWord P.representatives)))
      (natWord (P.rank v).val) := by
  let width := List.replicate n true
  let table := wordBatch (partitionRows P)
  let flags := setWord P.representatives
  let dataWord := frameWord (partitionInput P) flags
  let index := List.replicate v.val true
  let input := frameWord index dataWord
  have hi := Machine.runs_keepFrameContext index dataWord
  have hd := Machine.runs_takeFramePayload index dataWord
  have hp := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext (partitionInput P) flags)
  have hw := Machine.runs_compose _ _ _ _ _ hp (Machine.runs_keepFrameContext width table)
  have ht := Machine.runs_compose _ _ _ _ _ hp (Machine.runs_takeFramePayload width table)
  have hf := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload (partitionInput P) flags)
  have ha := Machine.runs_batchAt (partitionRows P) v.val (by simp [partitionRows])
  simp only [partitionRows,List.getElem_ofFn,Fin.eta] at ha
  have hr := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi ht) ha
  have hArgs := Machine.runs_pairOutput _ _ input _ _ hr hf
  have hb := Machine.runs_indexedBatch selectVertexRank n (vertexLookupArgs P v) _ (runs_selectVertexRank P v)
  rw [only_rank] at hb
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hw hArgs) hb


noncomputable def Machine.partitionCount : Machine := representativeMask.compose Machine.unaryMaskCount

theorem Machine.runs_partitionCount {n : ℕ} (P : FinPartition n) :
    Machine.partitionCount.runs (partitionInput P) (List.replicate P.representatives.card true ++ [false]) := by
  have h := Machine.runs_unaryMaskCount (setWord P.representatives)
  rw [setWord_countP] at h
  exact Machine.runs_compose _ _ _ _ _ (runs_representativeMask P) h

noncomputable def Machine.partitionRanks : Machine :=
  (Machine.keepFrameContext.pairOutput (Machine.identityWord.pairOutput representativeMask)).compose
    (Machine.indexedBatch vertexRankRow)

theorem Machine.runs_partitionRanks {n : ℕ} (P : FinPartition n) :
    Machine.partitionRanks.runs (partitionInput P) (List.ofFn fun v => natWord (P.rank v).val).flatten := by
  let width := List.replicate n true
  let table := wordBatch (partitionRows P)
  have hn := Machine.runs_keepFrameContext width table
  have ha := Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_identityWord (partitionInput P)) (runs_representativeMask P)
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hn ha)
    (Machine.runs_indexedBatch vertexRankRow n _ _ (runs_vertexRankRow P))

end BoundedWeights
