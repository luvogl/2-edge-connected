module

public import Solution.Machines.QueryFields
import Solution.Machines.BatchLength
import Solution.Machines.BinaryFields
import Solution.Machines.BitFolds
import Solution.Machines.BoundedIndices
import Solution.Machines.Composition
import Solution.Machines.FixedRecords
import Solution.Machines.GraphHeader
import Solution.Machines.RecordProducts
import Solution.Machines.SharedBatches
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms
import Mathlib.Data.Finset.Sort

/-! Convert sorted families of fixed-width masks to framed records and back. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

@[expose] def familyMasks {n : ℕ} (F : Finset (Finset (Fin n))) : List Word :=
  @Multiset.sort Word (F.val.map setWord) (· ≤ ·) (fun _ _ => Classical.propDecidable _)
    inferInstance inferInstance inferInstance

lemma familyMasks_length {n : ℕ} (F : Finset (Finset (Fin n))) : (familyMasks F).length = F.card := by
  simp only [familyMasks,Multiset.length_sort,Multiset.card_map,Finset.card_def]

lemma mem_familyMasks {n : ℕ} (F : Finset (Finset (Fin n))) (w : Word) :
    w ∈ familyMasks F ↔ ∃ S ∈ F, setWord S = w := by
  simp only [familyMasks,Multiset.mem_sort,Multiset.mem_map,Finset.mem_def]

lemma familyMasks_width {n : ℕ} (F : Finset (Finset (Fin n))) :
    ∀ w ∈ familyMasks F, w.length = n := by
  intro w h
  obtain ⟨S,_,rfl⟩ := (mem_familyMasks F _).mp h
  exact List.length_ofFn

lemma familyWord_eq {n : ℕ} (F : Finset (Finset (Fin n))) : familyWord F = natWord F.card ++ (familyMasks F).flatten := by
  change natWord (familyMasks F).length ++ (familyMasks F).flatMap id = _
  rw [familyMasks_length,List.flatMap_def,List.map_id]

def Machine.frameFamily : Machine :=
  let width := Machine.keepFrameContext
  let family := Machine.takeFramePayload
  let count := family.compose Machine.readNatWord
  let masks := family.compose Machine.dropNatWord
  let unary := ((count.concatOutput masks).compose boundedBinaryIndexMachine).compose Machine.takeUnaryPrefix
  (unary.pairOutput (width.pairOutput masks)).compose
    (Machine.indexedBatch (Machine.fixedRecordAt.compose Machine.frameEntry))

theorem Machine.runs_frameMaskFamily {n : ℕ} (hWidth : 0 < n) (F : Finset (Finset (Fin n))) :
    Machine.frameFamily.runs (frameWord (List.replicate n true) (familyWord F)) (wordBatch (familyMasks F)) := by
  let xs := familyMasks F
  let input := frameWord (List.replicate n true) (familyWord F)
  have hf := Machine.runs_takeFramePayload (List.replicate n true) (familyWord F)
  have hc := Machine.runs_readNatWord F.card xs.flatten
  have hm := Machine.runs_dropNatWord F.card xs.flatten
  rw [← familyWord_eq] at hc hm
  have hl : xs.flatten.length = F.card * n := by
    have h : xs.map List.length = List.replicate F.card n := by
      apply List.ext_getElem
      · simp [xs,familyMasks_length]
      · intro i hi hj
        rw [List.getElem_map,List.getElem_replicate]
        exact familyMasks_width F _ (List.getElem_mem _)
    rw [List.length_flatten,h,List.sum_replicate,Nat.nsmul_eq_mul]
  have hRead := Machine.runs_boundedBinaryIndex F.card xs.flatten (by rw [hl]; exact Nat.le_mul_of_pos_right _ hWidth)
  have hPrefix : Machine.takeUnaryPrefix.runs (unaryIndexWord F.card ++ xs.flatten) (List.replicate F.card true) := by
    simpa only [unaryIndexWord,List.append_assoc,List.singleton_append] using Machine.runs_takeUnaryPrefix F.card xs.flatten
  have hArgs := Machine.runs_pairOutput _ _ input _ _
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ input _ _
      (Machine.runs_compose _ _ _ _ _ hf hc) (Machine.runs_compose _ _ _ _ _ hf hm)) hRead) hPrefix)
    (Machine.runs_pairOutput _ _ input _ _ (Machine.runs_keepFrameContext (List.replicate n true) (familyWord F))
      (Machine.runs_compose _ _ _ _ _ hf hm))
  have hLen : xs.length = F.card := familyMasks_length F
  let entry (i : Fin F.card) := batchEntryWord (xs.get (i.cast hLen.symm))
  have hBatch := Machine.runs_indexedBatch (Machine.fixedRecordAt.compose Machine.frameEntry)
    F.card (frameWord (List.replicate n true) xs.flatten) entry (fun i => by
      have h := Machine.runs_fixedRecordAt xs i.val n (by omega) (familyMasks_width F)
      exact Machine.runs_compose _ _ _ _ _ h (by
        simpa only [entry,frameWord,batchEntryWord,List.append_nil,List.get_eq_getElem,Fin.val_cast] using
          Machine.runs_frameEntry (xs.get (i.cast hLen.symm))))
  have hOut : (List.ofFn entry).flatten = wordBatch xs := by
    simp only [wordBatch,List.flatMap_def]
    congr 1
    apply List.ext_getElem
    · simp [hLen]
    · intro i hi hj
      simp only [List.getElem_ofFn,List.getElem_map,entry,List.get_eq_getElem,Fin.val_cast]
  rw [hOut] at hBatch
  exact Machine.runs_compose _ _ _ _ _ hArgs hBatch

theorem Machine.runs_frameFamily (G : Graph) (hWidth : 0 < G.m) (F : Finset (Edges G)) :
    Machine.frameFamily.runs (frameWord (List.replicate G.m true) (familyWord F)) (wordBatch (familyMasks F)) :=
  Machine.runs_frameMaskFamily hWidth F

def Machine.unframeFamily : Machine := Machine.batchLength.concatOutput (Machine.batch Machine.identityWord)

theorem Machine.runs_unframeMaskFamily {n : ℕ} (F : Finset (Finset (Fin n))) :
    Machine.unframeFamily.runs (wordBatch (familyMasks F)) (familyWord F) := by
  rw [familyWord_eq,← familyMasks_length F]
  apply Machine.runs_concatOutput
  · exact Machine.runs_batchLength _
  · simpa only [List.flatMap_def,List.map_id] using
      Machine.runs_batch_map Machine.identityWord (familyMasks F) id id (fun w _ => Machine.runs_identityWord w)

theorem Machine.runs_unframeFamily (G : Graph) (F : Finset (Edges G)) :
    Machine.unframeFamily.runs (wordBatch (familyMasks F)) (familyWord F) :=
  Machine.runs_unframeMaskFamily F

private def batchBit : Machine :=
  (Machine.takeFramePayload.pairOutput Machine.keepFrameContext).compose Machine.bitAt

private def unionBit : Machine := (Machine.mapSharedRecords batchBit).compose Machine.anyBit

private lemma runs_unionBit {n : ℕ} (xs : List (Finset (Fin n))) (i : Fin n) :
    unionBit.runs (frameWord (List.replicate i.val true) (wordBatch (xs.map setWord))) [decide (∃ S ∈ xs, i ∈ S)] := by
  have h := Machine.runs_mapSharedRecords batchBit (List.replicate i.val true) xs setWord
    (fun S => [decide (i ∈ S)]) (fun S _ => by
      have hb := Machine.runs_bitAt (setWord S) i.val (by simp only [setWord,List.length_ofFn]; exact i.isLt)
      simp only [setWord,List.getElem_ofFn,Fin.eta] at hb
      exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _
        (Machine.runs_takeFramePayload _ _) (Machine.runs_keepFrameContext _ _)) hb)
  have he : (xs.flatMap fun S => [decide (i ∈ S)]).any id = decide (∃ S ∈ xs, i ∈ S) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,List.mem_flatMap,List.mem_singleton,decide_eq_true_eq,id_eq]
    constructor
    · rintro ⟨b,⟨S,hS,rfl⟩,hb⟩
      exact ⟨S,hS,of_decide_eq_true hb⟩
    · rintro ⟨S,hS,hi⟩
      exact ⟨true,⟨S,hS,(decide_eq_true hi).symm⟩,rfl⟩
  exact Machine.runs_compose _ _ _ _ _ h (by rw [← he]; exact Machine.runs_anyBit _)

/-- Take the union of a list of framed masks. The width is the outer unary field. -/
def Machine.unionMasks : Machine := Machine.indexedBatch unionBit

theorem Machine.runs_unionMasks {n : ℕ} (xs : List (Finset (Fin n))) :
    Machine.unionMasks.runs (frameWord (List.replicate n true) (wordBatch (xs.map setWord)))
      (setWord (xs.toFinset.biUnion id)) := by
  have h := Machine.runs_indexedBatch unionBit n (wordBatch (xs.map setWord))
    (fun i => [decide (∃ S ∈ xs, i ∈ S)]) (runs_unionBit xs)
  rw [flatten_ofFn_singleton] at h
  have he : (List.ofFn fun i : Fin n => decide (∃ S ∈ xs, i ∈ S)) = setWord (xs.toFinset.biUnion id) := by
    apply congrArg List.ofFn
    funext i
    exact decide_eq_decide.mpr (by simp only [mem_biUnion,List.mem_toFinset,id_eq])
  rwa [he] at h

end WeightedECSS
