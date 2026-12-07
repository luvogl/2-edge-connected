module

public import Solution.ThinSets.ShadowPriceEncoding
import Solution.Machines.FixedRecords

/-! Read the reference masks in their serialized order and compute their prices. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

lemma setWord_inj {n : ℕ} : Function.Injective (@setWord n) := by
  intro A B h
  ext i
  have hi : i.val < (setWord A).length := by simpa only [setWord,List.length_ofFn] using i.isLt
  have he := List.getElem_of_eq h hi
  simp only [setWord,List.getElem_ofFn,Fin.eta] at he
  exact decide_eq_decide.mp he

namespace ThinInput

@[expose] def referenceMask (a : ThinInput) (i : Fin a.U.card) : Word :=
  a.referenceMasks.get (i.cast a.referenceMasks_length.symm)

lemma refMask_member (a : ThinInput) (i : Fin a.U.card) : ∃ P : a.U, setWord P.val = a.referenceMask i := by
  have h : a.referenceMask i ∈ a.referenceMasks := List.get_mem ..
  rw [referenceMasks,Multiset.mem_sort,Multiset.mem_map] at h
  obtain ⟨P,hP,hEq⟩ := h
  exact ⟨⟨P,hP⟩,hEq⟩

@[expose] def referenceAt (a : ThinInput) (i : Fin a.U.card) : a.U := (a.refMask_member i).choose

lemma referenceAt_word (a : ThinInput) (i : Fin a.U.card) :
    setWord (a.referenceAt i).val = a.referenceMask i := (a.refMask_member i).choose_spec

lemma referenceAt_surjective (a : ThinInput) : Function.Surjective a.referenceAt := by
  intro P
  have h : setWord P.val ∈ a.referenceMasks := by
    rw [referenceMasks,Multiset.mem_sort,Multiset.mem_map]
    exact ⟨P.val,P.property,rfl⟩
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp h
  let j := i.cast a.referenceMasks_length
  have hWord : setWord (a.referenceAt j).val = setWord P.val := (a.referenceAt_word j).trans hi
  exact ⟨j,Subtype.ext (setWord_inj hWord)⟩

lemma referenceAt_injective (a : ThinInput) : Function.Injective a.referenceAt := by
  have hNodup : a.referenceMasks.Nodup := by
    apply Multiset.coe_nodup.mp
    rw [referenceMasks,Multiset.sort_eq]
    exact a.U.nodup.map setWord_inj
  intro i j h
  have hm : a.referenceMask i = a.referenceMask j := by
    rw [← a.referenceAt_word,← a.referenceAt_word,h]
  have he := hNodup.injective_get hm
  exact Fin.ext (congrArg (fun k : Fin a.referenceMasks.length => k.val) he)

@[expose] def referenceOrder (a : ThinInput) : Fin a.U.card ≃ a.U :=
  Equiv.ofBijective a.referenceAt ⟨a.referenceAt_injective,a.referenceAt_surjective⟩

private def backupData (a : ThinInput) : Word :=
  frameWord (List.replicate a.G.m true) (frameWord a.referenceMasks.flatten a.providerData)

private def backupDataQuery : WordQuery word backupData := edgeSize.pair (inputReferenceBody.pair inputProviderData)

abbrev BackupRequest := (a : ThinInput) × Fin a.U.card

private def backupInput (x : BackupRequest) : Word := frameWord (List.replicate x.2.val true) (backupData x.1)

private def rawBackupMask : WordQuery backupInput (fun x => setWord (x.1.referenceAt x.2).val) :=
  let parts := WordQuery.id backupInput
  (parts.left.pair (parts.right.left.pair parts.right.right.left)).mapOutput Machine.fixedRecordAt fun x => by
    have hi : x.2.val < x.1.referenceMasks.length := x.2.isLt.trans_eq x.1.referenceMasks_length.symm
    have h := Machine.runs_fixedRecordAt x.1.referenceMasks x.2.val x.1.G.m hi (fun w hw => by
      rw [referenceMasks,Multiset.mem_sort,Multiset.mem_map] at hw
      obtain ⟨P,_,rfl⟩ := hw
      exact List.length_ofFn)
    rw [x.1.referenceAt_word]
    exact h

@[expose] def backupRecord (a : ThinInput) (i : Fin a.U.card) : Word :=
  let P := (a.referenceAt i).val
  frameWord (setWord P) (ratWord (a.G.shadowPrice a.T P))

private def backupEntry : WordQuery backupInput (fun x => x.1.backupRecord x.2) :=
  let shared := (WordQuery.id backupInput).right.right.right
  let price := (rawBackupMask.pair shared).pipe
    (priceByMask.reindex (fun x : BackupRequest => ⟨x.1,(x.1.referenceAt x.2).val⟩))
  rawBackupMask.pair price

def backupTable : WordQuery word (fun a => wordBatch (List.ofFn a.backupRecord)) :=
  WordQuery.indexedFramed (n := fun a : ThinInput => a.U.card) (dataWord := backupData)
    (entry := backupRecord) (referenceSize.pair backupDataQuery) backupEntry

end ThinInput
end BoundedWeights
