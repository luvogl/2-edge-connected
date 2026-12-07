module

public import Solution.Machines.Framing
public import Solution.Machines.Batch
import Solution.Machines.BitFolds
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.EdgeEndpoints
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedBatches
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Select between equal-width masks and replace a mask in a batch. -/

public section
set_option autoImplicit false

namespace BoundedWeights

private noncomputable def selectMaskBit : Machine :=
  let dataWord := Machine.takeFramePayload
  let condition := dataWord.compose (Machine.keepFrameContext.compose Machine.firstBit)
  let masks := dataWord.compose Machine.takeFramePayload
  let atLabel := Machine.keepFrameContext
  let left := (atLabel.pairOutput (masks.compose Machine.keepFrameContext)).compose Machine.bitAt
  let right := (atLabel.pairOutput (masks.compose Machine.takeFramePayload)).compose Machine.bitAt
  (condition.andQuery left).orQuery (condition.negateBit.andQuery right)

private lemma runs_selectMaskBit (b : Bool) (a c : Word) (i : ℕ) (ha : i < a.length) (hc : i < c.length) :
    selectMaskBit.runs (frameWord (List.replicate i true) (frameWord [b] (frameWord a c)))
      [if b then a[i] else c[i]] := by
  let masks := frameWord a c
  let context := frameWord [b] masks
  let index := List.replicate i true
  let input := frameWord index context
  have hData := Machine.runs_takeFramePayload index context
  have hFlag := Machine.runs_compose _ _ _ _ _ hData
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext [b] masks) (Machine.runs_firstBit b []))
  have hMasks := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_takeFramePayload [b] masks)
  have hi := Machine.runs_keepFrameContext index context
  have hA := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi
    (Machine.runs_compose _ _ _ _ _ hMasks (Machine.runs_keepFrameContext a c))) (Machine.runs_bitAt a i ha)
  have hC := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi
    (Machine.runs_compose _ _ _ _ _ hMasks (Machine.runs_takeFramePayload a c))) (Machine.runs_bitAt c i hc)
  have h := Machine.runs_orQuery _ _ (Machine.runs_andQuery _ _ hFlag hA)
    (Machine.runs_andQuery _ _ (Machine.runs_negateBit _ hFlag) hC)
  cases b <;> simpa only [selectMaskBit,input,index,context,masks,Bool.false_eq_true,ite_false,ite_true,
    Bool.false_and,Bool.true_and,Bool.false_or,Bool.or_false,Bool.not_false,Bool.not_true] using h

noncomputable def Machine.selectMask : Machine :=
  let size := Machine.takeFramePayload.compose
    (Machine.keepFrameContext.compose (Machine.mapWord (fun _ => [true]) []))
  (size.pairOutput Machine.identityWord).compose (Machine.indexedBatch selectMaskBit)

theorem Machine.runs_selectMask (b : Bool) (a c : Word) (h : a.length = c.length) :
    Machine.selectMask.runs (frameWord [b] (frameWord a c)) (if b then a else c) := by
  let masks := frameWord a c
  let input := frameWord [b] masks
  have hLen := Machine.runs_mapWord (fun _ => [true]) [] a
  simp only [← List.map_eq_flatMap,List.map_const',List.append_nil] at hLen
  have hSize := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload [b] masks)
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext a c) hLen)
  have hPrep := Machine.runs_pairOutput _ _ input _ _ hSize (Machine.runs_identityWord input)
  let answer (i : Fin a.length) := [if b then a.get i else c.get ⟨i.val,h ▸ i.isLt⟩]
  have hj := Machine.runs_indexedBatch selectMaskBit a.length input answer (fun i =>
    runs_selectMaskBit b a c i.val i.isLt (h ▸ i.isLt))
  have ho : (List.ofFn answer).flatten = (if b then a else c) := by
    dsimp only [answer]
    rw [flatten_ofFn_singleton]
    cases b
    · simp only [Bool.false_eq_true,ite_false]
      apply List.ext_getElem
      · simp [h]
      · intro i _ _
        simp only [List.getElem_ofFn,List.get_eq_getElem]
    · simp only [ite_true]
      apply List.ext_getElem
      · simp
      · intro i _ _
        simp only [List.getElem_ofFn,List.get_eq_getElem]
  rw [ho] at hj
  exact Machine.runs_compose _ _ _ _ _ hPrep hj

/-- Run the mask queries on the same input, selecting with the flag query. -/
noncomputable def Machine.selectMaskQuery (cond yes no : Machine) : Machine :=
  (cond.pairOutput (yes.pairOutput no)).compose Machine.selectMask

theorem Machine.runs_selectMaskQuery (cond yes no : Machine) {w a b : Word} {flag : Bool}
    (hc : cond.runs w [flag]) (ha : yes.runs w a) (hb : no.runs w b) (hLen : a.length = b.length) :
    (Machine.selectMaskQuery cond yes no).runs w (if flag then a else b) :=
  Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ w _ _ hc (Machine.runs_pairOutput _ _ w _ _ ha hb))
    (Machine.runs_selectMask flag a b hLen)

private noncomputable def replaceQuery : Machine :=
  let tail₁ := Machine.takeFramePayload
  let tail₂ := tail₁.compose tail₁
  let tail₃ := tail₁.compose tail₂
  let tail₄ := tail₁.compose tail₃
  let cond := Machine.contextUnaryField.equalUnaryQuery (tail₁.compose Machine.contextUnaryField)
  let yes := tail₂.compose Machine.keepFrameContext
  let no := (Machine.keepFrameContext.pairOutput tail₄).compose Machine.batchAt
  (Machine.selectMaskQuery cond yes no).compose Machine.frameEntry

private lemma runs_replaceQuery (masks : List Word) (k i : ℕ) (hi : i < masks.length) (replacement : Word)
    (hw : ∀ u ∈ masks, u.length = replacement.length) :
    replaceQuery.runs (frameWord (List.replicate i true)
      (frameWord (List.replicate k true) (frameWord replacement
        (frameWord (List.replicate masks.length true) (wordBatch masks)))))
      (batchEntryWord (if i = k then replacement else masks[i])) := by
  let dataWord := frameWord (List.replicate masks.length true) (wordBatch masks)
  let edit := frameWord replacement dataWord
  let shared := frameWord (List.replicate k true) edit
  let query := frameWord (List.replicate i true) shared
  have h₁ := Machine.runs_takeFramePayload (List.replicate i true) shared
  have h₂ := Machine.runs_compose _ _ _ _ _ h₁ (Machine.runs_takeFramePayload (List.replicate k true) edit)
  have h₃ := Machine.runs_compose _ _ _ _ _ h₁ (Machine.runs_compose _ _ _ _ _
    (Machine.runs_takeFramePayload (List.replicate k true) edit) (Machine.runs_takeFramePayload replacement dataWord))
  have h₄ := Machine.runs_compose _ _ _ _ _ h₁ (Machine.runs_compose _ _ _ _ _
    (Machine.runs_takeFramePayload (List.replicate k true) edit) (Machine.runs_compose _ _ _ _ _
      (Machine.runs_takeFramePayload replacement dataWord)
      (Machine.runs_takeFramePayload (List.replicate masks.length true) (wordBatch masks))))
  have hCond := Machine.runs_equalUnaryQuery _ _
    (Machine.runs_contextUnaryField i shared) (Machine.runs_compose _ _ _ _ _ h₁ (Machine.runs_contextUnaryField k edit))
  have hYes := Machine.runs_compose _ _ _ _ _ h₂ (Machine.runs_keepFrameContext replacement dataWord)
  have hNo := Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ query _ _ (Machine.runs_keepFrameContext (List.replicate i true) shared) h₄)
    (Machine.runs_batchAt masks i hi)
  have hSel := Machine.runs_selectMaskQuery _ _ _ hCond hYes hNo (hw _ (List.getElem_mem hi)).symm
  simp only [decide_eq_true_eq] at hSel
  have hOut := Machine.runs_frameEntry (if i = k then replacement else masks[i])
  rw [show frameWord (if i = k then replacement else masks[i]) [] =
      batchEntryWord (if i = k then replacement else masks[i]) by simp [frameWord,batchEntryWord]] at hOut
  exact Machine.runs_compose _ _ _ _ _ hSel hOut

/-- Replace one mask, keeping the width of each record fixed. -/
noncomputable def Machine.replaceMaskAt : Machine :=
  let size := Machine.takeFramePayload.compose
    (Machine.takeFramePayload.compose Machine.keepFrameContext)
  (size.pairOutput Machine.identityWord).compose (Machine.indexedBatch replaceQuery)

theorem Machine.runs_replaceMaskAt (masks : List Word) (k : ℕ) (replacement : Word)
    (hw : ∀ u ∈ masks, u.length = replacement.length) :
    Machine.replaceMaskAt.runs (frameWord (List.replicate k true)
      (frameWord replacement (frameWord (List.replicate masks.length true) (wordBatch masks))))
      (wordBatch (masks.set k replacement)) := by
  let width := List.replicate masks.length true
  let dataWord := frameWord width (wordBatch masks)
  let edit := frameWord replacement dataWord
  let input := frameWord (List.replicate k true) edit
  have hWidth := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (List.replicate k true) edit)
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload replacement dataWord)
      (Machine.runs_keepFrameContext width (wordBatch masks)))
  have hPrep := Machine.runs_pairOutput _ _ input _ _ hWidth (Machine.runs_identityWord input)
  let answer (i : Fin masks.length) := batchEntryWord (if i.val = k then replacement else masks[i.val])
  have h := Machine.runs_indexedBatch replaceQuery masks.length input answer
    (fun i => runs_replaceQuery masks k i.val i.isLt replacement hw)
  have hSet : (List.ofFn fun i : Fin masks.length => if i.val = k then replacement else masks[i.val]) =
      masks.set k replacement := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_ofFn,List.getElem_set,eq_comm (a := i) (b := k)]
  have hOut : (List.ofFn answer).flatten = wordBatch (masks.set k replacement) := by
    rw [← hSet]
    simp only [answer,wordBatch,List.flatMap_def,List.map_ofFn,Function.comp_def]
  rw [hOut] at h
  exact Machine.runs_compose _ _ _ _ _ hPrep h

end BoundedWeights
