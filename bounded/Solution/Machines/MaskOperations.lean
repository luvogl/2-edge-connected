module

import Solution.Machines.ComponentMasks

public import Solution.Machines.Framing
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.EdgeEndpoints
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedBatches
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Combine masks coordinatewise or clear a selected label. -/

public section
set_option autoImplicit false
open Finset

namespace BoundedWeights

private noncomputable def mapMaskBit (right : Bool) : Machine :=
  let pick := if right then Machine.takeFramePayload else Machine.keepFrameContext
  (Machine.keepFrameContext.pairOutput (Machine.takeFramePayload.compose pick)).compose Machine.bitAt

private lemma runs_mapMaskBit (right : Bool) (a b : Word) (i : ℕ)
    (ha : i < a.length) (hb : i < b.length) :
    (mapMaskBit right).runs (frameWord (List.replicate i true) (frameWord a b))
      [if right then b[i] else a[i]] := by
  have hi := Machine.runs_keepFrameContext (List.replicate i true) (frameWord a b)
  have hs := Machine.runs_takeFramePayload (List.replicate i true) (frameWord a b)
  cases right
  · exact Machine.runs_compose _ _ _ _ _
      (Machine.runs_pairOutput _ _ _ _ _ hi (Machine.runs_compose _ _ _ _ _ hs (Machine.runs_keepFrameContext a b)))
      (Machine.runs_bitAt a i ha)
  · exact Machine.runs_compose _ _ _ _ _
      (Machine.runs_pairOutput _ _ _ _ _ hi (Machine.runs_compose _ _ _ _ _ hs (Machine.runs_takeFramePayload a b)))
      (Machine.runs_bitAt b i hb)

private noncomputable def bitWidth : Machine := Machine.mapWord (fun _ => [true]) []

private lemma runs_bitWidth (w : Word) : bitWidth.runs w (List.replicate w.length true) := by
  simpa only [bitWidth,List.append_nil,← List.map_eq_flatMap,List.map_const'] using
    Machine.runs_mapWord (fun _ => [true]) [] w

noncomputable def Machine.zipMasks (f : Bool → Bool → Bool) : Machine :=
  let n := Machine.keepFrameContext.compose bitWidth
  (n.pairOutput Machine.identityWord).compose (Machine.indexedBatch (Machine.combineBits f (mapMaskBit false) (mapMaskBit true)))

theorem Machine.runs_zipMasks (f : Bool → Bool → Bool) (a b : Word) (h : a.length = b.length) :
    (Machine.zipMasks f).runs (frameWord a b) (List.zipWith f a b) := by
  let input := frameWord a b
  have hw := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext a b) (runs_bitWidth a)
  have hp := Machine.runs_pairOutput _ _ input _ _ hw (Machine.runs_identityWord input)
  let answer (i : Fin a.length) := [f (a.get i) (b.get ⟨i.val,h ▸ i.isLt⟩)]
  have ha := Machine.runs_indexedBatch (Machine.combineBits f (mapMaskBit false) (mapMaskBit true))
    a.length input answer (fun i => Machine.runs_combineBits f _ _
      (runs_mapMaskBit false a b i.val i.isLt (h ▸ i.isLt))
      (runs_mapMaskBit true a b i.val i.isLt (h ▸ i.isLt)))
  have he : (List.ofFn answer).flatten = List.zipWith f a b := by
    dsimp only [answer]
    rw [flatten_ofFn_singleton]
    apply List.ext_getElem
    · simp [List.length_zipWith,h]
    · intro i hi hj
      simp only [List.get_eq_getElem,List.getElem_ofFn,List.getElem_zipWith]
  rw [he] at ha
  exact Machine.runs_compose _ _ _ _ _ hp ha

theorem zipMasks_setWord {n : ℕ} (f : Bool → Bool → Bool) (a b c : Finset (Fin n))
    (h : ∀ e : Fin n, f (decide (e ∈ a)) (decide (e ∈ b)) = decide (e ∈ c)) :
    List.zipWith f (setWord a) (setWord b) = setWord c := by
  simp only [setWord]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_zipWith,List.getElem_ofFn,h]

private noncomputable def eraseBitQuery : Machine :=
  let index := Machine.contextUnaryField
  let old := Machine.takeFramePayload.compose Machine.contextUnaryField
  let select := Machine.keepFrameContext.pairOutput (Machine.takeFramePayload.compose Machine.takeFramePayload)
  ((index.equalUnaryQuery old).negateBit).andQuery (select.compose Machine.bitAt)

private lemma runs_eraseBitQuery (w : Word) (j i : ℕ) (hi : i < w.length) :
    eraseBitQuery.runs (frameWord (List.replicate i true) (frameWord (List.replicate j true) w))
      [!decide (i = j) && w[i]] := by
  let context := frameWord (List.replicate j true) w
  let input := frameWord (List.replicate i true) context
  have hi₀ := Machine.runs_contextUnaryField i context
  have hRest := Machine.runs_takeFramePayload (List.replicate i true) context
  have hj := Machine.runs_compose _ _ _ _ _ hRest (Machine.runs_contextUnaryField j w)
  have hbit := Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ input _ _ (Machine.runs_keepFrameContext (List.replicate i true) context)
      (Machine.runs_compose _ _ _ _ _ hRest (Machine.runs_takeFramePayload (List.replicate j true) w)))
    (Machine.runs_bitAt w i hi)
  exact Machine.runs_andQuery _ _ (Machine.runs_negateBit _ (Machine.runs_equalUnaryQuery _ _ hi₀ hj)) hbit

/-- Clear the selected bit of an edge or vertex mask. -/
noncomputable def Machine.eraseMaskBit : Machine :=
  let width := Machine.takeFramePayload.compose bitWidth
  (width.pairOutput Machine.identityWord).compose (Machine.indexedBatch eraseBitQuery)

theorem Machine.runs_eraseMaskBit {n : ℕ} (A : Finset (Fin n)) (j : Fin n) :
    Machine.eraseMaskBit.runs (frameWord (List.replicate j.val true) (setWord A)) (setWord (A.erase j)) := by
  let w := setWord A
  let input := frameWord (List.replicate j.val true) w
  have hn : w.length = n := List.length_ofFn
  have hw := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (List.replicate j.val true) w) (runs_bitWidth w)
  rw [hn] at hw
  have hp := Machine.runs_pairOutput _ _ input _ _ hw (Machine.runs_identityWord input)
  have ha := Machine.runs_indexedBatch eraseBitQuery n input (fun i => [!decide (i = j) && decide (i ∈ A)]) (fun i => by
    have hi : i.val < w.length := hn.symm ▸ i.isLt
    simpa only [input,w,setWord,List.getElem_ofFn,Fin.val_inj,Fin.eta] using runs_eraseBitQuery w j.val i.val hi)
  have he : (List.ofFn fun i : Fin n => [!decide (i = j) && decide (i ∈ A)]).flatten = setWord (A.erase j) := by
    rw [flatten_ofFn_singleton]
    simp only [setWord,mem_erase,← Bool.decide_and,← decide_not]
  rw [he] at ha
  exact Machine.runs_compose _ _ _ _ _ hp ha

/-- Set the selected bit of an edge or vertex mask. -/
noncomputable def Machine.insertMaskBit : Machine :=
  let i := Machine.keepFrameContext
  let bits := Machine.takeFramePayload
  let width := bits.compose bitWidth
  let singleton := (i.pairOutput (width.pairOutput bits)).compose Machine.singletonMask
  (singleton.pairOutput bits).compose (Machine.zipMasks (· || ·))

theorem Machine.runs_insertMaskBit {n : ℕ} (A : Finset (Fin n)) (j : Fin n) :
    Machine.insertMaskBit.runs (frameWord (List.replicate j.val true) (setWord A)) (setWord (insert j A)) := by
  let w := setWord A
  let i := List.replicate j.val true
  let input := frameWord i w
  have hi := Machine.runs_keepFrameContext i w
  have hw := Machine.runs_takeFramePayload i w
  have hWidth := runs_bitWidth w
  have hn : w.length = n := List.length_ofFn
  rw [hn] at hWidth
  have hN := Machine.runs_compose _ _ _ _ _ hw hWidth
  have hP := Machine.runs_pairOutput _ _ input _ _ hi (Machine.runs_pairOutput _ _ input _ _ hN hw)
  have hS := Machine.runs_compose _ _ _ _ _ hP (Machine.runs_singletonMask j w)
  have h := Machine.runs_zipMasks (· || ·) (setWord {j}) (setWord A) (by simp [setWord])
  rw [zipMasks_setWord (· || ·) {j} A (insert j A) (by simp [Bool.decide_or])] at h
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hS hw) h

end BoundedWeights
