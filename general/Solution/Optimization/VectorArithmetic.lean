module

public import Solution.Optimization.RationalArithmetic
public import Solution.Optimization.LinearProgram
public import Solution.Machines.IndexedBatches
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms
import Mathlib.Algebra.BigOperators.Fin

/-! Dot products of canonical rational vectors with an explicit coordinate count. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

@[expose] def vectorWord {n : ℕ} (a : Fin n → ℚ) : Word := (List.ofFn a).flatMap ratWord

private noncomputable def weightedEntry : Machine :=
  let index := Machine.keepFrameContext
  let rows := Machine.takeFramePayload
  let a := rows.compose Machine.keepFrameContext
  let b := rows.compose Machine.takeFramePayload
  let x := (index.pairOutput a).compose Machine.ratWordAt
  let y := (index.pairOutput b).compose Machine.ratWordAt
  ((x.pairOutput y).compose Machine.multiplyRat).compose Machine.frameEntry

private lemma runs_weightedEntry {n : ℕ} (a b : Fin n → ℚ) (i : Fin n) :
    weightedEntry.runs (frameWord (List.replicate i.val true) (frameWord (vectorWord a) (vectorWord b)))
      (batchEntryWord (ratWord (a i*b i))) := by
  let I := List.replicate i.val true
  let A := vectorWord a
  let B := vectorWord b
  let frame := frameWord A B
  let input := frameWord I frame
  have hi := Machine.runs_keepFrameContext I frame
  have hData := Machine.runs_takeFramePayload I frame
  have ha := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_keepFrameContext A B)
  have hb := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_takeFramePayload A B)
  have hX := Machine.runs_ratWordAt (List.ofFn a) [] i.val (by simp)
  have hY := Machine.runs_ratWordAt (List.ofFn b) [] i.val (by simp)
  simp only [List.append_nil,List.getElem_ofFn,Fin.eta] at hX hY
  have hx := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi ha) hX
  have hy := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hb) hY
  have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hx hy)
    (Machine.runs_multiplyRat (a i) (b i))
  exact Machine.runs_compose _ _ _ _ _ h (by
    simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry (ratWord (a i*b i)))

noncomputable def Machine.dotRat : Machine := (Machine.indexedBatch weightedEntry).compose Machine.sumRat

theorem Machine.runs_dotRat {n : ℕ} (a b : Fin n → ℚ) :
    Machine.dotRat.runs (frameWord (List.replicate n true) (frameWord (vectorWord a) (vectorWord b)))
      (ratWord (lpDot (List.ofFn a) (List.ofFn b))) := by
  let v := List.ofFn fun i => a i*b i
  have h := Machine.runs_indexedBatch weightedEntry n (frameWord (vectorWord a) (vectorWord b)) _
    (runs_weightedEntry a b)
  have hWord : (List.ofFn fun i => batchEntryWord (ratWord (a i*b i))).flatten = wordBatch (v.map ratWord) := by
    simp only [v,wordBatch,List.flatMap_def,List.map_ofFn,Function.comp_def]
  rw [hWord] at h
  have hs := Machine.runs_sumRat v
  simp only [v,List.sum_ofFn,← lpDot_ofFn] at hs
  exact Machine.runs_compose _ _ _ _ _ h hs

end WeightedECSS
