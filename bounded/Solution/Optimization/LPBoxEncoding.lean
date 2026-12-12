module

public import Solution.Optimization.LPFields
public import Solution.Machines.QueryFields
import Solution.Machines.ComponentMasks
import Solution.Machines.FiniteLookup
import Solution.Machines.UnaryBounds
import Solution.Machines.WordTransforms

/-! Generate the box rows for a dense rational linear program. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

@[expose] def coordinateBoxRows {n : ℕ} (enabled : Finset (Fin n)) (i : Fin n) : List (ℚ × List ℚ) :=
  [(0,List.ofFn fun j => if j = i then 1 else 0),
    (if i ∈ enabled then -1 else 0,List.ofFn fun j => if j = i then -1 else 0)]

private abbrev BoxArgs := (n : ℕ) × Finset (Fin n)

private def boxEntry (x : (a : BoxArgs) × Fin a.1) : Word :=
  frameWord (List.replicate x.2.val true) (setWord x.1.2)

private def boxRow : WordQuery boxEntry (fun x => (coordinateBoxRows x.1.2 x.2).flatMap RationalLP.rowWord) :=
  let parts := WordQuery.id boxEntry
  let width := parts.right.mapOutput Machine.wordLength (fun x => by
    simpa only [setWord,List.length_ofFn] using Machine.runs_wordLength (setWord x.1.2))
  let i : WordQuery boxEntry (fun x => List.replicate x.2.val true) := parts.left
  let select : WordQuery boxEntry (fun x => setWord ({x.2} : Finset (Fin x.1.1))) :=
    (i.pair (width.pair (WordQuery.const boxEntry []))).mapOutput Machine.singletonMask
      (fun x => Machine.runs_singletonMask x.2 [])
  let lower := select.mapOutput (Machine.mapWord (fun b => ratWord (if b then 1 else 0)) [])
    (fun x => by
      simpa only [List.append_nil,setWord,List.flatMap_def,List.map_ofFn,Function.comp_def,mem_singleton,
        decide_eq_true_eq] using Machine.runs_mapWord (fun b => ratWord (if b then 1 else 0)) []
        (setWord ({x.2} : Finset (Fin x.1.1))))
  let upper := select.mapOutput (Machine.mapWord (fun b => ratWord (if b then -1 else 0)) [])
    (fun x => by
      simpa only [List.append_nil,setWord,List.flatMap_def,List.map_ofFn,Function.comp_def,mem_singleton,
        decide_eq_true_eq] using Machine.runs_mapWord (fun b => ratWord (if b then -1 else 0)) []
        (setWord ({x.2} : Finset (Fin x.1.1))))
  let h := i.maskBit parts.right
  let upperRhs := h.choose (WordQuery.const boxEntry (ratWord (-1))) (WordQuery.const boxEntry (ratWord 0))
  ((WordQuery.const boxEntry (ratWord 0)).append (lower.append (upperRhs.append upper))).castOutput fun x => by
    simp only [coordinateBoxRows,List.flatMap_cons,List.flatMap_nil,List.append_nil,RationalLP.rowWord,
      List.append_assoc,decide_eq_true_eq]
    simp only [List.flatMap_def,List.map_ofFn,Function.comp_def]
    split <;> rfl

private def writeBoxes : WordQuery (fun a : BoxArgs => setWord a.2)
    (fun a => (List.ofFn (coordinateBoxRows a.2)).flatten.flatMap RationalLP.rowWord) :=
  let input := WordQuery.id (fun a : BoxArgs => setWord a.2)
  let width := input.mapOutput Machine.wordLength fun x => by
    simpa only [setWord,List.length_ofFn] using Machine.runs_wordLength (setWord x.2)
  (WordQuery.indexed (n := fun a : BoxArgs => a.1) (dataWord := fun a => setWord a.2)
    (entry := fun a j => (coordinateBoxRows a.2 j).flatMap RationalLP.rowWord) (width.pair input) boxRow).castOutput fun a => by
    simp only [List.flatMap_def,List.map_flatten,List.map_ofFn,Function.comp_def,List.flatten_flatten]

noncomputable def Machine.writeBoxRows : Machine := writeBoxes.machine

theorem Machine.runs_writeBoxRows {n : ℕ} (enabled : Finset (Fin n)) :
    Machine.writeBoxRows.runs (setWord enabled) ((List.ofFn (coordinateBoxRows enabled)).flatten.flatMap RationalLP.rowWord) :=
  writeBoxes.runs ⟨n,enabled⟩

end BoundedWeights
