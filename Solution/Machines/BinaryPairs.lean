module

public import Solution.Machines.BinaryMultiplication
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedBatches
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Interleave two words of equal width into adjacent bit pairs. -/

public section
set_option autoImplicit false

namespace BoundedWeights

private noncomputable def binaryPairAt (invert : Bool) : Machine :=
  let index := Machine.keepFrameContext
  let dataWord := Machine.takeFramePayload
  let a := (index.pairOutput (dataWord.compose Machine.keepFrameContext)).compose Machine.bitAt
  let b := (index.pairOutput (dataWord.compose Machine.takeFramePayload)).compose Machine.bitAt
  a.concatOutput (if invert then b.negateBit else b)

private lemma runs_binaryPairAt (invert : Bool) (a b : Word) (i : Nat) (ha : i < a.length) (hb : i < b.length) :
    (binaryPairAt invert).runs (frameWord (List.replicate i true) (frameWord a b)) [a[i],if invert then !b[i] else b[i]] := by
  let dataWord := frameWord a b
  let index := List.replicate i true
  let input := frameWord index dataWord
  have hi := Machine.runs_keepFrameContext index dataWord
  have hd := Machine.runs_takeFramePayload index dataWord
  have hA := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext a b)
  have hB := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload a b)
  have ha := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hA) (Machine.runs_bitAt a i ha)
  have hb := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hB) (Machine.runs_bitAt b i hb)
  cases invert
  · exact Machine.runs_concatOutput _ _ input _ _ ha hb
  · exact Machine.runs_concatOutput _ _ input _ _ ha (Machine.runs_negateBit _ hb)

noncomputable def Machine.pairBinary (invert : Bool) : Machine :=
  let width := Machine.keepFrameContext.compose (Machine.mapWord (fun _ => [true]) [])
  (width.pairOutput Machine.identityWord).compose (Machine.indexedBatch (binaryPairAt invert))

theorem Machine.runs_pairBinary (invert : Bool) (a b : Word) (h : a.length = b.length) :
    (Machine.pairBinary invert).runs (frameWord a b) (binaryPairWord (a.zip (b.map fun x => if invert then !x else x))) := by
  let input := frameWord a b
  have hm := Machine.runs_mapWord (fun _ => [true]) [] a
  rw [← List.map_eq_flatMap,List.map_const',List.append_nil] at hm
  have hn := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext a b) hm
  have assemble := Machine.runs_pairOutput _ _ input _ _ hn (Machine.runs_identityWord input)
  let pair (i : Fin a.length) := (a[i.val],if invert then !b[i.val]'(h ▸ i.isLt) else b[i.val]'(h ▸ i.isLt))
  have hZip : List.ofFn pair = a.zip (b.map fun x => if invert then !x else x) := by
    apply List.ext_getElem
    · simp [List.length_zip,h]
    · intro i hi hj
      simp only [pair,List.getElem_ofFn,List.getElem_zip,List.getElem_map]
  have hb := Machine.runs_indexedBatch (binaryPairAt invert) a.length input
    (fun i => [(pair i).1,(pair i).2]) (fun i => runs_binaryPairAt invert a b i.val i.isLt (h ▸ i.isLt))
  have he : (List.ofFn fun i => [(pair i).1,(pair i).2]).flatten = binaryPairWord (a.zip (b.map fun x => if invert then !x else x)) := by
    rw [← hZip]
    simp only [binaryPairWord,List.flatMap_def,List.map_ofFn,Function.comp_def]
  rw [he] at hb
  exact Machine.runs_compose _ _ _ _ _ assemble hb

end BoundedWeights
