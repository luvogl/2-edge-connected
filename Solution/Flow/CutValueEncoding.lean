module

public import Solution.Flow.MaximumFlowMachine
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedBatches
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms
import Solution.Optimization.RationalArithmetic
import Mathlib.Algebra.BigOperators.Fin

/-! Sum the capacities entering a prescribed shore. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.Flow

private def enteringValue (N : Network) (U : Finset (Vertex N)) (e : Label N) : ℚ :=
  if N.tail e ∉ U ∧ N.head e ∈ U then N.capacity e else 0

private noncomputable def cutValueEntry : Machine :=
  let i := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let shore := args.compose Machine.keepFrameContext
  let rows := args.compose Machine.takeFramePayload
  let row := (i.pairOutput rows).compose Machine.batchAt
  let tail := row.compose Machine.keepFrameContext
  let rest := row.compose Machine.takeFramePayload
  let head := rest.compose Machine.keepFrameContext
  let c := rest.compose Machine.takeFramePayload
  let tailInside := (tail.pairOutput shore).compose Machine.bitAt
  let headInside := (head.pairOutput shore).compose Machine.bitAt
  let enter := tailInside.negateBit.andQuery headInside
  let zero := Machine.mapWord (fun _ => []) (ratWord 0)
  (enter.chooseQuery c zero).compose Machine.frameEntry

private lemma runs_cutValueEntry (N : Network) (U : Finset (Vertex N)) (e : Label N) :
    cutValueEntry.runs (frameWord (List.replicate e.val true) (frameWord (setWord U) N.table))
      (batchEntryWord (ratWord (enteringValue N U e))) := by
  let i := List.replicate e.val true
  let shore := setWord U
  let args := frameWord shore N.table
  let w := frameWord i args
  let p := List.replicate (N.tail e).val true
  let q := List.replicate (N.head e).val true
  let c := ratWord (N.capacity e)
  let rest := frameWord q c
  have hi := Machine.runs_keepFrameContext i args
  have ha := Machine.runs_takeFramePayload i args
  have hs := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext shore N.table)
  have ht := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload shore N.table)
  have hAt := Machine.runs_batchAt (List.ofFn N.forwardRow) e.val (by simp)
  simp only [List.getElem_ofFn,Fin.eta] at hAt
  have hRow := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi ht) hAt
  have hp := Machine.runs_compose _ _ _ _ _ hRow (Machine.runs_keepFrameContext p rest)
  have hr := Machine.runs_compose _ _ _ _ _ hRow (Machine.runs_takeFramePayload p rest)
  have hq := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_keepFrameContext q c)
  have hc := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_takeFramePayload q c)
  have hBit₁ := Machine.runs_bitAt shore (N.tail e).val (by simp [shore,setWord])
  have hBit₂ := Machine.runs_bitAt shore (N.head e).val (by simp [shore,setWord])
  simp only [shore,setWord,List.getElem_ofFn,Fin.eta] at hBit₁ hBit₂
  have ha₁ := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hp hs) hBit₁
  have ha₂ := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hq hs) hBit₂
  have h := Machine.runs_andQuery _ _ (Machine.runs_negateBit _ ha₁) ha₂
  simp only [← decide_not,← Bool.decide_and] at h
  have hz := Machine.runs_mapWord (fun _ => []) (ratWord 0) w
  rw [List.flatMap_eq_nil_iff.mpr (by simp),List.nil_append] at hz
  have hVal := Machine.runs_chooseQuery _ _ _ (out := ratWord (enteringValue N U e)) h
    (fun he => by simpa only [enteringValue,ite_eq_left (of_decide_eq_true he)] using hc)
    (fun he => by simpa only [enteringValue,ite_eq_right (of_decide_eq_false he)] using hz)
  have hOut : Machine.frameEntry.runs (ratWord (enteringValue N U e)) (batchEntryWord (ratWord (enteringValue N U e))) := by
    simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry (ratWord (enteringValue N U e))
  exact Machine.runs_compose _ _ _ _ _ hVal hOut

noncomputable def _root_.BoundedWeights.Machine.directedCutValue : Machine :=
  (Machine.indexedBatch cutValueEntry).compose Machine.sumRat

theorem _root_.BoundedWeights.Machine.runs_directedCutValue (N : Network) (U : Finset (Vertex N)) :
    Machine.directedCutValue.runs (frameWord (List.replicate N.m true) (frameWord (setWord U) N.table))
      (ratWord (Flow.directedCutValue N.tail N.head N.capacity U)) := by
  let values := List.ofFn (enteringValue N U)
  have hBatch := Machine.runs_indexedBatch cutValueEntry N.m (frameWord (setWord U) N.table) _
    (runs_cutValueEntry N U)
  have he : (List.ofFn fun e => batchEntryWord (ratWord (enteringValue N U e))).flatten = wordBatch (values.map ratWord) := by
    simp only [wordBatch,List.flatMap_def,List.map_ofFn,Function.comp_def,values]
  rw [he] at hBatch
  have hSum := Machine.runs_sumRat values
  have hVal : values.sum = Flow.directedCutValue N.tail N.head N.capacity U := by
    simp only [values,List.sum_ofFn,Flow.directedCutValue,enteringValue]
  rw [hVal] at hSum
  exact Machine.runs_compose _ _ _ _ _ hBatch hSum

end BoundedWeights.Flow
