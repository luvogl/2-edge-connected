module

public import Solution.Machines.FrameFields
public import Solution.Machines.IndexedQueries
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.UnaryLookups

/-! Read a family of fixed-width masks and test coverage by any marked row. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

@[expose] def maskFamilyWord {m n : ℕ} (R : Fin m → Finset (Fin n)) : Word := wordBatch (List.ofFn fun e => setWord (R e))

noncomputable def Machine.maskFamilyBit : Machine :=
  let row := ((Machine.frameField 0).pairOutput (Machine.dropFrameFields 2)).compose Machine.batchAt
  ((Machine.frameField 1).pairOutput row).compose Machine.bitAt

theorem Machine.runs_maskFamilyBit {m n : ℕ} (R : Fin m → Finset (Fin n)) (e : Fin m) (p : Fin n) :
    Machine.maskFamilyBit.runs (frameFields [List.replicate e.val true,List.replicate p.val true] (maskFamilyWord R))
      [decide (p ∈ R e)] := by
  let fields := [List.replicate e.val true,List.replicate p.val true]
  let w := frameFields fields (maskFamilyWord R)
  have he := Machine.runs_frameField fields (maskFamilyWord R) 0 (by simp [fields])
  have hp := Machine.runs_frameField fields (maskFamilyWord R) 1 (by simp [fields])
  have ht := Machine.runs_dropFrameFields fields (maskFamilyWord R) 2 (by simp [fields])
  change (Machine.frameField 0).runs w (List.replicate e.val true) at he
  change (Machine.frameField 1).runs w (List.replicate p.val true) at hp
  change (Machine.dropFrameFields 2).runs w (maskFamilyWord R) at ht
  have hrow := Machine.runs_batchAt (List.ofFn fun f => setWord (R f)) e.val (by simp)
  simp only [List.getElem_ofFn,Fin.eta] at hrow
  have hr := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ he ht) hrow
  have hb := Machine.runs_bitAt (setWord (R e)) p.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hb
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hp hr) hb

private noncomputable def markedRowBit : Machine :=
  let marked := ((Machine.frameField 0).pairOutput (Machine.dropFrameFields 3)).compose Machine.bitAt
  let args := (Machine.frameField 0).pairOutput ((Machine.frameField 1).pairOutput (Machine.frameField 2))
  marked.andQuery (args.compose Machine.maskFamilyBit)

private theorem runs_markedRowBit {m n : ℕ} (R : Fin m → Finset (Fin n)) (Y : Finset (Fin m)) (p : Fin n) (e : Fin m) :
    markedRowBit.runs (frameFields [List.replicate e.val true,List.replicate p.val true,maskFamilyWord R] (setWord Y))
      [decide (e ∈ Y ∧ p ∈ R e)] := by
  let fields := [List.replicate e.val true,List.replicate p.val true,maskFamilyWord R]
  let w := frameFields fields (setWord Y)
  have he := Machine.runs_frameField fields (setWord Y) 0 (by simp [fields])
  have hp := Machine.runs_frameField fields (setWord Y) 1 (by simp [fields])
  have ht := Machine.runs_frameField fields (setWord Y) 2 (by simp [fields])
  have hy := Machine.runs_dropFrameFields fields (setWord Y) 3 (by simp [fields])
  change (Machine.frameField 0).runs w (List.replicate e.val true) at he
  change (Machine.frameField 1).runs w (List.replicate p.val true) at hp
  change (Machine.frameField 2).runs w (maskFamilyWord R) at ht
  change (Machine.dropFrameFields 3).runs w (setWord Y) at hy
  have hb := Machine.runs_bitAt (setWord Y) e.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hb
  have hm := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ he hy) hb
  have hr := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ he
    (Machine.runs_pairOutput _ _ w _ _ hp ht)) (Machine.runs_maskFamilyBit R e p)
  simpa only [markedRowBit,← Bool.decide_and] using Machine.runs_andQuery _ _ hm hr

/-- The selected rows are indexed with the first field as their count. -/
noncomputable def Machine.maskFamilyCoversPoint : Machine := Machine.indexedExists markedRowBit

theorem Machine.runs_maskFamilyCoversPoint {m n : ℕ} (R : Fin m → Finset (Fin n)) (Y : Finset (Fin m)) (p : Fin n) :
    Machine.maskFamilyCoversPoint.runs (frameFields [List.replicate m true,List.replicate p.val true,maskFamilyWord R] (setWord Y))
      [decide (p ∈ Y.biUnion R)] := by
  have h := Machine.runs_indexedExists markedRowBit m (frameFields [List.replicate p.val true,maskFamilyWord R] (setWord Y))
    (fun e => e ∈ Y ∧ p ∈ R e) (runs_markedRowBit R Y p)
  simpa only [Machine.maskFamilyCoversPoint,frameFields,List.foldr_cons,List.foldr_nil,mem_biUnion] using h

end WeightedECSS
