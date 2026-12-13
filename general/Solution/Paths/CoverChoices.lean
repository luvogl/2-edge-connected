module

public import Solution.Paths.IntervalTables
public import Solution.Machines.MaskFamilies
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedBatches
import Solution.Machines.IndexedMinimum
import Solution.Machines.UnaryLookups
import Solution.Optimization.RationalArithmetic

/-! Read the selected intervals covering a point and choose one reaching farthest right. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

private noncomputable def coveringRowBit : Machine :=
  let e := Machine.frameField 0
  let p := Machine.frameField 1
  let rows := Machine.frameField 2
  let selected := (e.pairOutput (Machine.dropFrameFields 3)).compose Machine.bitAt
  selected.andQuery ((e.pairOutput (p.pairOutput rows)).compose Machine.maskFamilyBit)

private theorem runs_coveringRowBit {m w : ℕ} (R : Fin m → Finset (Fin w)) (X : Finset (Fin m)) (p : Fin w) (e : Fin m) :
    coveringRowBit.runs (frameFields [List.replicate e.val true,List.replicate p.val true,maskFamilyWord R] (setWord X))
      [decide (e ∈ X ∧ p ∈ R e)] := by
  let fields := [List.replicate e.val true,List.replicate p.val true,maskFamilyWord R]
  let w := frameFields fields (setWord X)
  have he := Machine.runs_frameField fields (setWord X) 0 (by simp [fields])
  have hp := Machine.runs_frameField fields (setWord X) 1 (by simp [fields])
  have ht := Machine.runs_frameField fields (setWord X) 2 (by simp [fields])
  have hx := Machine.runs_dropFrameFields fields (setWord X) 3 (by simp [fields])
  change (Machine.frameField 0).runs w (List.replicate e.val true) at he
  change (Machine.frameField 1).runs w (List.replicate p.val true) at hp
  change (Machine.frameField 2).runs w (maskFamilyWord R) at ht
  change (Machine.dropFrameFields 3).runs w (setWord X) at hx
  have hb := Machine.runs_bitAt (setWord X) e.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hb
  have hX := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ he hx) hb
  have hR := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ he
    (Machine.runs_pairOutput _ _ w _ _ hp ht)) (Machine.runs_maskFamilyBit R e p)
  simpa only [coveringRowBit,← Bool.decide_and] using Machine.runs_andQuery _ _ hX hR

noncomputable def Machine.coveringRows : Machine := Machine.indexedBatch coveringRowBit

theorem Machine.runs_coveringRows {m w : ℕ} (R : Fin m → Finset (Fin w)) (X : Finset (Fin m)) (p : Fin w) :
    Machine.coveringRows.runs (frameFields [List.replicate m true,List.replicate p.val true,maskFamilyWord R] (setWord X))
      (setWord (X.filter fun e => p ∈ R e)) := by
  have h := Machine.runs_indexedBatch coveringRowBit m (frameFields [List.replicate p.val true,maskFamilyWord R] (setWord X))
    _ (runs_coveringRowBit R X p)
  rw [flatten_ofFn_singleton] at h
  have heq : (List.ofFn fun e : Fin m => decide (e ∈ X ∧ p ∈ R e)) = setWord (X.filter fun e => p ∈ R e) := by
    unfold setWord
    apply congrArg List.ofFn
    funext e
    exact decide_eq_decide.mpr (by simp only [mem_filter])
  rw [heq] at h
  exact h

private noncomputable def farthestScore : Machine :=
  let e := Machine.frameField 0
  let table := Machine.frameField 1
  let selected := (e.pairOutput (Machine.dropFrameFields 2)).compose Machine.bitAt
  let endOf := ((e.pairOutput table).compose Machine.batchAt).compose Machine.takeFramePayload
  let negative := ((Machine.constantOutput (ratWord 0)).pairOutput endOf).compose Machine.subtractRat
  selected.chooseQuery negative (Machine.constantOutput (ratWord 1))

private theorem runs_farthestScore {m : ℕ} (lo hi : Fin m → ℕ) (X : Finset (Fin m)) (e : Fin m) :
    farthestScore.runs (frameFields [List.replicate e.val true,intervalNumbersTable lo hi] (setWord X))
      (ratWord (if e ∈ X then -(hi e : ℚ) else 1)) := by
  let fields := [List.replicate e.val true,intervalNumbersTable lo hi]
  let w := frameFields fields (setWord X)
  have he := Machine.runs_frameField fields (setWord X) 0 (by simp [fields])
  have ht := Machine.runs_frameField fields (setWord X) 1 (by simp [fields])
  have hx := Machine.runs_dropFrameFields fields (setWord X) 2 (by simp [fields])
  change (Machine.frameField 0).runs w (List.replicate e.val true) at he
  change (Machine.frameField 1).runs w (intervalNumbersTable lo hi) at ht
  change (Machine.dropFrameFields 2).runs w (setWord X) at hx
  have hb := Machine.runs_bitAt (setWord X) e.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hb
  have hX := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ he hx) hb
  have hr := Machine.runs_batchAt (List.ofFn fun e => numbersRow (lo e) (hi e)) e.val (by simp)
  simp only [List.getElem_ofFn,Fin.eta] at hr
  have hr' := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ he ht) hr
  have hH := Machine.runs_compose _ _ _ _ _ hr' (Machine.runs_takeFramePayload (ratWord (lo e)) (ratWord (hi e)))
  have hn := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ (Machine.runs_constantOutput (ratWord 0) w) hH)
    (Machine.runs_subtractRat 0 (hi e))
  rw [zero_sub] at hn
  exact Machine.runs_chooseQuery _ _ _ hX
    (fun h => by simpa only [ite_eq_left (of_decide_eq_true h)] using hn)
    (fun h => by rw [ite_eq_right (of_decide_eq_false h)]; exact Machine.runs_constantOutput _ _)

noncomputable def Machine.farthestRightInterval : Machine := Machine.indexedMinimum farthestScore Machine.keepFrameContext

theorem Machine.runs_farthestRightInterval {m : ℕ} (lo hi : Fin m → ℕ) (A : Finset (Fin m)) (hA : A.Nonempty) :
    ∃ e ∈ A, (∀ f ∈ A, hi f ≤ hi e) ∧
      Machine.farthestRightInterval.runs (frameFields [List.replicate m true,intervalNumbersTable lo hi] (setWord A))
        (List.replicate e.val true) := by
  let x := frameWord (intervalNumbersTable lo hi) (setWord A)
  let score (e : Fin m) : ℚ := if e ∈ A then -(hi e : ℚ) else 1
  obtain ⟨d,hd⟩ := hA
  obtain ⟨e,he,h⟩ := Machine.runs_indexedMinimum farthestScore Machine.keepFrameContext d.pos x score
    (fun e => List.replicate e.val true) (runs_farthestScore lo hi A) (fun e => Machine.runs_keepFrameContext _ x)
  have heA : e ∈ A := by
    by_contra hn
    have hb := he d
    have hn' : 0 ≤ (hi d : ℚ) := by positivity
    simp only [score,ite_eq_right hn,ite_eq_left hd] at hb
    linarith
  refine ⟨e,heA,fun f hf => ?_,h⟩
  have hfE := he f
  simp only [score,ite_eq_left heA,ite_eq_left hf,neg_le_neg_iff] at hfE
  exact_mod_cast hfE

end WeightedECSS
