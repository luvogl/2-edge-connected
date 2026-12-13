module

public import Solution.Machines.MaskFamilies
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.MaskOperations
import Solution.Machines.UnaryIndices
import Solution.Machines.WordFolds
import Solution.Machines.WordTransforms

/-! Scan the candidate rows and delete a row when the others cover it. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

@[expose] def pruneMask {m n : ℕ} (R : Fin m → Finset (Fin n)) (Y : Finset (Fin m)) (e : Fin m) : Finset (Fin m) :=
  if R e ⊆ (Y.erase e).biUnion R then Y.erase e else Y

@[expose] def minimalMaskCover {m n : ℕ} (R : Fin m → Finset (Fin n)) (X : Finset (Fin m)) : Finset (Fin m) :=
  (List.finRange m).foldl (pruneMask R) X

@[expose] def coverStateWord {m n : ℕ} (R : Fin m → Finset (Fin n)) (Y : Finset (Fin m)) : Word :=
  frameFields [List.replicate m true,List.replicate n true,maskFamilyWord R] (setWord Y)

private noncomputable def testCoverPoint : Machine :=
  let p := Machine.frameField 0
  let e := Machine.frameField 1
  let m := Machine.frameField 2
  let rows := Machine.frameField 3
  let selected := Machine.dropFrameFields 4
  let outside := ((e.pairOutput (p.pairOutput rows)).compose Machine.maskFamilyBit).negateBit
  let covered := (m.pairOutput (p.pairOutput (rows.pairOutput selected))).compose Machine.maskFamilyCoversPoint
  outside.orQuery covered

private theorem runs_testCoverPoint {m n : ℕ} (R : Fin m → Finset (Fin n))
    (Y : Finset (Fin m)) (e : Fin m) (p : Fin n) :
    testCoverPoint.runs (frameFields [List.replicate p.val true,List.replicate e.val true,
      List.replicate m true,maskFamilyWord R] (setWord Y)) [decide (p ∉ R e ∨ p ∈ Y.biUnion R)] := by
  let fields := [List.replicate p.val true,List.replicate e.val true,List.replicate m true,maskFamilyWord R]
  let w := frameFields fields (setWord Y)
  have hp := Machine.runs_frameField fields (setWord Y) 0 (by simp [fields])
  have he := Machine.runs_frameField fields (setWord Y) 1 (by simp [fields])
  have hm := Machine.runs_frameField fields (setWord Y) 2 (by simp [fields])
  have hr := Machine.runs_frameField fields (setWord Y) 3 (by simp [fields])
  have hy := Machine.runs_dropFrameFields fields (setWord Y) 4 (by simp [fields])
  change (Machine.frameField 0).runs w (List.replicate p.val true) at hp
  change (Machine.frameField 1).runs w (List.replicate e.val true) at he
  change (Machine.frameField 2).runs w (List.replicate m true) at hm
  change (Machine.frameField 3).runs w (maskFamilyWord R) at hr
  change (Machine.dropFrameFields 4).runs w (setWord Y) at hy
  have hout := Machine.runs_negateBit _ (Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ w _ _ he (Machine.runs_pairOutput _ _ w _ _ hp hr))
    (Machine.runs_maskFamilyBit R e p))
  have hin := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hm
    (Machine.runs_pairOutput _ _ w _ _ hp (Machine.runs_pairOutput _ _ w _ _ hr hy)))
    (Machine.runs_maskFamilyCoversPoint R Y p)
  simpa only [testCoverPoint, ← decide_not, ← Bool.decide_or] using Machine.runs_orQuery _ _ hout hin

private noncomputable def pruneMaskStep : Machine :=
  let state := Machine.keepFrameContext
  let e := Machine.takeFramePayload.compose Machine.takeUnaryPrefix
  let m := state.compose (Machine.frameField 0)
  let n := state.compose (Machine.frameField 1)
  let table := state.compose (Machine.frameField 2)
  let old := state.compose (Machine.dropFrameFields 3)
  let smaller := (e.pairOutput old).compose Machine.eraseMaskBit
  let input := n.pairOutput (e.pairOutput (m.pairOutput (table.pairOutput smaller)))
  let covered := input.compose (Machine.indexedAll testCoverPoint)
  m.pairOutput (n.pairOutput (table.pairOutput (covered.chooseQuery smaller old)))

private theorem runs_pruneMaskStep {m n : ℕ} (R : Fin m → Finset (Fin n)) (Y : Finset (Fin m)) (e : Fin m) :
    pruneMaskStep.runs (frameWord (coverStateWord R Y) (unaryIndexWord e.val)) (coverStateWord R (pruneMask R Y e)) := by
  let fields := [List.replicate m true,List.replicate n true,maskFamilyWord R]
  let s := coverStateWord R Y
  let l := unaryIndexWord e.val
  let w := frameWord s l
  have hS := Machine.runs_keepFrameContext s l
  have hm := Machine.runs_frameField fields (setWord Y) 0 (by simp [fields])
  have hn := Machine.runs_frameField fields (setWord Y) 1 (by simp [fields])
  have hr := Machine.runs_frameField fields (setWord Y) 2 (by simp [fields])
  have hy := Machine.runs_dropFrameFields fields (setWord Y) 3 (by simp [fields])
  change (Machine.frameField 0).runs s (List.replicate m true) at hm
  change (Machine.frameField 1).runs s (List.replicate n true) at hn
  change (Machine.frameField 2).runs s (maskFamilyWord R) at hr
  change (Machine.dropFrameFields 3).runs s (setWord Y) at hy
  have hM := Machine.runs_compose _ _ _ _ _ hS hm
  have hN := Machine.runs_compose _ _ _ _ _ hS hn
  have hR := Machine.runs_compose _ _ _ _ _ hS hr
  have hY := Machine.runs_compose _ _ _ _ _ hS hy
  have hidx : Machine.takeUnaryPrefix.runs l (List.replicate e.val true) := by
    simpa only [l,unaryIndexWord] using Machine.runs_takeUnaryPrefix e.val []
  have he := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload s l) hidx
  have hs := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ he hY) (Machine.runs_eraseMaskBit Y e)
  have hi := Machine.runs_pairOutput _ _ w _ _ hN (Machine.runs_pairOutput _ _ w _ _ he
    (Machine.runs_pairOutput _ _ w _ _ hM (Machine.runs_pairOutput _ _ w _ _ hR hs)))
  have hall := Machine.runs_indexedAll testCoverPoint n
    (frameFields [List.replicate e.val true,List.replicate m true,maskFamilyWord R] (setWord (Y.erase e)))
    (fun p => p ∉ R e ∨ p ∈ (Y.erase e).biUnion R) (runs_testCoverPoint R (Y.erase e) e)
  have hiff : (∀ p, p ∉ R e ∨ p ∈ (Y.erase e).biUnion R) ↔ R e ⊆ (Y.erase e).biUnion R :=
    ⟨fun h p hp => (h p).resolve_left (fun hn => hn hp),fun h p => (em (p ∈ R e)).elim (fun hp => Or.inr (h hp)) Or.inl⟩
  rw [show decide (∀ p, p ∉ R e ∨ p ∈ (Y.erase e).biUnion R) = decide (R e ⊆ (Y.erase e).biUnion R)
    from decide_eq_decide.mpr hiff] at hall
  have hcovered := Machine.runs_compose _ _ _ _ _ hi hall
  have hmask := Machine.runs_chooseQuery _ _ _ (out := setWord (pruneMask R Y e)) hcovered
    (fun h => by simpa only [pruneMask,ite_eq_left (of_decide_eq_true h)] using hs)
    (fun h => by simpa only [pruneMask,ite_eq_right (of_decide_eq_false h)] using hY)
  exact Machine.runs_pairOutput _ _ w _ _ hM (Machine.runs_pairOutput _ _ w _ _ hN
    (Machine.runs_pairOutput _ _ w _ _ hR hmask))

private theorem maskCoverTrace {m n : ℕ} (R : Fin m → Finset (Fin n)) (Y : Finset (Fin m)) (ls : List (Fin m)) :
    WidthPreservingWordFold pruneMaskStep (coverStateWord R Y) (ls.map fun e => unaryIndexWord e.val)
      (coverStateWord R (ls.foldl (pruneMask R) Y)) := by
  induction ls generalizing Y with
  | nil => exact .nil _
  | cons e ls ih =>
    refine .cons (runs_pruneMaskStep R Y e) ?_ (ih _)
    simp [coverStateWord,frameFields,frameWord_length,setWord]

noncomputable def Machine.minimalMaskCover : Machine :=
  let jobs := (Machine.frameField 0).compose Machine.listUnaryIndices
  (Machine.identityWord.pairOutput jobs).compose ((Machine.foldWords pruneMaskStep).compose (Machine.dropFrameFields 3))

theorem Machine.runs_minimalMaskCover {m n : ℕ} (R : Fin m → Finset (Fin n)) (X : Finset (Fin m)) :
    Machine.minimalMaskCover.runs (coverStateWord R X) (setWord (WeightedECSS.minimalMaskCover R X)) := by
  let fields := [List.replicate m true,List.replicate n true,maskFamilyWord R]
  let w := coverStateWord R X
  let Y := WeightedECSS.minimalMaskCover R X
  have hm := Machine.runs_frameField fields (setWord X) 0 (by simp [fields])
  change (Machine.frameField 0).runs w (List.replicate m true) at hm
  have hj := Machine.runs_listUnaryIndices m
  have hMap : (List.range m).map unaryIndexWord = (List.finRange m).map (fun e => unaryIndexWord e.val) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [hMap] at hj
  have hJ := Machine.runs_compose _ _ _ _ _ hm hj
  have hout := Machine.runs_dropFrameFields fields (setWord Y) 3 (by simp [fields])
  change (Machine.dropFrameFields 3).runs (coverStateWord R Y) (setWord Y) at hout
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ (Machine.runs_identityWord w) hJ)
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_foldWords _ _ _ _ (maskCoverTrace R X (List.finRange m))) hout)

end WeightedECSS
