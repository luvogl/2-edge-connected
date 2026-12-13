module

public import Solution.Exchanges.MoveFaceEncoding
import Solution.Graph.BidirectedIndex
import Solution.Machines.BitFolds
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameFields
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedBatches
import Solution.Machines.RationalComparison
import Solution.Machines.UnaryLookups
import Mathlib.Tactic

/-! Read the neighboring packing from an optimal point of the move slice. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

private def recoverMoveBit : Machine :=
  let e := Machine.frameField 0
  let D := Machine.frameField 1
  let caps := Machine.dropFrameFields 2
  let q := (e.pairOutput caps).compose Machine.ratWordAt
  let base := (e.pairOutput D).compose Machine.bitAt
  let retained := (q.concatOutput (Machine.constantWord (ratWord 1))).compose Machine.lessRat
  let added := ((Machine.constantWord (ratWord 0)).concatOutput q).compose Machine.lessRat
  base.chooseQuery retained.negateBit added

private theorem runs_recoverMoveBit (G : Graph) (r : V G) (D Y : Arcs G) (hn : 0 < G.moveSize D Y)
    (e : Fin (G.m+G.m)) :
    let N := G.packingNetwork r
    recoverMoveBit.runs (frameFields [List.replicate e.val true,G.arcsWord D] (N.capacityWord (G.moveCandidate D Y)))
      [decide (G.bidirectedArc e ∈ Y)] := by
  let N := G.packingNetwork r
  let q := G.moveCandidate D Y
  let caps := N.capacityWord q
  let fields := [List.replicate e.val true,G.arcsWord D]
  let w := frameFields fields caps
  have he := Machine.runs_frameField fields caps 0 (by simp [fields])
  have hd := Machine.runs_frameField fields caps 1 (by simp [fields])
  have hc := Machine.runs_dropFrameFields fields caps 2 (by simp [fields])
  change (Machine.frameField 0).runs w (List.replicate e.val true) at he
  change (Machine.frameField 1).runs w (G.arcsWord D) at hd
  change (Machine.dropFrameFields 2).runs w caps at hc
  have hb : Machine.bitAt.runs (frameWord (List.replicate e.val true) (G.arcsWord D))
      [decide (G.bidirectedArc e ∈ D)] := by
    rw [arcsWord_ofFn]
    have h := Machine.runs_bitAt (List.ofFn fun a : Fin (G.m+G.m) => decide (G.bidirectedArc a ∈ D)) e.val (by simp)
    rw [List.getElem_ofFn] at h
    exact h
  have hB := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ he hd) hb
  have hq := Machine.runs_ratWordAt (List.ofFn q) [] e.val (by rw [List.length_ofFn]; exact e.isLt)
  simp only [List.append_nil,List.getElem_ofFn,Fin.eta] at hq
  have hQ := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ he hc) hq
  have hStay := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ w _ _ hQ
    (Machine.runs_constantWord w (ratWord 1))) (Machine.runs_lessRat (q e) 1)
  have hAdd := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ w _ _ (Machine.runs_constantWord w (ratWord 0)) hQ)
    (Machine.runs_lessRat 0 (q e))
  have hk : (0 : ℚ) < G.moveSize D Y := by exact_mod_cast hn
  change recoverMoveBit.runs w _
  unfold recoverMoveBit
  apply Machine.runs_chooseQuery _ _ _ hB
  · intro hm
    have hm := of_decide_eq_true hm
    have h := Machine.runs_negateBit _ hStay
    have hb : (!decide (q e < 1)) = decide (G.bidirectedArc e ∈ Y) := by
      by_cases hy : G.bidirectedArc e ∈ Y
      · simp [q,Graph.moveCandidate,Graph.moveBase,hm,hy]
      · have ht : q e < 1 := by
          simp only [q,Graph.moveCandidate,Graph.moveBase,hm,hy,ite_true,ite_false,zero_sub]
          have h : (-1 : ℚ)/(2*(G.moveSize D Y : ℚ)) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
          linarith
        simp [hy,ht]
    rw [hb] at h
    exact h
  · intro hm
    have hm := of_decide_eq_false hm
    have hb : decide (0 < q e) = decide (G.bidirectedArc e ∈ Y) := by
      by_cases hy : G.bidirectedArc e ∈ Y
      · have hq : 0 < q e := by
          simp only [q,Graph.moveCandidate,Graph.moveBase,hm,hy,ite_true,ite_false,sub_zero,zero_add]
          positivity
        simp [hy,hq]
      · simp [q,Graph.moveCandidate,Graph.moveBase,hm,hy]
    rw [hb] at hAdd
    exact hAdd

noncomputable def Machine.recoverMove : Machine := Machine.indexedBatch recoverMoveBit

theorem Machine.runs_recoverMove (G : Graph) (r : V G) (D Y : Arcs G) (hn : 0 < G.moveSize D Y) :
    Machine.recoverMove.runs (frameFields [List.replicate (G.m+G.m) true,G.arcsWord D]
      ((G.packingNetwork r).capacityWord (G.moveCandidate D Y))) (G.arcsWord Y) := by
  have h := Machine.runs_indexedBatch recoverMoveBit (G.m+G.m)
    (frameWord (G.arcsWord D) ((G.packingNetwork r).capacityWord (G.moveCandidate D Y))) _
    (runs_recoverMoveBit G r D Y hn)
  rw [flatten_ofFn_singleton,← arcsWord_ofFn G Y] at h
  exact h

noncomputable def Machine.chooseMove : Machine :=
  let N := (Machine.dropFrameFields 3).compose Machine.keepFrameContext
  let count := N.compose Machine.rootedArcCount
  let optimal := Machine.encodeMoveFace.compose Machine.optimizeLinearProgram
  let caps := (count.pairOutput optimal).compose Machine.takeRatWords
  let base := Machine.frameField 2
  let endpoint := (count.pairOutput (base.pairOutput caps)).compose Machine.recoverMove
  caps.pairOutput endpoint

set_option maxHeartbeats 650000 in
theorem Machine.runs_chooseMove (G : Graph) (r : V G) (D : Arcs G) (hD : G.packing r D)
    (p : Fin (G.m+G.m) → ℚ) (w : ℚ) (hw : 0 < w) (hp : G.moveScaled r D w p) :
    let N := G.packingNetwork r
    ∃ Y, G.neighbor r D Y ∧ (G.moveCuts r).inFace w p (G.moveCandidate D Y) ∧
      Machine.chooseMove.runs (moveFaceInput G r D p w)
        (frameWord (N.capacityWord (G.moveCandidate D Y)) (G.arcsWord Y)) := by
  let N := G.packingNetwork r
  let P := G.moveFaceLP r D p w (N.faceEpsilon p w)
  let fields := [graphWord G,natWord r.val,G.arcsWord D]
  let state := N.faceState p w
  let x := moveFaceInput G r D p w
  obtain ⟨point,Y,hY,hFace,hCoord,hLen,hM⟩ := G.moveFace_optimize r D hD p w hw hp
  let q := G.moveCandidate D Y
  have hxD := Machine.runs_frameField fields state 2 (by simp [fields])
  have hState := Machine.runs_dropFrameFields fields state 3 (by simp [fields])
  change (Machine.frameField 2).runs x (G.arcsWord D) at hxD
  change (Machine.dropFrameFields 3).runs x state at hState
  have hNetwork := Machine.runs_compose _ _ _ _ _ hState
    (Machine.runs_keepFrameContext N.word (frameWord (ratWord w) (N.capacityWord p)))
  have hCount := Machine.runs_compose _ _ _ _ _ hNetwork (Machine.runs_rootedArcCount N)
  have hOpt := Machine.runs_compose _ _ _ _ _ (Machine.runs_encodeMoveFace G r D p w) hM
  have hMle : N.m ≤ point.length := by
    have hc : P.1.length = N.lp.1.length+N.lp.1.length := N.faceLP_columns p w (N.faceEpsilon p w)
    change point.length = P.1.length at hLen
    rw [hLen,hc]
    exact N.capacityColumns_le.trans (Nat.le_add_right _ _)
  let first := point.take N.m
  let rest := point.drop N.m
  have hf : first.length = N.m := List.length_take_of_le hMle
  have he : first = List.ofFn q := by
    apply List.ext_getElem
    · rw [hf,List.length_ofFn]
      rfl
    · intro i hi _
      have hn : i < N.m := hf ▸ hi
      have h := hCoord ⟨i,hn⟩
      have hi' := hn.trans_le hMle
      simpa only [first,List.getElem_take,List.getElem_ofFn,List.getElem?_eq_getElem hi',Option.getD_some] using h
  have hTake := Machine.runs_takeRatWords first rest
  rw [hf,show first ++ rest = point from List.take_append_drop _ _,he] at hTake
  have hCaps := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ x _ _ hCount hOpt) hTake
  have hY' := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ x _ _ hCount
    (Machine.runs_pairOutput _ _ x _ _ hxD hCaps)) (Machine.runs_recoverMove G r D Y
      (G.moveSize_pos hD hY.2.1 (Ne.symm hY.2.2.1)))
  exact ⟨Y,hY,hFace,Machine.runs_pairOutput _ _ x _ _ hCaps hY'⟩

end WeightedECSS
