module

public import Solution.Flow.RootedFaceLP

/-! Lexicographic optimization selects an integral point in the current cut face. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

open Flow

theorem RootedPurchaseNetwork.optimizeFace (N : RootedPurchaseNetwork)
    (hEnabled : ∀ a, N.enabled a = true) (hPrice : ∀ a, N.price a = 0)
    (p : Fin N.m → ℚ) (w t : ℚ) (D : ℕ) (hD : 0 < D)
    (hp : N.cutSystem.scaledFeasible w p) (hwi : integralAtScale D w) (hpi : ∀ e, integralAtScale D (p e))
    (ht : 0 < t) (htw : t < w)
    (hstep : t * (N.m + 1 + N.demand.natAbs : ℕ) ≤ 1/(D:ℚ)) :
    ∃ (point : List ℚ) (y : Fin N.m → ℚ), (∀ a, y a = 0 ∨ y a = 1) ∧ N.cutSystem.inFace w p y ∧
      (∀ a : Fin N.m, point[a.val]?.getD 0 = y a) ∧
      point.length = (N.faceLP p w t).1.length ∧
      Machine.optimizeLinearProgram.runs (N.faceLP p w t).word (point.flatMap ratWord) := by
  let C := N.cutSystem
  let P := N.faceLP p w t
  have hR : 0 < w-t := sub_pos.mpr htw
  have hFace (y : Fin N.m → ℚ) := C.inFace_iff_remainder w t p y D hD hp hwi hpi ht htw.le
    (by simpa only [C,RootedPurchaseNetwork.cutSystem,Fintype.card_fin] using hstep)
  have hLift (y : Fin N.m → ℚ) (hy : C.inFace w p y) :
      ∃ point, P.feasible point ∧ ∀ a, point[a.val]?.getD 0 = y a := by
    have h := (hFace y).mp hy
    let z (a : Fin N.m) := (p a-t*y a)/(w-t)
    have hz : N.feasible z := (N.feasible_unit_iff hEnabled z).mpr
      ((C.scaledFeasible_normalize_iff (w-t) (fun a => p a-t*y a) hR).mp h.2)
    refine N.faceLP_lifts p w t y z ((N.feasible_unit_iff hEnabled y).mpr h.1) hz ?_
    intro a
    have he : (w-t) * z a = p a-t*y a := by
      change (w-t) * ((p a-t*y a)/(w-t)) = p a-t*y a
      rw [mul_comm,div_mul_cancel₀ _ hR.ne']
    rw [he]
    ring
  have hFeasible : ∃ point, P.feasible point := by
    obtain ⟨point,hy,_⟩ := hLift (fun e => p e/w) (C.normalize_inFace w p (ht.trans htw) hp)
    exact ⟨point,hy⟩
  obtain ⟨point,hOpt,hLex,hRun⟩ := Machine.runs_optimizeLinearProgram P (N.faceLP_rectangular p w t)
    (N.faceLP_bounded p w t) hFeasible
  obtain ⟨y,z,hy,hz,hCoords,hCombine⟩ := N.faceLP_projects p w t point hOpt.1
  have hRem : C.scaledFeasible (w-t) (fun e => p e-t*y e) := by
    apply (C.scaledFeasible_normalize_iff (w-t) (fun e => p e-t*y e) hR).mpr
    have hzEq : (fun e => (p e-t*y e)/(w-t)) = z := by
      funext e
      apply (div_eq_iff hR.ne').2
      linarith only [hCombine e]
    rw [hzEq]
    exact (N.feasible_unit_iff hEnabled z).mp hz
  have hyFace := (hFace y).mpr ⟨(N.feasible_unit_iff hEnabled y).mp hy,hRem⟩
  have hObj (v : List ℚ) : lpDot P.1 v = 0 := by
    change lpDot (N.lp.1++N.lp.1) v = 0
    rw [N.lp_zeroObjective hPrice,List.replicate_append_replicate,lpDot_zero]
  refine ⟨point,y,C.lexFace_integral hyFace Fin.val ?_,hyFace,hCoords,hOpt.1.1,hRun⟩
  intro q hq a hEarlier
  obtain ⟨other,hOther,hOtherC⟩ := hLift q hq
  have hOtherOpt : P.optimal other := ⟨hOther,fun r _ => by rw [hObj r,hObj other]⟩
  have ha : a.val < P.1.length := by
    rw [N.faceLP_columns]
    exact a.isLt.trans_le (N.capacityColumns_le.trans (Nat.le_add_right _ _))
  have hBound := hLex other hOtherOpt ⟨a.val,ha⟩ (fun i hi => ?_)
  · rwa [hOtherC a,hCoords a] at hBound
  · have hi' : i < N.m := hi.trans a.isLt
    exact (hOtherC ⟨i,hi'⟩).trans ((hEarlier ⟨i,hi'⟩ hi).trans (hCoords ⟨i,hi'⟩).symm)

end BoundedWeights
