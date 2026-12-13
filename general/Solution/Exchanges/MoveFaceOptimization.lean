module

public import Solution.Exchanges.MoveFaceLP
public import Solution.Exchanges.MoveVertex
import Solution.Optimization.LPProduct
import Mathlib.Tactic

/-! Lexicographically optimize the first capacities of the coupled flow program. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS.Graph

open Flow
variable (G : Graph)

theorem moveFace_optimize (r : V G) (D : Arcs G) (hD : G.packing r D)
    (p : Fin (G.m+G.m) → ℚ) (w : ℚ) (hw : 0 < w) (hp : G.moveScaled r D w p) :
    let N := G.packingNetwork r
    let P := G.moveFaceLP r D p w (N.faceEpsilon p w)
    ∃ point : List ℚ, ∃ Y : Arcs G, G.neighbor r D Y ∧
      (G.moveCuts r).inFace w p (G.moveCandidate D Y) ∧
      (∀ a : Fin (G.m+G.m), point[a.val]?.getD 0 = G.moveCandidate D Y a) ∧
      point.length = P.1.length ∧ Machine.optimizeLinearProgram.runs P.word (point.flatMap ratWord) := by
  let N := G.packingNetwork r
  let C := G.moveCuts r
  let t := N.faceEpsilon p w
  let P := G.moveFaceLP r D p w t
  have hn : ∀ a, N.enabled a = true := by intro a; simp [N,packingNetwork,bidirectedPurchase]
  have hν : ∀ a, N.price a = 0 := by intro a; simp [N,packingNetwork,bidirectedPurchase]
  obtain ⟨d,hd,hwi,hpi,ht,htw,hstep⟩ := N.faceEpsilon_spec rfl p w hw
  have hstep' : t * (Fintype.card (Fin (G.m+G.m)) + 1 + C.demand.natAbs : ℕ) ≤ 1/(d:ℚ) := by
    rw [Fintype.card_fin]
    exact hstep
  have hClip (y : Fin (G.m+G.m) → ℚ) := C.inFace_iff_remainder w t p y d hd hp.1 hwi hpi ht htw.le hstep'
  have hu : 0 < w-t := sub_pos.mpr htw
  have hLift (y : Fin (G.m+G.m) → ℚ) (hy : G.moveScaled r D 1 y) (hyF : C.inFace w p y) :
      ∃ point, P.feasible point ∧ ∀ a : Fin (G.m+G.m), point[a.val]?.getD 0 = y a := by
    have h := (hClip y).mp hyF
    let z (a : Fin (G.m+G.m)) := (p a-t*y a)/(w-t)
    have hz : N.feasible z := (N.feasible_unit_iff hn z).mpr
      ((C.scaledFeasible_normalize_iff _ _ hu).mp h.2)
    refine G.moveFaceLP_lifts r D p y z w t ((N.feasible_unit_iff hn y).mpr hy.1) hz hy.2 ?_
    intro a
    have he : (w-t)*z a = p a-t*y a := by
      change (w-t)*((p a-t*y a)/(w-t)) = _
      rw [mul_comm,div_mul_cancel₀ _ hu.ne']
    rw [he]
    ring
  have hfeas : ∃ point, P.feasible point := by
    have hpF := C.normalize_inFace w p hw hp.1
    obtain ⟨point,hp,_⟩ := hLift (fun e => p e/w) ⟨hpF.1,G.moveEqualities_normalize hw hp.2⟩ hpF
    exact ⟨point,hp⟩
  obtain ⟨point,hOpt,hLex,hM⟩ := Machine.runs_optimizeLinearProgram P (G.moveFaceRows_rectangular r D p w t)
    (G.moveFaceLP_bounded r D p w t) hfeas
  obtain ⟨y,z,hy,hz,hE,hCoord,hR⟩ := G.moveFaceLP_projects r D p w t point hOpt.1
  have hRemainder : C.scaledFeasible (w-t) (fun e => p e-t*y e) := by
    apply (C.scaledFeasible_normalize_iff (w-t) _ hu).mpr
    have he : (fun e => (p e-t*y e)/(w-t)) = z := by
      funext e
      apply (div_eq_iff hu.ne').mpr
      linarith only [hR e]
    rw [he]
    exact (N.feasible_unit_iff hn z).mp hz
  have hyS : G.moveScaled r D 1 y := ⟨(N.feasible_unit_iff hn y).mp hy,hE⟩
  have hyF : C.inFace w p y := (hClip y).mpr ⟨hyS.1,hRemainder⟩
  have hZero (v : List ℚ) : lpDot P.1 v = 0 := by
    change lpDot (N.lp.1 ++ N.lp.1) v = 0
    rw [N.lp_zeroObjective hν,List.replicate_append_replicate,lpDot_zero]
  have hlex (q : Fin (G.m+G.m) → ℚ) (hq : G.moveScaled r D 1 q) (hqF : C.inFace w p q)
      (e : Fin (G.m+G.m)) (hprev : ∀ j : Fin (G.m+G.m), j.val < e.val → q j = y j) : q e ≤ y e := by
    obtain ⟨v,hv,hvC⟩ := hLift q hq hqF
    have hvopt : P.optimal v := ⟨hv,fun other _ => by rw [hZero,hZero]⟩
    have hcols : P.1.length = N.lp.1.length+N.lp.1.length := N.faceLP_columns p w t
    have hm : G.m+G.m ≤ P.1.length := N.capacityColumns_le.trans (hcols.symm ▸ Nat.le_add_right _ _)
    have hh := hLex v hvopt ⟨e.val,e.isLt.trans_le hm⟩ (fun i hi =>
      (hvC ⟨i,hi.trans e.isLt⟩).trans ((hprev ⟨i,hi.trans e.isLt⟩ hi).trans (hCoord ⟨i,hi.trans e.isLt⟩).symm))
    rwa [hvC e,hCoord e] at hh
  obtain ⟨Y,hY,he⟩ := G.moveFace_lex_neighbor hD hyS hyF hlex
  rw [he] at hCoord hyF
  exact ⟨point,Y,hY,hyF,hCoord,hOpt.1.1,hM⟩

end WeightedECSS.Graph
