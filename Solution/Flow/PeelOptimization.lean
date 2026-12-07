module

public import Solution.Flow.RootedPeelLP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recover the exact removal amount from the optimum reciprocal mass. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

open Flow

theorem RootedPurchaseNetwork.optimizePeel (N : RootedPurchaseNetwork)
    (hEnabled : ∀ a, N.enabled a = true) (hPrice : ∀ a, N.price a = 0)
    (p y : Fin N.m → ℚ) (w : ℚ) (hw : 0 < w) (hp : N.cutSystem.scaledFeasible w p)
    (hy : N.cutSystem.inFace w p y) (hDiff : ∃ e, w*y e ≠ p e) :
    let a := N.cutSystem.peelAmount w p y
    ∃ v : List ℚ, v.length = (N.peelLP p y w).1.length ∧
      v[N.lp.1.length]?.getD 0 = 1/(w-a) ∧ 0 < w-a ∧
      Machine.optimizeLinearProgram.runs (N.peelLP p y w).word (v.flatMap ratWord) := by
  let C := N.cutSystem
  let a := C.peelAmount w p y
  let Q := N.peelLP p y w
  obtain ⟨_,haw,hRem,hMax,_⟩ := C.peelAmount_spec hw hp hy
  have hAW : a < w := lt_of_le_of_ne haw (fun he => by
    obtain ⟨e,he'⟩ := hDiff
    have h := RootedCuts.scaledFeasible_box hRem e
    change a = w at he
    change 0 ≤ p e-a*y e ∧ p e-a*y e ≤ w-a at h
    rw [he,sub_self] at h
    exact he' (by linarith only [h.1,h.2]))
  have hMass : 0 < w-a := sub_pos.mpr hAW
  let z₀ (e : Fin N.m) := (p e-a*y e)/(w-a)
  let u₀ := 1/(w-a)
  have hz₀ : N.feasible z₀ := (N.feasible_unit_iff hEnabled z₀).mpr
    ((C.scaledFeasible_normalize_iff (w-a) (fun e => p e-a*y e) hMass).mp hRem)
  have hY : N.feasible y := (N.feasible_unit_iff hEnabled y).mpr hy.1
  have hAffine (e : Fin N.m) : z₀ e + (w*y e-p e)*u₀ = y e := by
    change (p e-a*y e)/(w-a) + (w*y e-p e)*(1/(w-a)) = y e
    field_simp [hMass.ne']
    ring
  obtain ⟨v₀,hv₀,hu₀⟩ := N.peelLP_lifts p y w z₀ u₀ hz₀ hAffine
  obtain ⟨v,hOpt,_,hRun⟩ := Machine.runs_optimizeLinearProgram Q (N.peelLP_rectangular p y w)
    (N.peelLP_bounded p y w hY hDiff) ⟨v₀,hv₀⟩
  obtain ⟨_,z,u,_,_,hz,hu,hEq⟩ := N.peelLP_projects p y w v hOpt.1
  have huLe : u₀ ≤ u := by
    have h := hOpt.2 v₀ hv₀
    change lpDot (N.peelLP p y w).1 v₀ ≤ lpDot (N.peelLP p y w).1 v at h
    rwa [N.peelLP_objective p y w hPrice v₀ hv₀,N.peelLP_objective p y w hPrice v hOpt.1,hu,hu₀] at h
  have huPos : 0 < u := (one_div_pos.mpr hMass).trans_le huLe
  let b := w-1/u
  have hb : w-b = 1/u := by simp [b]
  have hPos : 0 < w-b := hb.symm ▸ one_div_pos.mpr huPos
  have hRemain : C.scaledFeasible (w-b) (fun e => p e-b*y e) := by
    apply (C.scaledFeasible_normalize_iff (w-b) (fun e => p e-b*y e) hPos).mpr
    have he : (fun e => (p e-b*y e)/(w-b)) = z := by
      funext e
      apply (div_eq_iff hPos.ne').mpr
      rw [hb]
      change p e-(w-1/u)*y e = z e*(1/u)
      field_simp [huPos.ne']
      nlinarith only [hEq e]
    rw [he]
    exact (N.feasible_unit_iff hEnabled z).mp hz
  have huEq : u = u₀ := le_antisymm (by
    by_contra! h
    have hlt := one_div_lt_one_div_of_lt (show 0 < u₀ from one_div_pos.mpr hMass) h
    have hInv : 1/u₀ = w-a := by simp [u₀,one_div]
    rw [hInv] at hlt
    exact (not_lt_of_ge (hMax b hRemain)) (by dsimp only [b]; linarith only [hlt])) huLe
  exact ⟨v,hOpt.1.1,hu.trans huEq,hMass,hRun⟩

end BoundedWeights
