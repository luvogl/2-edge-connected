module

public import Solution.Ascending.MergerMatchingBudget
import Solution.Optimization.Mean
import Solution.Parameters
import Mathlib.Tactic

/-! A least-cost purchase among the matching outcomes fits the merger budget. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb.Merger

variable (c : Merger)

theorem matching_choice_budget {R : Edges c.G} (hR : c.Splits R) (w : Mix (Edges c.G)) (hw : distribution w)
    (hMatch : ∀ a ∈ w, c.Matching a.1) (hMean : (c.kids.card : ℝ)-271*c.smallError ≤ mean w (fun J => J.card))
    (hMarg : ∀ e, mean w (fun J => c.G.incidence J e) ≤ c.a.x e)
    (hLow : c.save → c.complementaryMass ≤ (1-(10^12)⁻¹)*(c.kids.card : ℝ))
    (cost : Edges c.G → ℝ) (best : ℝ) (hBest : ∀ a ∈ w, best ≤ cost a.1)
    (hCosts : ∀ a ∈ w, cost a.1 ≤ if c.save then
      2*c.kids.card - ((c.kids.card : ℝ) - c.twoCycles R a.1)/10 + 17*c.pieces R a.1 + c.a.terminalError c.i c.C c.save/tinyT
      else 2*c.kids.card + 16*c.pieces R a.1) :
    best ≤ c.a.largeBudget c.i c.C c.save := by
  let k : ℝ := c.kids.card
  let E := c.smallError
  let Q := c.a.terminalError c.i c.C c.save / (tinyT : ℝ)
  let p := mean w (fun J => (c.pieces R J : ℝ))
  let z := mean w (fun J => (c.twoCycles R J : ℝ))
  have hP : p ≤ 275*E := c.mean_open_pieces hR w hw hMatch hMean
  have hMin : best ≤ mean w cost := by
    have h := mean_mono_support w hw.1 (f := fun _ => best) (g := cost) hBest
    rw [mean_const,hw.2,Rat.cast_one,one_mul] at h
    exact h
  have hSize : 1 ≤ E := c.small_error_lower
  have hN : 0 ≤ k := Nat.cast_nonneg _
  have wConst (r : ℝ) : mean w (fun _ => r) = r := by rw [mean_const,hw.2,Rat.cast_one,one_mul]
  by_cases hs : c.save
  · have hExpect : mean w cost ≤ 2*k-(k-z)/10+17*p+Q := by
      have h := mean_mono_support w hw.1 (f := cost) (g := fun J => 2*k-(k-(c.twoCycles R J : ℝ))/10+17*(c.pieces R J : ℝ)+Q)
        (fun a ha => by have h := hCosts a ha; rwa [ite_eq_left hs] at h)
      simp only [div_eq_mul_inv,mul_comm (k - _),mean_add,mean_sub,mean_scale,wConst] at h
      unfold p z
      simpa only [div_eq_mul_inv,mul_comm (k - _)] using h
    have hZ : z ≤ (1-(10^12)⁻¹)*k := (c.mean_two_cycle_count hR w hw hMatch hMarg).trans (hLow hs)
    have h := WeightedECSS.Climb.large_saving_cost_bound k E best p z Q hN hSize hP hZ (hMin.trans hExpect)
    unfold largeBudget
    dsimp only
    rw [ite_eq_left hs,ite_eq_left hs]
    unfold E Q smallError terminalError at h
    change best ≤ (2-(beta : ℝ))*(k-1) + 10^6 * (penaltyBound periodB (¬ c.save)*k + c.a.F c.i c.C) +
      (2*penaltyBound periodB (¬ c.save)*k + 2*c.a.U c.i c.C)/tinyT
    exact h
  · have hExpect : mean w cost ≤ 2*k + 16*p := by
      have h := mean_mono_support w hw.1 (f := cost) (g := fun J => 2*k+16*(c.pieces R J : ℝ))
        (fun a ha => by have h := hCosts a ha; rwa [ite_eq_right hs] at h)
      simpa only [mean_add,mean_scale,wConst,p] using h
    have h := WeightedECSS.Climb.large_ordinary_cost_bound k E best p hSize hP (hMin.trans hExpect)
    unfold largeBudget
    dsimp only
    rw [ite_eq_right hs,ite_eq_right hs,add_zero]
    exact h

end WeightedECSS.Graph.Climb.Merger
