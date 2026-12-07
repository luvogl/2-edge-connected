module

public import Model
import Solution.Graph.DegreeAccounting
import Solution.Packing.ArcExpectations
import Solution.Probability.FiniteMean
import Solution.Rounding.Phi
import Solution.Rounding.RelativeGreedy
import Solution.ThinSets.Ratio

/-! Average the price bounds for completed rounding runs. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable (G : Graph)

theorem connecting_price_le_arcPrice {D : Pair G} {Q : Edges G} (hQ : G.connects D Q) :
    (G.price Q : ℝ) ≤ G.arcPrice D := by
  simp only [price, arcPrice, Rat.cast_sum]
  exact (sum_le_sum_of_subset_of_nonneg hQ.2.1 (fun e _ _ => by exact_mod_cast G.nonneg e)).trans
    (sum_image_le_of_nonneg fun e _ => by exact_mod_cast G.nonneg e)

theorem completedRuns_best_bound (K : ℚ) (x : Point G) (hx : G.context K x) (r : V G)
    (w : Mix (Pair G)) (hw : G.packing x r w) (Q H : Pair G → Edges G)
    (hc : ∀ d ∈ w, G.connects d.1 (Q d.1)) (hr : G.completedRuns K x r w Q H) :
    let R := mean w fun D => G.price (Q D)
    let J := mean w fun D => G.spend x (Q D)
    G.bestBound w Q H (R + phi ((G.z x-J)/(1-eta K)) (2*G.z x-R)) := by
  classical
  let a (D : Pair G) : ℝ := (G.z x - G.spend x (Q D))/(1-eta K)
  let v (D : Pair G) : ℝ := G.arcPrice D - G.price (Q D)
  have heta : 0 < 1 - (eta K : ℝ) := sub_pos.mpr (by exact_mod_cast eta_lt_one hx.1)
  have ha (d : Pair G × ℚ) (hd : d ∈ w) : 0 ≤ a d.1 := by
    exact div_nonneg (sub_nonneg.mpr (spend_le_z G hx.2.2.2.2 ((hc d hd).1.trans (lo_subset_links G)))) heta.le
  have hv (d : Pair G × ℚ) (hd : d ∈ w) : 0 ≤ v d.1 :=
    sub_nonneg.mpr (connecting_price_le_arcPrice G (hc d hd))
  have hpoint (d : Pair G × ℚ) (hd : d ∈ w) : G.purchase (Q d.1 ∪ H d.1) ∧
      (G.price (Q d.1 ∪ H d.1) : ℝ) ≤ (G.price (Q d.1) : ℝ) + phi (a d.1) (v d.1) := by
    obtain ⟨U, n, hU, hrun⟩ := hr d hd
    have h := ((relative_greedy G K x hx r d.1 (Q d.1) U (hw.2.1 d hd) (hc d hd) hU).2 _ _ hrun).2
    refine ⟨h.1, ?_⟩
    have hp : (G.price (Q d.1 ∪ H d.1) : ℝ) ≤ (G.price (Q d.1) : ℝ) + G.price (H d.1) := by
      exact_mod_cast price_union_le G (Q d.1) (H d.1)
    have hmono := phi_properties.2.1 (a d.1) (a d.1) (G.familyPrice (G.free ∪ Q d.1) U) (v d.1)
      (ha d hd) le_rfl (by exact_mod_cast familyPrice_nonneg G (G.free ∪ Q d.1) U) hU.2.2
    exact hp.trans (add_le_add_right (h.2.trans hmono) _)
  have ham : mean w a = (G.z x - mean w (fun D => G.spend x (Q D))) / (1 - (eta K : ℝ)) := by
    simp only [a, div_eq_inv_mul, mean_mul_left, mean_sub, mean_const w hw.1]
  have hvm : mean w v = mean w G.arcPrice - mean w (fun D => G.price (Q D)) := mean_sub _ _ _
  have hma : 0 ≤ mean w a := by
    rw [← mean_const w hw.1 0]
    exact mean_mono w hw.1.1 ha
  have hmv : 0 ≤ mean w v := by
    rw [← mean_const w hw.1 0]
    exact mean_mono w hw.1.1 hv
  have hmv' : mean w v ≤ 2 * G.z x - mean w (fun D => G.price (Q D)) := by
    rw [hvm]
    exact sub_le_sub_right (mean_arcPrice_le G hw) _
  have hj := mean_phi_le w hw.1 a v ha hv
  have hb := phi_properties.2.1 (mean w a) (mean w a) (mean w v) _ hma le_rfl hmv hmv'
  have hphi := hj.trans hb
  rw [ham] at hphi
  have hexpect := mean_mono w (f := fun D => (G.price (Q D ∪ H D) : ℝ))
    (g := fun D => (G.price (Q D) : ℝ) + phi (a D) (v D)) hw.1.1 (fun d hd => (hpoint d hd).2)
  rw [mean_add] at hexpect
  obtain ⟨d, hd, hbest⟩ := exists_le_mean w hw.1 (fun D => (G.price (Q D ∪ H D) : ℝ))
  exact ⟨fun d hd => (hpoint d hd).1, d, hd,
    hbest.trans (hexpect.trans (add_le_add_right hphi _))⟩

end BoundedWeights
