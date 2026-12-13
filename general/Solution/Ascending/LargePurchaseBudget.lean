module

public import Model
import Mathlib.Tactic

/-! Compare the terminal matching and complementary-bank purchase costs at a large merger. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS.Climb

theorem large_ordinary_cost_bound (r X cost meanPieces : ℝ)
    (hX : 1 ≤ X) (hPieces : meanPieces ≤ 275*X) (hCost : cost ≤ 2*r+16*meanPieces) :
    cost ≤ 2*(r-1)+10^6*X := by
  linarith

theorem large_saving_cost_bound (r X cost meanPieces meanTwo extra : ℝ)
    (hR : 0 ≤ r) (hX : 1 ≤ X) (hPieces : meanPieces ≤ 275*X)
    (hTwo : meanTwo ≤ (1-(10^12)⁻¹)*r)
    (hCost : cost ≤ 2*r-(r-meanTwo)/10+17*meanPieces+extra) :
    cost ≤ (2-(beta : ℝ))*(r-1)+10^6*X+extra := by
  norm_num [beta] at *
  linarith

theorem large_bank_cost_bound (r U F E cost δ : ℝ)
    (hR : 0 ≤ r) (hU : 0 ≤ U) (hρ : 0 < (rho : ℝ)) (hρ' : (rho : ℝ) ≤ 1)
    (hF : 1+U/(rho : ℝ) ≤ F) (hE : E ≤ 1+2*(10^12)⁻¹*r+7*U)
    (hδ : δ ≤ U)
    (hCost : cost ≤ (2-25/10^8)*r+1500*E+2*δ/(rho : ℝ)) :
    cost ≤ (2-(beta : ℝ))*(r-1)+10^6*F := by
  have hD : 2*δ/(rho : ℝ) ≤ 2*U/(rho : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδ (by norm_num)) hρ.le
  have hU' : U ≤ U/(rho : ℝ) := (le_div_iff₀ hρ).mpr (by nlinarith only [hU,hρ'])
  simp_rw [mul_div_assoc] at hD hCost
  norm_num [beta] at *
  linarith only [hR,hU,hU',hD,hF,hE,hCost]

end WeightedECSS.Climb
