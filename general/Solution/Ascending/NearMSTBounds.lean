module

public import Solution.Ascending.BandAccounting
import Solution.Parameters
import Mathlib.Tactic

/-! Compare the two price-band branches with the common near-MST bound. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

theorem rho_le_tiny_scale : (rho : ℝ) ≤ 1 / 10^105 := by
  have hA : (1 : ℚ) ≤ growthA := Nat.one_le_cast.mpr growthA_pos
  have hD : (10^55 : ℚ) ≤ 10^55*(growthA : ℚ) :=
    le_mul_of_one_le_right (by positivity) hA
  have hR : rho ≤ 1 / (10^105 : ℚ) := by
    change tinyT/(10^55*(growthA : ℚ)) ≤ _
    calc
      _ ≤ tinyT/(10^55 : ℚ) := div_le_div_of_nonneg_left tinyT_pos.le (by norm_num) hD
      _ ≤ (1 / (10^50 : ℚ)) / 10^55 := div_le_div_of_nonneg_right tinyT_le_small (by norm_num)
      _ = _ := by norm_num
  have h := Rat.cast_le (K := ℝ).mpr hR
  simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] using h

theorem ascent_near_bound {z Δ D W WL cost : ℝ} (hz : 0 ≤ z) (hΔ : 0 ≤ Δ)
    (hD : D ≤ 10^41*Δ) (hW : W ≤ (qGrid : ℝ)*z) (hWL : z/10^20 ≤ WL)
    (hc : cost ≤ 2*W - (beta : ℝ)/3*WL + z/10^58 + 10^33*D/(rho : ℝ)) :
    cost ≤ (2-(gain : ℝ))*z + (cStar : ℝ)*Δ := by
  have hρ := Rat.cast_pos (K := ℝ).mpr rho_pos
  have hBeta : (0 : ℝ) ≤ (beta : ℝ)/3 := by norm_num [beta]
  have hL := mul_le_mul_of_nonneg_left hWL hBeta
  have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by norm_num : (0 : ℝ) ≤ 10^33)) hρ.le
  have he : (cStar : ℝ) = 10^75/(rho : ℝ) := by simp only [cStar,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
  have h2 : (10^33*(10^41*Δ))/(rho : ℝ) ≤ (cStar : ℝ)*Δ := by
    rw [he,div_mul_eq_mul_div,← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hΔ) hρ.le
  norm_num [qGrid,beta,gain] at hW hL hc ⊢
  linarith only [hz,hW,hL,h1,h2,hc]

theorem assembly_near_bound {z Δ D W WL zu cost : ℝ} (hz : 0 ≤ z) (hΔ : 0 ≤ Δ)
    (hD : D ≤ 10^41*Δ) (hu : zu ≤ (qGrid : ℝ)*z) (hGap : zu-W ≤ D) (hWL : WL ≤ z/10^20)
    (hc : cost ≤ zu + 10^4*WL + 2*(10^7*(largeL : ℝ)/((qGrid : ℝ)-1))*(zu-W)) :
    cost ≤ (2-(gain : ℝ))*z + (cStar : ℝ)*Δ := by
  have hρ := Rat.cast_pos (K := ℝ).mpr rho_pos
  have he : 10^7*(largeL : ℝ)/((qGrid : ℝ)-1) = 10^77 := by norm_num [largeL,qGrid]
  rw [he] at hc
  have hE : (2*(10^118 : ℝ)) ≤ cStar := by
    have hC : (cStar : ℝ) = 10^75/(rho : ℝ) := by simp only [cStar,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
    rw [hC]
    apply (le_div_iff₀ hρ).mpr
    exact (mul_le_mul_of_nonneg_left rho_le_tiny_scale (by norm_num)).trans (by norm_num)
  have h1 := mul_le_mul_of_nonneg_left (hGap.trans hD) (show (0 : ℝ) ≤ 2*10^77 by norm_num)
  have h2 := mul_le_mul_of_nonneg_right hE hΔ
  norm_num [qGrid,gain] at hu ⊢
  linarith only [hc,h1,h2,hu,hWL,hz]

end WeightedECSS
