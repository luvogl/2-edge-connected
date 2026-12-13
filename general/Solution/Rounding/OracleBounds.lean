module

public import Solution.Ascending.NearMSTContext
import Solution.Parameters
import Mathlib.Tactic

/-! The repricing margin is small enough to preserve the strict
improvement in the original purchase cost. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

theorem epsilon_kappa_positive : 0 < epsilon kappa := by
  have hm := mSteps_pos kappa_pos kappa_le
  unfold epsilon
  have hm' : (0 : ℚ) < mSteps kappa := Nat.cast_pos.mpr hm
  exact div_pos (pow_pos kappa_pos _) (mul_pos (by norm_num) (pow_pos hm' _))

private theorem kappa_le_constant : kappa ≤ 1/10^112 := by
  unfold kappa
  exact div_le_div_of_nonneg_right rho_le_one (by norm_num)

theorem epsilon_kappa_le_half_gain : epsilon kappa ≤ gain/2 := by
  have hP : (1 : ℚ) ≤ mSteps kappa := Nat.one_le_cast.mpr (mSteps_pos kappa_pos kappa_le)
  have hK : kappa ≤ 1 := kappa_le.trans (by norm_num)
  have hPow : kappa^6 ≤ kappa := by
    rw [show (6 : ℕ) = 5+1 by rfl,pow_succ]
    exact mul_le_of_le_one_left kappa_pos.le (pow_le_one₀ kappa_pos.le hK)
  have hD : (1 : ℚ) ≤ 10^12*(mSteps kappa : ℚ)^4 :=
    le_trans (by norm_num : (1 : ℚ) ≤ 10^12)
      (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hP))
  unfold epsilon
  exact ((div_le_self (pow_nonneg kappa_pos.le _) hD).trans hPow).trans
    (kappa_le_constant.trans (by norm_num [gain]))

theorem epsilon_kappa_lt_two : epsilon kappa < 2 :=
  epsilon_kappa_le_half_gain.trans_lt (by norm_num [gain])

private theorem cStar_mul_kappa : (cStar : ℝ)*(kappa : ℝ) = 1/10^37 := by
  have h : cStar*kappa = 1/(10^37 : ℚ) := by
    unfold cStar kappa
    field_simp [rho_pos.ne']
    <;> norm_num
  have hh := congrArg (fun q : ℚ => (q : ℝ)) h
  simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using hh

private theorem repriced_coefficient :
    (2-(gain : ℝ))*(1+2*(kappa : ℝ))+3*(cStar : ℝ)*(kappa : ℝ) ≤ 2-(epsilon kappa : ℝ) := by
  have he : (epsilon kappa : ℝ) ≤ (gain : ℝ)/2 := by
    have h := Rat.cast_le (K := ℝ).mpr epsilon_kappa_le_half_gain
    simpa only [Rat.cast_div,Rat.cast_ofNat] using h
  have hκ : (kappa : ℝ) ≤ 1/10^112 := by
    have h := Rat.cast_le (K := ℝ).mpr kappa_le_constant
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using h
  have hκ0 : (0 : ℝ) ≤ kappa := Rat.cast_nonneg.mpr kappa_pos.le
  have hg : (0 : ℝ) ≤ gain := by norm_num [gain]
  have hprod := mul_nonneg hg hκ0
  rw [mul_assoc (3 : ℝ),cStar_mul_kappa]
  norm_num [gain] at he ⊢
  linarith only [he,hκ,hprod]

theorem repriced_oracle_bound {z zd mst cost : ℝ} (hz : 0 ≤ z)
    (hZ : zd ≤ (1+2*(kappa : ℝ))*z) (hM : (1-(kappa : ℝ))*z ≤ mst)
    (hCost : cost ≤ (2-(gain : ℝ))*zd+(cStar : ℝ)*(zd-mst)) :
    cost ≤ (2-(epsilon kappa : ℝ))*z := by
  have hg : (0 : ℝ) ≤ 2-(gain : ℝ) := by norm_num [gain]
  have hC : (0 : ℝ) ≤ cStar := Rat.cast_nonneg.mpr (div_nonneg (by norm_num) rho_pos.le)
  have hDiff : zd-mst ≤ 3*(kappa : ℝ)*z := by linarith only [hZ,hM]
  have h1 := mul_le_mul_of_nonneg_left hZ hg
  have h2 := mul_le_mul_of_nonneg_left hDiff hC
  have h3 := mul_le_mul_of_nonneg_right repriced_coefficient hz
  linarith only [hCost,h1,h2,h3]

theorem Graph.price_le_admissible_cost (G : Graph) {d : Guide G} (hd : G.admissible d) (H : Edges G) :
    G.price H ≤ G.cost d H := by
  apply sum_le_sum
  intro e _
  by_cases he : e ∈ G.free
  · rw [hd.1 e he]
    exact ((mem_filter.mp he).2).le
  · exact (hd.2 e (mem_sdiff.mpr ⟨mem_univ _,he⟩)).1

end WeightedECSS
