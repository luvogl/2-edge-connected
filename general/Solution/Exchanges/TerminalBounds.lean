module

public import Solution.Exchanges.IntegratedComparison
import Solution.Parameters
import Mathlib.Tactic

/-! Convert the potential test into the two parameter regimes of the terminal packing. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

theorem smallA_pos {h : ℚ} (hh : 0 < h) (hh' : h ≤ 1/100) : 0 < smallA h := by
  have hm := mSteps_pos hh hh'
  unfold smallA
  positivity

theorem smallA_le {h : ℚ} (hh : 0 < h) (hh' : h ≤ 1/100) : smallA h ≤ 1/100 := by
  have hM : (1 : ℚ) ≤ mSteps h := by exact_mod_cast mSteps_pos hh hh'
  have hn : (0 : ℚ) < mSteps h := zero_lt_one.trans_le hM
  have hh₁ : h ≤ 1 := hh'.trans (by norm_num)
  have hc : h^3 ≤ 1 := pow_le_one₀ hh.le hh₁
  have hN : (1 : ℚ) ≤ (mSteps h : ℚ)^2 := one_le_pow₀ hM
  unfold smallA
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [hc,hN]

theorem epsilon_eq_square (h : ℚ) : epsilon h = (smallA h)^2/100 := by
  have h' := Graph.epsilon_eq_nu_mul h
  have h' : epsilon h = nu h * smallA h := by exact_mod_cast h'
  rw [h',nu]
  ring

namespace Graph

variable (G : Graph)

theorem terminal_packing_bounds {h : ℚ} (hh : 0 < h) (hh' : h ≤ 1/100)
    {x : Point G} {r : V G} {D : Arcs G} (hD : G.packing r D)
    (hz : 0 < G.z x) (hpot : G.potential h D ≤ (2 + (nu h : ℝ))*G.z x)
    (hm : (1 - (smallA h : ℝ))*G.z x < G.packingMST D) :
    G.packingMST D ≤ 101/100*G.z x ∧ G.arcPrice D ≤ (2 + (epsilon h : ℝ))*G.z x ∧
      G.arcPrice D - 2*G.packingMST D ≤ 3*(smallA h : ℝ)*G.z x := by
  have ha : (0 : ℝ) < smallA h := by exact_mod_cast smallA_pos hh hh'
  have ha' : (smallA h : ℝ) ≤ (1 : ℝ)/100 := by
    have H := (Rat.cast_le (K := ℝ)).mpr (smallA_le hh hh')
    push_cast at H
    exact H
  have he : (epsilon h : ℝ) = (smallA h : ℝ)^2/100 := by
    rw [epsilon_eq_square]
    push_cast
    rfl
  have hν : (0 : ℝ) ≤ nu h := by unfold nu; push_cast; positivity
  have hp := mul_le_mul_of_nonneg_left hm.le hν
  have hr := G.packingMST_le_half_arcPrice hD
  have he' : (epsilon h : ℝ) ≤ smallA h := by nlinarith only [he,ha,ha',mul_nonneg ha.le (sub_nonneg.mpr ha')]
  have he'' : (epsilon h : ℝ) ≤ 2/100 := he'.trans (ha'.trans (by norm_num))
  have hArc : G.arcPrice D ≤ (2 + (epsilon h : ℝ))*G.z x := by
    unfold potential at hpot
    rw [epsilon_eq_nu_mul]
    linarith only [hpot,hp]
  refine ⟨?_,hArc,?_⟩
  · have hδ := mul_le_mul_of_nonneg_right he'' hz.le
    linarith only [hr,hArc,hδ]
  · have hδ := mul_le_mul_of_nonneg_right he' hz.le
    linarith only [hm,hArc,hδ]

theorem terminal_discount {h : ℚ} (hh : 0 < h) (hh' : h ≤ 1/100) {z : ℝ} (hz : 0 < z)
    {b m : ℚ} (hm₀ : 0 ≤ m) (hm : (m : ℝ) ≤ (1-(smallA h : ℝ))*z)
    (hpot : (b : ℝ) + (nu h : ℝ)*m ≤ (2+(nu h : ℝ))*z)
    {zr : ℚ} (heq : (zr : ℝ) = z) :
    let u := min (1/2 : ℚ) (1-m/zr)
    smallA h ≤ u ∧ u ≤ 1/2 ∧ (m : ℝ) ≤ (1-(u : ℝ))*z ∧
      (b : ℝ) ≤ (2+(u : ℝ)^2/100)*z ∧ (epsilon h : ℝ) ≤ (u : ℝ)^2/100 := by
  let a := (smallA h : ℝ)
  let v := 1-(m : ℝ)/z
  let u := min (1/2 : ℚ) (1-m/zr)
  have hu : (u : ℝ) = min (1/2 : ℝ) v := by
    simp only [u,v,Rat.cast_min,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_sub,heq]
  have ha : 0 < a := by dsimp only [a]; exact_mod_cast smallA_pos hh hh'
  have hab : a ≤ 1/100 := by
    have H := (Rat.cast_le (K := ℝ)).mpr (smallA_le hh hh')
    push_cast at H
    exact H
  have hV : v*z = z-(m : ℝ) := by dsimp only [v]; field_simp [hz.ne']
  have hvm : a ≤ v := by
    apply le_of_mul_le_mul_right _ hz
    rw [hV]
    linarith only [hm]
  have hm0 : (0 : ℝ) ≤ m := by exact_mod_cast hm₀
  have hv : v ≤ 1 := by dsimp only [v]; linarith only [div_nonneg hm0 hz.le]
  have hmin : a ≤ (u : ℝ) := by rw [hu]; exact le_min (hab.trans (by norm_num)) hvm
  have hmax : (u : ℝ) ≤ v := hu ▸ min_le_right _ _
  have hcost : (m : ℝ) ≤ (1-(u : ℝ))*z := by
    have h := mul_le_mul_of_nonneg_right hmax hz.le
    linarith only [h,hV]
  have he : (epsilon h : ℝ) = a^2/100 := by rw [epsilon_eq_square]; push_cast; rfl
  have hν : (nu h : ℝ) = a/100 := by unfold nu; push_cast; rfl
  have hquad : a*v ≤ (u : ℝ)^2 := by
    rw [hu]
    by_cases h : v ≤ 1/2
    · rw [min_eq_right h]
      nlinarith only [mul_nonneg (ha.le.trans hvm) (sub_nonneg.mpr hvm)]
    · rw [min_eq_left (le_of_not_ge h)]
      have hx := mul_le_mul_of_nonneg_left hv ha.le
      linarith only [hx,hab]
  have hArc : (b : ℝ) ≤ (2+(u : ℝ)^2/100)*z := by
    rw [hν] at hpot
    have hδ := mul_le_mul_of_nonneg_right hquad hz.le
    calc
      _ ≤ 2*z+(a/100)*(v*z) := by rw [hV]; linarith only [hpot]
      _ ≤ _ := by linarith only [hδ]
  have heps : (epsilon h : ℝ) ≤ (u : ℝ)^2/100 := by
    rw [he]
    have h := mul_le_mul_of_nonneg_left hvm ha.le
    linarith only [h,hquad]
  have huRat : smallA h ≤ u := by
    change (smallA h : ℝ) ≤ (u : ℝ) at hmin
    exact_mod_cast hmin
  exact ⟨huRat,min_le_left _ _,hcost,hArc,heps⟩

end Graph
end WeightedECSS
