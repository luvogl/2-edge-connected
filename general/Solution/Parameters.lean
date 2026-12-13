module

public import Model
import Mathlib.Tactic

/-! Arithmetic facts about the approximation parameters. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

lemma alpha_nonneg {h : ℚ} (hh : 0 < h) : 0 ≤ alpha h := by
  unfold alpha smallA
  positivity

lemma mSteps_pos {h : ℚ} (hh : 0 < h) (hh' : h ≤ 1/100) : 0 < mSteps h := by
  unfold mSteps
  apply Nat.clog_pos (by decide)
  rw [Nat.lt_ceil]
  have hcube : h ^ 3 ≤ 1 := pow_le_one₀ hh.le (hh'.trans (by norm_num))
  exact (lt_div_iff₀ (pow_pos hh _)).mpr (by norm_num; linarith)

lemma alpha_pos {h : ℚ} (hh : 0 < h) (hh' : h ≤ 1/100) : 0 < alpha h := by
  have hm := mSteps_pos hh hh'
  unfold alpha smallA
  positivity

lemma thinness_pos {h : ℚ} (hh : 0 < h) (hh' : h ≤ 1/100) : 1 ≤ thinness h :=
  Nat.one_le_ceil_iff.mpr (one_div_pos.mpr (alpha_pos hh hh'))

-- Leave the base symbolic while proving positivity. Unfolding the closed
-- power during conversion would make Lean try to evaluate its huge exponent.
private def growthAt (L : ℕ) : ℕ := (1 + 4*L)^periodB

private theorem growthAt_pos (L : ℕ) : 0 < growthAt L := by
  unfold growthAt
  exact Nat.pow_pos_iff.mpr (Or.inl (by omega))

lemma growthA_pos : 0 < growthA := by
  have he : growthA = growthAt largeL := rfl
  exact he.symm ▸ growthAt_pos largeL

lemma tinyT_pos : 0 < tinyT := by
  have ha : (0 : ℚ) < growthA := Nat.cast_pos.mpr growthA_pos
  unfold tinyT
  exact one_div_pos.mpr (mul_pos (by norm_num) ha)

lemma rho_pos : 0 < rho := by
  have ha : (0 : ℚ) < growthA := Nat.cast_pos.mpr growthA_pos
  unfold rho
  exact div_pos tinyT_pos (mul_pos (by norm_num) ha)

lemma tinyT_le_one : tinyT ≤ 1 := by
  have ha : (1 : ℚ) ≤ growthA := Nat.one_le_cast.mpr growthA_pos
  unfold tinyT
  have hden : (1 : ℚ) ≤ 10^50 * (growthA : ℚ) :=
    le_trans (show (1 : ℚ) ≤ 10^50 by norm_num) (le_mul_of_one_le_right (by norm_num) ha)
  exact (div_le_one (zero_lt_one.trans_le hden)).mpr hden

lemma rho_le_one : rho ≤ 1 := by
  have ha : (1 : ℚ) ≤ growthA := Nat.one_le_cast.mpr growthA_pos
  have hden : (1 : ℚ) ≤ 10^55 * (growthA : ℚ) :=
    le_trans (show (1 : ℚ) ≤ 10^55 by norm_num) (le_mul_of_one_le_right (by norm_num) ha)
  unfold rho
  exact (div_le_one (zero_lt_one.trans_le hden)).mpr (tinyT_le_one.trans hden)

lemma kappa_pos : 0 < kappa := by
  unfold kappa
  exact div_pos rho_pos (by norm_num)

lemma kappa_le : kappa ≤ 1 / 100 := by
  unfold kappa
  exact (div_le_div_of_nonneg_right rho_le_one (by norm_num)).trans (by norm_num)

theorem tinyT_le_small : tinyT ≤ 1 / (10^50 : ℚ) := by
  have hg : (1 : ℚ) ≤ growthA := Nat.one_le_cast.mpr growthA_pos
  unfold tinyT
  exact one_div_le_one_div_of_le (by positivity)
    (le_mul_of_one_le_right (by positivity) hg)

theorem rho_le_small : rho ≤ 1 / (10^50 : ℚ) := by
  have hg : (1 : ℚ) ≤ growthA := Nat.one_le_cast.mpr growthA_pos
  have hn : (1 : ℚ) ≤ 10^55 * (growthA : ℚ) :=
    le_trans (by norm_num : (1 : ℚ) ≤ 10^55) (le_mul_of_one_le_right (by positivity) hg)
  unfold rho
  exact ((div_le_iff₀ (lt_of_lt_of_le zero_lt_one hn)).mpr
    (le_mul_of_one_le_right tinyT_pos.le hn)).trans tinyT_le_small

theorem maximal_penalty_small : Graph.penaltyBound periodB True ≤ 1 / 100 := by
  let a := (growthA : ℚ)
  have ha : 0 < a := Nat.cast_pos.mpr growthA_pos
  have ha₁ : 1 ≤ a := Nat.one_le_cast.mpr growthA_pos
  have hρ : rho ≤ tinyT := by
    change tinyT / (10^55 * a) ≤ tinyT
    exact div_le_self tinyT_pos.le (le_trans (by norm_num : (1 : ℚ) ≤ 10^55)
      (le_mul_of_one_le_right (by positivity) ha₁))
  have hat : a * tinyT = 1 / (10^50 : ℚ) := by
    change a * (1 / (10^50 * a)) = _
    field_simp [ha.ne']
  have hcast : ((a : ℚ) : ℝ) = (1 + 4*(largeL : ℝ))^periodB := by
    have he : growthA = growthAt largeL := rfl
    dsimp only [a]
    rw [he,growthAt,Rat.cast_natCast,Nat.cast_pow,Nat.cast_add,Nat.cast_mul]
    norm_num
  have he : a * (5*rho + tinyT) ≤ (1 : ℚ) / 100 := by
    calc
      _ ≤ a * (6*tinyT) := mul_le_mul_of_nonneg_left (by linarith only [hρ]) ha.le
      _ = 6 / (10^50 : ℚ) := by rw [← mul_assoc,mul_comm a 6,mul_assoc,hat]; ring
      _ ≤ _ := by norm_num
  have he' : ((a : ℚ) : ℝ) * (5*(rho : ℝ) + (tinyT : ℝ)) ≤ 1 / 100 := by
    have hh := (Rat.cast_le (K := ℝ)).mpr he
    push_cast at hh
    exact hh
  simpa only [Graph.penaltyBound,ite_true,hcast] using he'

theorem penalty_le_maximal {j : ℕ} (hj : j ≤ periodB) (flag : Prop) :
    Graph.penaltyBound j flag ≤ Graph.penaltyBound periodB True := by
  classical
  have hb : (1 : ℝ) ≤ 1 + 4*(largeL : ℝ) := le_add_of_nonneg_right (by positivity)
  have hn : (0 : ℝ) ≤ (rho : ℝ) := by exact_mod_cast rho_pos.le
  have ht : (0 : ℝ) ≤ (tinyT : ℝ) := by exact_mod_cast tinyT_pos.le
  by_cases h : flag
  · simp only [Graph.penaltyBound,ite_eq_left h,ite_true]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hj) (by positivity)
  · simp only [Graph.penaltyBound,ite_eq_right h,ite_true,add_zero]
    exact mul_le_mul (pow_le_pow_right₀ hb hj) (by linarith) (by positivity)
      (pow_nonneg (zero_le_one.trans hb) _)

theorem penalty_mono_flag (j : ℕ) {f g : Prop} (h : f → g) :
    Graph.penaltyBound j f ≤ Graph.penaltyBound j g := by
  classical
  have ht : (0 : ℝ) ≤ (tinyT : ℝ) := by exact_mod_cast tinyT_pos.le
  unfold Graph.penaltyBound
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hf : f
  · simp [hf,h hf]
  · by_cases hg : g <;> simp [hf,hg,ht]

theorem rho_le_penalty (j : ℕ) (f : Prop) : (rho : ℝ) ≤ Graph.penaltyBound j f := by
  classical
  have hn : (0 : ℝ) ≤ (rho : ℝ) := by exact_mod_cast rho_pos.le
  have ht : (0 : ℝ) ≤ (tinyT : ℝ) := by exact_mod_cast tinyT_pos.le
  have hb : (1 : ℝ) ≤ 1 + 4*(largeL : ℝ) := le_add_of_nonneg_right (by positivity)
  have hnon : 0 ≤ (if f then (tinyT : ℝ) else 0) := by split <;> simp_all
  unfold Graph.penaltyBound
  exact (by linarith only [hn,hnon] : (rho : ℝ) ≤ 5*(rho : ℝ) + if f then (tinyT : ℝ) else 0).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb))

end WeightedECSS
