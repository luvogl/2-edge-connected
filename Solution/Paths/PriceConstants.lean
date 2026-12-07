module

public import Model
import Solution.Graph.DegreeAccounting
import Solution.Paths.LayerStates

/-! Numerical bounds for the cost ratio in the path branch. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

open Graph

private lemma layers_lt {K : ℚ} (hK : 1 ≤ K) : (layers K : ℚ) < 200*K := by
  let n : ℕ := ⌈100*K⌉₊
  have hlarge : 1 < n := by
    apply Nat.lt_ceil.mpr
    norm_num
    linarith only [hK]
  have hprev : (2 ^ (Nat.clog 2 n - 1) : ℕ) < n := Nat.pow_pred_clog_lt_self 2 hlarge
  have hprev' : ((2 ^ (Nat.clog 2 n - 1) : ℕ) : ℚ) < 100*K := Nat.lt_ceil.mp hprev
  have hpos := Nat.clog_pos (by decide : 1 < 2) hlarge
  have hcount : layers K = 2 ^ (Nat.clog 2 n - 1) * 2 := by
    change 2 ^ Nat.clog 2 n = _
    rw [← pow_succ, Nat.sub_add_cancel hpos]
  rw [hcount, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [hprev']

private lemma gamma_cast (K : ℚ) : (gamma K : ℝ) = 1 / (10^8 * (K : ℝ)^3) := by
  norm_num [gamma]

theorem path_ratio_lt (G : Graph) (K : ℚ) (x : Point G) (hx : G.pathContext K x) :
    G.rho K x < 130/100 := by
  let k : ℝ := K
  let l : ℝ := layers K
  let g : ℝ := gamma K
  let z := G.z x
  let d := G.slack x
  let I := G.internalPrice x
  let Δ := G.delta x
  have hk : (1 : ℝ) ≤ k := by dsimp [k]; exact_mod_cast hx.1.1
  have hk₀ : 0 < k := zero_lt_one.trans_le hk
  have hl₁ : 100*k ≤ l := by dsimp [k,l]; exact_mod_cast layers_ge K
  have hl₂ : l ≤ 200*k := by dsimp [k,l]; exact_mod_cast (layers_lt hx.1.1).le
  have hl₀ : 0 < l := by linarith only [hl₁, hk]
  obtain ⟨_, _, _, _, _, hkmin, hkx, hxz, _, _, hΔ⟩ := degree_accounting G K x hx.1
  have hkmin' : (1 : ℝ) ≤ G.k := by exact_mod_cast hkmin
  have hz : 0 < z := by dsimp [z]; linarith only [hkmin', hkx, hxz]
  have hΔ₀ : 0 ≤ Δ := hΔ.1
  have hΔg : Δ ≤ 3*g := hx.2.2.2.2
  have hdg : d ≤ g*z := hx.2.2.1
  have hIg : I ≤ (3*g)*z := hx.2.2.2.1.trans (mul_le_mul_of_nonneg_right hΔg hz.le)
  have hg : g = 1 / (10^8 * k^3) := gamma_cast K
  have hg₀ : 0 ≤ g := by rw [hg]; positivity
  have hgk : k^3 * g = 1/10^8 := by rw [hg]; field_simp
  have hkSq : k^2 ≤ k^3 := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (sq_nonneg _) hk
  have hk₃ : k ≤ k^3 := by
    calc
      k = k*1 := by simp
      _ ≤ k*k := mul_le_mul_of_nonneg_left hk hk₀.le
      _ = k^2 := by ring
      _ ≤ _ := hkSq
  have h6 : 6*k/l ≤ 6/100 := (div_le_iff₀ hl₀).mpr (by linarith only [hl₁])
  have h4 : 4*k/l ≤ 4/100 := (div_le_iff₀ hl₀).mpr (by linarith only [hl₁])
  have h22 : 22*k*d/z ≤ 22*k*g := (div_le_iff₀ hz).mpr (by
    have h := mul_le_mul_of_nonneg_left hdg (show 0 ≤ 22*k by positivity)
    linarith only [h])
  have hI : 6*k*I/z ≤ 18*k*g := (div_le_iff₀ hz).mpr (by
    have h := mul_le_mul_of_nonneg_left hIg (show 0 ≤ 6*k by positivity)
    linarith only [h])
  have hsmall : k*g ≤ 1/10^8 := (mul_le_mul_of_nonneg_right hk₃ hg₀).trans_eq hgk
  have h72rad : k^2*l*Δ ≤ 6/10^6 := by
    calc
      _ ≤ k^2*(200*k)*(3*g) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hl₂ (sq_nonneg _)) hΔg hΔ₀ (by positivity)
      _ = 600*(k^3*g) := by ring
      _ = _ := by rw [hgk]; norm_num
  have h72sq : (72*k*Real.sqrt (l*Δ))^2 = 72^2*(k^2*l*Δ) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hl₀.le hΔ₀)]
    ring
  have h72 : 72*k*Real.sqrt (l*Δ) ≤ 18/100 := by
    have hb := mul_le_mul_of_nonneg_left h72rad (by norm_num : (0 : ℝ) ≤ 72^2)
    have hn : 0 ≤ 72*k*Real.sqrt (l*Δ) := by positivity
    apply (sq_le_sq₀ hn (by norm_num)).mp
    rw [h72sq]
    linarith only [hb]
  have h201 : l+1 ≤ 201*k := by linarith only [hl₂, hk]
  have h2rad : 2*k*(l+1)*Δ ≤ 1206/10^8 := by
    calc
      _ ≤ 2*k*(201*k)*(3*g) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h201 (by positivity)) hΔg hΔ₀ (by positivity)
      _ = 1206*(k^2*g) := by ring
      _ ≤ 1206*(k^3*g) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkSq hg₀) (by norm_num)
      _ = _ := by rw [hgk]; ring
  have h2 : 2 * Real.sqrt (2*k*(l+1)*Δ) ≤ 8/1000 := by
    have h : Real.sqrt (2*k*(l+1)*Δ) ≤ 4/1000 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith only [h2rad]
    linarith only [h]
  change 1 + 6*k/l + 4*k/l + 22*k*d/z + 6*k*I/z +
    72*k*Real.sqrt (l*Δ) + 2*Real.sqrt (2*k*(l+1)*Δ) < 130/100
  linarith only [h6, h4, h22, hI, hsmall, h72, h2]

theorem path_price_before_reduction (G : Graph) (K : ℚ) (x : Point G) (hx : G.pathContext K x)
    {cost z₀ : ℝ} (hz₀ : 0 < z₀) (hz : G.z x ≤ (1+2*(gamma K : ℝ))*z₀)
    (hc : cost ≤ G.rho K x * G.z x) : cost < 1301/1000*z₀ := by
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hx.1.1
  have hk₃ : 1 ≤ (K : ℝ)^3 := one_le_pow₀ hk
  have hγ : (gamma K : ℝ) ≤ 1/10^8 := by
    rw [gamma_cast]
    apply one_div_le_one_div_of_le (by norm_num)
    simpa using mul_le_mul_of_nonneg_left hk₃ (by norm_num : (0 : ℝ) ≤ 10^8)
  obtain ⟨_, _, _, _, _, hkmin, hkx, hxz, _, _, _⟩ := degree_accounting G K x hx.1
  have hkmin' : (1 : ℝ) ≤ G.k := by exact_mod_cast hkmin
  have hzpos : 0 < G.z x := by linarith only [hkmin', hkx, hxz]
  have hscaled : G.z x ≤ (1 + 2/(10^8 : ℝ)) * z₀ :=
    hz.trans (mul_le_mul_of_nonneg_right (by linarith only [hγ]) hz₀.le)
  calc
    cost ≤ G.rho K x * G.z x := hc
    _ < (130/100) * G.z x := mul_lt_mul_of_pos_right (path_ratio_lt G K x hx) hzpos
    _ ≤ (130/100) * ((1 + 2/(10^8 : ℝ)) * z₀) := mul_le_mul_of_nonneg_left hscaled (by norm_num)
    _ ≤ _ := by linarith only [hz₀]

end BoundedWeights
