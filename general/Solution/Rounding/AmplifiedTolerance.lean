module

public import Solution.Rounding.OracleBounds
import Solution.Exchanges.TerminalBounds
import Solution.ThinSets.Ratio
import Solution.Parameters
import Mathlib.Tactic

/-! A larger tolerance yields weaker thin inequalities and a strictly
smaller rounding factor. The gap gives room for an interior ball in
the objective search. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

open Filter Set
open scoped Topology

private theorem kappa_small : kappa ≤ 1/10^112 := by
  unfold kappa
  exact div_le_div_of_nonneg_right rho_le_one (by norm_num)

private theorem exists_search_tolerance_at (kappa : ℚ)
    (kappa_pos : 0 < kappa) (kappa_le : kappa ≤ 1/100) :
    ∃ h : ℚ, kappa < h ∧ h ≤ 2*kappa ∧ mSteps h = mSteps kappa ∧ thinness h = thinness kappa := by
  let k := mSteps kappa
  let b := thinness kappa
  have hk : 0 < k := mSteps_pos kappa_pos kappa_le
  have hb : 0 < b := thinness_pos kappa_pos kappa_le
  let f (h : ℚ) := 250 / h^3
  let g (h : ℚ) := (8*10^5*(k : ℚ)^2) / h^3
  have hfcont : ContinuousAt f kappa := continuousAt_const.div
    (continuousAt_id.pow 3) (pow_ne_zero _ kappa_pos.ne')
  have hgcont : ContinuousAt g kappa := continuousAt_const.div
    (continuousAt_id.pow 3) (pow_ne_zero _ kappa_pos.ne')
  have hInv (h : ℚ) (hK : mSteps h = k) : 1 / alpha h = g h := by
    unfold alpha smallA
    rw [hK]
    simp only [one_div,div_div_eq_mul_div,inv_div,g]
    ring
  have hf : ((2^(k-1) : ℕ) : ℚ) < f kappa := by
    apply Nat.lt_ceil.mp
    apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp
    show k-1 < k
    omega
  have hg : ((b-1 : ℕ) : ℚ) < g kappa := by
    rw [← hInv kappa rfl]
    exact (Nat.ceil_eq_iff hb.ne').mp (show ⌈1 / alpha kappa⌉₊ = b from rfl) |>.1
  letI : NeBot (𝓝[Set.Ioi kappa] kappa) := nhdsWithin_Ioi_neBot le_rfl
  have hf' : ∀ᶠ h in 𝓝[Set.Ioi kappa] kappa, ((2^(k-1) : ℕ) : ℚ) < f h :=
    eventually_nhdsWithin_of_eventually_nhds (hfcont.eventually_const_lt hf)
  have hg' : ∀ᶠ h in 𝓝[Set.Ioi kappa] kappa, ((b-1 : ℕ) : ℚ) < g h :=
    eventually_nhdsWithin_of_eventually_nhds (hgcont.eventually_const_lt hg)
  have hi : ∀ᶠ h in 𝓝[Set.Ioi kappa] kappa, h ∈ Set.Ioo kappa (2*kappa) :=
    Ioo_mem_nhdsGT (by linarith only [kappa_pos])
  obtain ⟨h,hh,hf',hg'⟩ := (hi.and (hf'.and hg')).exists
  have hMono (a : ℚ) (ha : 0 ≤ a) : a/h^3 ≤ a/kappa^3 :=
    div_le_div_of_nonneg_left ha (pow_pos kappa_pos _) (pow_le_pow_left₀ kappa_pos.le hh.1.le _)
  have hK : mSteps h = k := by
    apply le_antisymm
    · exact Nat.clog_mono_right _ (Nat.ceil_mono (hMono 250 (by norm_num)))
    · have hL : k-1 < mSteps h :=
        (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (Nat.lt_ceil.mpr hf')
      omega
  refine ⟨h,hh.1,hh.2.le,hK,?_⟩
  apply (Nat.ceil_eq_iff hb.ne').mpr
  rw [hInv h hK]
  refine ⟨hg',?_⟩
  calc
    g h ≤ g kappa := hMono _ (by positivity)
    _ = 1 / alpha kappa := (hInv kappa rfl).symm
    _ ≤ b := Nat.le_ceil _

private theorem exists_search_tolerance :
    ∃ h : ℚ, kappa < h ∧ h ≤ 2*kappa ∧ mSteps h = mSteps kappa ∧ thinness h = thinness kappa :=
  exists_search_tolerance_at kappa kappa_pos kappa_le

def searchTolerance : ℚ := Classical.choose exists_search_tolerance

private theorem searchTolerance_spec :
    kappa < searchTolerance ∧ searchTolerance ≤ 2*kappa ∧
      mSteps searchTolerance = mSteps kappa ∧ thinness searchTolerance = thinness kappa :=
  Classical.choose_spec exists_search_tolerance

theorem kappa_lt_searchTolerance : kappa < searchTolerance := searchTolerance_spec.1

theorem searchTolerance_pos : 0 < searchTolerance := kappa_pos.trans kappa_lt_searchTolerance

private theorem searchTolerance_le_small : searchTolerance ≤ 2/10^112 := by
  exact searchTolerance_spec.2.1.trans (by linarith only [kappa_small])

theorem searchTolerance_le : searchTolerance ≤ 1/100 :=
  searchTolerance_le_small.trans (by norm_num)

theorem epsilon_search_gt : epsilon kappa < epsilon searchTolerance := by
  unfold epsilon
  rw [searchTolerance_spec.2.2.1]
  have hm := mSteps_pos kappa_pos kappa_le
  exact div_lt_div_of_pos_right (pow_lt_pow_left₀ kappa_lt_searchTolerance kappa_pos.le (by decide)) (by positivity)

theorem epsilon_search_le : epsilon searchTolerance ≤ 1 := by
  rw [epsilon_eq_square]
  have hh := pow_le_pow_left₀ (smallA_pos searchTolerance_pos searchTolerance_le).le
    (smallA_le searchTolerance_pos searchTolerance_le) 2
  nlinarith only [hh]

theorem repriced_search_bound {z zd mst cost : ℝ} (hz : 0 ≤ z)
    (hZ : zd ≤ (1+2*(searchTolerance : ℝ))*z) (hM : (1-(searchTolerance : ℝ))*z ≤ mst)
    (hCost : cost ≤ (2-(gain : ℝ))*zd+(cStar : ℝ)*(zd-mst)) :
    cost ≤ (2-(epsilon searchTolerance : ℝ))*z := by
  have hg : (0 : ℝ) ≤ 2-(gain : ℝ) := by norm_num [gain]
  have hC : (0 : ℝ) ≤ cStar := Rat.cast_nonneg.mpr (div_nonneg (by norm_num) rho_pos.le)
  have hDiff : zd-mst ≤ 3*(searchTolerance : ℝ)*z := by linarith only [hZ,hM]
  have h1 := mul_le_mul_of_nonneg_left hZ hg
  have h2 := mul_le_mul_of_nonneg_left hDiff hC
  have hk : (cStar : ℝ)*(kappa : ℝ) = 1/10^37 := by
    have h : cStar*kappa = (1 : ℚ)/10^37 := by
      unfold cStar kappa
      field_simp [rho_pos.ne']
      <;> norm_num
    have hc := congrArg (fun q : ℚ => (q : ℝ)) h
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using hc
  have hProd : (cStar : ℝ)*(searchTolerance : ℝ) ≤ 2/10^37 := by
    have h : (searchTolerance : ℝ) ≤ 2*(kappa : ℝ) := by exact_mod_cast searchTolerance_spec.2.1
    calc
      _ ≤ (cStar : ℝ)*(2*(kappa : ℝ)) := mul_le_mul_of_nonneg_left h hC
      _ = _ := by linarith only [hk]
  have hK : (searchTolerance : ℝ) ≤ 2/10^112 := by
    simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr searchTolerance_le_small
  have hTA : epsilon searchTolerance ≤ gain/2 := by
    have hN : (1 : ℚ) ≤ mSteps searchTolerance := Nat.one_le_cast.mpr (mSteps_pos searchTolerance_pos searchTolerance_le)
    have hD : (1 : ℚ) ≤ 10^12*(mSteps searchTolerance : ℚ)^4 :=
      le_trans (by norm_num : (1 : ℚ) ≤ 10^12) (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hN))
    have hFive : searchTolerance^5 ≤ 1 :=
      pow_le_one₀ searchTolerance_pos.le (searchTolerance_le.trans (by norm_num))
    have hSix : searchTolerance^6 ≤ searchTolerance := by
      rw [show (6 : ℕ) = 5+1 by rfl,pow_succ]
      exact mul_le_of_le_one_left searchTolerance_pos.le hFive
    exact ((div_le_self (pow_nonneg searchTolerance_pos.le _) hD).trans hSix).trans
      (searchTolerance_le_small.trans (by norm_num [gain]))
  have hE : (epsilon searchTolerance : ℝ) ≤ (gain : ℝ)/2 := by exact_mod_cast hTA
  have hCoef : (2-(gain : ℝ))*(1+2*(searchTolerance : ℝ)) + 3*(cStar : ℝ)*(searchTolerance : ℝ) ≤
      2-(epsilon searchTolerance : ℝ) := by
    rw [mul_assoc (3 : ℝ)]
    have hG : (0 : ℝ) ≤ gain := by norm_num [gain]
    have hT : (0 : ℝ) ≤ searchTolerance := Rat.cast_nonneg.mpr searchTolerance_pos.le
    have hP := mul_nonneg hG hT
    norm_num [gain] at hE ⊢
    linarith only [hE,hK,hP,hProd]
  have h3 := mul_le_mul_of_nonneg_right hCoef hz
  linarith only [hCost,h1,h2,h3]

namespace Graph

private theorem alpha_search_ge : alpha kappa ≤ alpha searchTolerance := by
  unfold alpha smallA
  rw [searchTolerance_spec.2.2.1]
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ kappa_pos.le kappa_lt_searchTolerance.le _) (by positivity))
    (by norm_num)

theorem thinViolation_of_search (G : Graph) {x : Point G} {w : Word}
    (hv : G.thinViolation searchTolerance x w) : G.thinViolation kappa x w := by
  obtain ⟨T,r,U,hT,hU,hFail,rfl⟩ := hv
  refine ⟨T,r,U,hT,hU,?_,rfl⟩
  intro hRow
  apply hFail
  unfold thinRow at hRow ⊢
  rw [searchTolerance_spec.2.2.2]
  apply le_trans (Rat.cast_le.mpr ?_) hRow
  have hH : 0 ≤ G.h T (thinness kappa) U := by
    unfold Graph.h
    dsimp only
    split
    · rename_i h
      have hh := min'_mem _ h
      obtain ⟨C,hC,hEq⟩ := mem_image.mp hh
      rw [← hEq]
      exact div_nonneg (familyPrice_nonneg G _ _) (mem_filter.mp hC).2.2.le
    · exact le_rfl
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_left alpha_search_ge _) (familyPrice_nonneg G _ _)) hH

end Graph
end WeightedECSS
