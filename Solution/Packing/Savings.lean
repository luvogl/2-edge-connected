module

public import Model
import Solution.Graph.DegreeAccounting
import Solution.Packing.ArcExpectations
import Solution.Packing.CompletedRuns
import Solution.Packing.Discounts
import Solution.Probability.FiniteMean
import Solution.Rounding.Phi
import Solution.ThinSets.Ratio

/-! A discount on the connecting tree yields a saving in the packing branch. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

private theorem phi_discount_bound (z a v s ε : ℝ) (hz : 0 < z) (ha : 0 ≤ a) (haz : a ≤ z)
    (hv : 0 ≤ v) (hvz : v ≤ 2*z) (hs : 0 ≤ s) (hsv : s*z ≤ v-a)
    (hε : ε ∈ Set.Icc (0 : ℝ) (1/2)) :
    phi (a/(1-ε)) v ≤ v - z*saving s + 2*ε*z := by
  have hrescale := phi_properties.2.2.2.2 a v ε ha hv hε
  have hε' : 0 ≤ 2*ε := by linarith only [hε.1]
  have hexp : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  have herr : 2*ε*v/Real.exp 1 ≤ 2*ε*z := by
    apply (div_le_iff₀ (Real.exp_pos 1)).mpr
    calc
      _ ≤ 2*ε*(2*z) := mul_le_mul_of_nonneg_left hvz hε'
      _ = (2*ε*z)*2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (mul_nonneg hε' hz.le)
  have hsave : z * saving s ≤ v - phi a v := by
    rcases ha.eq_or_lt with h | h
    · subst a
      have hphi : phi 0 v = 0 := by
        unfold phi
        split_ifs with hv'
        · linarith
        · simp
      have hlog : 0 ≤ Real.log (1+s) := Real.log_nonneg (by linarith)
      simp only [saving, hphi, sub_zero] at hsv ⊢
      nlinarith only [hsv, mul_nonneg hz.le hlog]
    · have hsz : 0 ≤ s*z := mul_nonneg hs hz.le
      have hm := phi_properties.2.2.2.1 a z (s*z) (v-a) h haz hsz hsv
      have hi := phi_properties.2.2.1 z (s*z) hz hsz
      rw [show a + (v-a) = v by ring, hi, mul_div_cancel_right₀ _ hz.ne'] at hm
      unfold saving
      linarith only [hm]
  linarith only [hrescale, herr, hsave]

open Graph

section

variable (G : Graph) (K : ℚ) (x : Point G) (hx : G.context K x)
    (r : V G) (w : Mix (Pair G)) (hw : G.packing x r w) (Q : Pair G → Edges G)
include hx hw

/-- lem:savings -/
theorem packing_savings (s : ℝ) (H : Pair G → Edges G) (hr : G.completedRuns K x r w Q H)
    (rule : (s = G.slack x/G.z x ∧ ∀ d ∈ w, G.minimumTree d.1 (Q d.1) (fun e => G.c e-1)) ∨
      (s = G.delta x ∧ ∀ d ∈ w, G.minimumTree d.1 (Q d.1) (fun e => G.c e*(1-x e)))) :
    G.bestBound w Q H ((2-saving s+2*eta K)*G.z x) := by
  let z := G.z x
  let R := mean w (fun D => G.price (Q D))
  let J := mean w (fun D => G.spend x (Q D))
  let v := 2*z - R
  let t := z - J
  let ε : ℝ := eta K
  have hε : ε ∈ Set.Icc (0 : ℝ) (1/2) := by
    constructor
    · change (0 : ℝ) ≤ (eta K : ℝ)
      exact_mod_cast (eta_pos hx.1).le
    · change (eta K : ℝ) ≤ 1/2
      have h : (eta K : ℝ) ≤ ((1/2 : ℚ) : ℝ) := Rat.cast_le.mpr (eta_le_half hx.1)
      norm_num at h
      exact h
  have hden : 0 < 1 - ε := by linarith only [hε.2]
  obtain ⟨_, _, _, _, _, hk, hkz, hmz, _, hslack, hdelta⟩ := degree_accounting G K x hx
  have hk' : (1 : ℝ) ≤ G.k := by exact_mod_cast hk
  have hz : 0 < z := by dsimp [z]; linarith only [hk', hkz, hmz]
  have hc (d : Pair G × ℚ) (hd : d ∈ w) : G.connects d.1 (Q d.1) := by
    rcases rule with ⟨_, hq⟩ | ⟨_, hq⟩
    · exact (hq d hd).1
    · exact (hq d hd).1
  have hs : 0 ≤ s := by
    rcases rule with ⟨hs, _⟩ | ⟨hs, _⟩
    · rw [hs]; exact hslack.1
    · rw [hs]; exact hdelta.1
  have hJ : 0 ≤ J := by
    unfold J
    rw [← mean_const w hw.1 0]
    exact mean_mono w hw.1.1 fun d hd =>
      spend_nonneg_of_links G hx.2.2.2.2 ((hc d hd).1.trans (lo_subset_links G))
  have hJz : J ≤ z := by
    unfold J z
    rw [← mean_const w hw.1 (G.z x)]
    exact mean_mono w hw.1.1 fun d hd => spend_le_z G hx.2.2.2.2 ((hc d hd).1.trans (lo_subset_links G))
  have ht : 0 ≤ t := sub_nonneg.mpr hJz
  have htz : t ≤ z := sub_le_self _ hJ
  have hR : 0 ≤ R := by
    unfold R
    rw [← mean_const w hw.1 0]
    apply mean_mono w hw.1.1
    intro d _
    exact_mod_cast (sum_nonneg fun e (_ : e ∈ Q d.1) => G.nonneg e)
  have hvz : v ≤ 2*z := sub_le_self _ hR
  have hRz : R ≤ 2*z := by
    have hprice : R ≤ mean w G.arcPrice :=
      mean_mono w (f := fun D => (G.price (Q D) : ℝ)) hw.1.1 fun d hd =>
        connecting_price_le_arcPrice G (hc d hd)
    exact hprice.trans (mean_arcPrice_le G hw)
  have hv : 0 ≤ v := sub_nonneg.mpr hRz
  obtain ⟨hfeasible, d, hmem, hbest⟩ := completedRuns_best_bound G K x hx r w hw Q H hc hr
  change (G.price (Q d.1 ∪ H d.1) : ℝ) ≤ R + phi (t/(1-ε)) v at hbest
  have hsaving : phi (t/(1-ε)) v ≤ v - z * saving s + 2*ε*z := by
    rcases rule with ⟨hs', hq⟩ | ⟨hs', hq⟩
    · have hR' : R ≤ z - G.slack x - 1 := unit_discount G K x hx r w hw Q hq
      have hgap : s*z ≤ v-z := by
        rw [hs', show z = G.z x by rfl, div_mul_cancel₀ _ hz.ne']
        unfold v
        linarith only [hR']
      have hmono := phi_properties.2.1 (t/(1-ε)) (z/(1-ε)) v v (div_nonneg ht hden.le)
        (div_le_div_of_nonneg_right htz hden.le) hv le_rfl
      exact hmono.trans (phi_discount_bound z z v s ε hz hz.le le_rfl hv hvz hs hgap hε)
    · obtain ⟨hR', heq⟩ := fractional_discount G K x hx r w hw Q hq
      rw [heq] at hR'
      have hgap : s*z ≤ v-t := by
        rw [hs']
        change R - J ≤ (1 - G.delta x) * z at hR'
        unfold v t
        linarith only [hR']
      exact phi_discount_bound z t v s ε hz ht htz hv hvz hs hgap hε
  refine ⟨hfeasible, d, hmem, ?_⟩
  change (G.price (Q d.1 ∪ H d.1) : ℝ) ≤ (2-saving s+2*ε)*z
  unfold v at hsaving
  linarith only [hbest, hsaving]

end
end BoundedWeights
