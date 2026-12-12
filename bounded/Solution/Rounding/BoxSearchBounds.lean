module

public import Solution.Rounding.OracleSeparators
import Solution.Graph.DegreeAccounting
import Solution.Normalization.Optimum
import Solution.Relaxation.Benchmarks
import Solution.Rounding.Decision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A polynomial grid of budgets and a polynomial iteration bound for a feasible box. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Graph

@[expose] def searchRadius (K : ℚ) (m : ℕ) : ℚ := sigma K / (12*K*(m+1))

@[expose] def searchStep (K : ℚ) (m : ℕ) : ℚ := searchRadius K m / K

@[expose] def tickMultiplier (K : ℚ) : ℕ := ⌈576*K^3/(sigma K)^2⌉.toNat+1

@[expose] def searchTicks (K : ℚ) (m : ℕ) : ℕ := tickMultiplier K * (m+1)^3

@[expose] def budgetSpacing (K : ℚ) : ℚ := sigma K/4

@[expose] def budgetAt (K : ℚ) (i : ℕ) : ℚ := 1+(i:ℚ)*budgetSpacing K

@[expose] def budgetMultiplier (K : ℚ) : ℕ := ⌈K/budgetSpacing K⌉.toNat+1

@[expose] def budgetCount (K : ℚ) (m : ℕ) : ℕ := budgetMultiplier K*(m+1)+1

lemma searchRadius_pos {K : ℚ} (hK : 1 ≤ K) (m : ℕ) : 0 < (searchRadius K m : ℝ) := by
  have hk : (0 : ℝ) < K := by exact_mod_cast zero_lt_one.trans_le hK
  rw [searchRadius,Rat.cast_div,Rat.cast_mul,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_add,Rat.cast_natCast,Rat.cast_one]
  exact div_pos (sigma_pos hK) (by positivity)

lemma searchRadius_small {K : ℚ} (hK : 1 ≤ K) (m : ℕ) : (searchRadius K m : ℝ) ≤ 1/2 := by
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hD : (12 : ℝ) ≤ 12*(K:ℝ)*((m:ℝ)+1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (Nat.cast_nonneg (α := ℝ) m)]
  push_cast [searchRadius]
  apply (div_le_iff₀ (by linarith only [hD])).mpr
  linarith [sigma_upper hK]

lemma exceeds_search_distance {K : ℚ} (hK : 1 ≤ K) (m : ℕ) :
    (4 : ℝ)*m < (searchTicks K m : ℝ)*(searchRadius K m : ℝ)^2/K := by
  let k : ℝ := K
  let s : ℝ := sigma K
  let n : ℝ := (m:ℝ)+1
  have hk : 0 < k := by dsimp [k]; exact_mod_cast zero_lt_one.trans_le hK
  have hs : 0 < s := sigma_pos hK
  have hn : 0 < n := by dsimp [n]; positivity
  have hδ : (searchRadius K m : ℝ) = s/(12*k*n) := by push_cast [searchRadius,k,s,n]; rfl
  let q : ℚ := 576*K^3/(sigma K)^2
  have hq : 0 ≤ q := by
    have hk₀ : (0 : ℚ) < K := zero_lt_one.trans_le hK
    dsimp [q]
    positivity
  have hceil : (q : ℝ) < (tickMultiplier K : ℝ) := by
    have hUp : q ≤ (⌈q⌉ : ℚ) := Int.le_ceil q
    have hSign : 0 ≤ ⌈q⌉ := by exact_mod_cast hq.trans hUp
    have hLess : q < ((⌈q⌉.toNat+1 : ℕ) : ℚ) := by
      rw [Nat.cast_add,Nat.cast_one,← Int.cast_natCast,Int.toNat_of_nonneg hSign]
      linarith only [hUp]
    exact_mod_cast hLess
  have hqEq : (q : ℝ) = 576*k^3/s^2 := by push_cast [q,k,s]; rfl
  have hScale : 0 < n^3*(s/(12*k*n))^2/k := by positivity
  calc
    _ < 4*n := by dsimp [n]; linarith
    _ = (q : ℝ)*(n^3*(s/(12*k*n))^2/k) := by rw [hqEq]; field_simp; ring
    _ < (tickMultiplier K : ℝ)*(n^3*(s/(12*k*n))^2/k) := mul_lt_mul_of_pos_right hceil hScale
    _ = _ := by rw [searchTicks,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,hδ]; dsimp only [n,k]; ring

lemma one_le_weakLp (G : Graph) (K : ℚ) (hK : 1 ≤ K) (hn : 2 ≤ G.n) (hN : G.normal K) (hf : G.feasible univ) :
    1 ≤ G.weakLp K := by
  obtain ⟨x,hx,_,hz⟩ := exists_weak_lp_point G K hK hf
  obtain ⟨_,_,_,_,_,hk,hm,hz',_,_,_⟩ := degree_accounting G K x ⟨hK,hn,hN,hf,hx⟩
  rw [hz]
  exact (by exact_mod_cast hk : (1 : ℝ) ≤ G.k).trans (hm.trans hz')

lemma weakLp_le_edge_bound (G : Graph) (K : ℚ) (hK : 1 ≤ K) (hN : G.normal K) (hf : G.feasible univ) :
    G.weakLp K ≤ (G.m : ℝ)*K := by
  obtain ⟨x,hx,_,hz⟩ := exists_weak_lp_point G K hK hf
  have hk : 0 ≤ (K : ℝ) := by exact_mod_cast zero_le_one.trans hK
  have hcard : G.links.card ≤ G.m := by simpa using card_le_univ G.links
  rw [hz]
  unfold Graph.z Graph.spend
  calc
    _ ≤ ∑ _ ∈ G.links, (K : ℝ) := sum_le_sum fun e he => by
      have hc : (G.c e : ℝ) ≤ K := by exact_mod_cast (hN.2.2.2 e he).2
      exact (mul_le_mul_of_nonneg_left (cut_box G hx he).2 (by exact_mod_cast G.nonneg e)).trans (by simpa only [mul_one] using hc)
    _ = (G.links.card : ℝ)*K := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hk

lemma budgetAt_pos {K : ℚ} (hK : 1 ≤ K) (i : ℕ) : 1 ≤ budgetAt K i := by
  have hs : 0 < sigma K := by exact_mod_cast sigma_pos hK
  unfold budgetAt budgetSpacing
  exact le_add_of_nonneg_right (by positivity)

lemma budgetAt_mono {K : ℚ} (hK : 1 ≤ K) : Monotone (budgetAt K) := by
  intro i j h
  have hs : 0 < sigma K := by exact_mod_cast sigma_pos hK
  unfold budgetAt budgetSpacing
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)) _

lemma finds_grid_budget (G : Graph) (K : ℚ) (hK : 1 ≤ K) (hn : 2 ≤ G.n) (hN : G.normal K) (hf : G.feasible univ) :
    ∃ i < budgetCount K G.m, G.weakLp K + (budgetSpacing K : ℝ) ≤ (budgetAt K i : ℝ) ∧
      (budgetAt K i : ℝ) ≤ G.weakLp K + 2*(budgetSpacing K : ℝ) := by
  let s : ℝ := budgetSpacing K
  let L := G.weakLp K
  have hs : 0 < s := by dsimp [s,budgetSpacing]; norm_num only [Rat.cast_div,Rat.cast_ofNat]; exact div_pos (sigma_pos hK) (by norm_num)
  have hL : 1 ≤ L := one_le_weakLp G K hK hn hN hf
  have hLm : L ≤ (G.m : ℝ)*K := weakLp_le_edge_bound G K hK hN hf
  have hq : 0 ≤ (L+s-1)/s := div_nonneg (by linarith only [hL,hs]) hs.le
  let i := ⌈(L+s-1)/s⌉.toNat
  have hsInt : 0 ≤ (⌈(L+s-1)/s⌉ : ℤ) := by exact_mod_cast hq.trans (Int.le_ceil _)
  have hi : (i : ℝ) = (⌈(L+s-1)/s⌉ : ℤ) := by
    change ((⌈(L+s-1)/s⌉.toNat : ℕ) : ℝ) = _
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hsInt]
  have hlo : L+s ≤ 1+(i : ℝ)*s := by
    have h := (div_le_iff₀ hs).mp (show (L+s-1)/s ≤ (i : ℝ) by rw [hi]; exact Int.le_ceil _)
    linarith only [h]
  have hhi : 1+(i : ℝ)*s ≤ L+2*s := by
    have h := Int.ceil_lt_add_one ((L+s-1)/s)
    rw [← hi] at h
    have hp := (lt_div_iff₀ hs).mp (show (i : ℝ)-1 < (L+s-1)/s by linarith only [h])
    nlinarith only [hp]
  have hmult : (K : ℝ)/s + 1 ≤ (budgetMultiplier K : ℝ) := by
    let q : ℚ := K/budgetSpacing K
    have hq₀ : 0 ≤ q := by
      have hs' : (0 : ℚ) < budgetSpacing K := (Rat.cast_pos (K := ℝ)).mp hs
      exact div_nonneg (zero_le_one.trans hK) hs'.le
    have hUp := Int.le_ceil q
    have hSign : 0 ≤ ⌈q⌉ := by exact_mod_cast hq₀.trans hUp
    have h : q+1 ≤ (budgetMultiplier K : ℚ) := by
      rw [budgetMultiplier,Nat.cast_add,Nat.cast_one,← Int.cast_natCast,Int.toNat_of_nonneg hSign]
      exact add_le_add_left hUp _
    have hh := (Rat.cast_le (K := ℝ)).mpr h
    simpa only [q,s,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using hh
  have hm : (i : ℝ) ≤ (budgetMultiplier K : ℝ)*((G.m : ℝ)+1) := by
    have hMul := mul_le_mul_of_nonneg_right hmult (show 0 ≤ (G.m : ℝ)+1 by positivity)
    have hPosK : (0 : ℝ) ≤ K := by exact_mod_cast zero_le_one.trans hK
    have hCap : (G.m : ℝ)*K + 1 + 2*s ≤ ((K:ℝ)/s+1)*((G.m : ℝ)+1)*s + 1 := by
      have hEq : ((K:ℝ)/s+1)*((G.m : ℝ)+1)*s = ((K:ℝ)+s)*((G.m : ℝ)+1) := by field_simp
      rw [hEq]
      have hsK : s ≤ (K : ℝ) := by
        have hs₀ := sigma_upper hK
        have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
        norm_num [s,budgetSpacing] at *
        linarith only [hs₀,hk]
      nlinarith only [hsK,mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) G.m)]
    have hh := hhi.trans ((add_le_add_left hLm _).trans
      ((show (G.m : ℝ)*K+2*s ≤ (G.m : ℝ)*K+1+2*s by linarith).trans hCap))
    have hc : (i : ℝ)*s ≤ ((K : ℝ)/s+1)*((G.m : ℝ)+1)*s := by linarith only [hh]
    exact (le_of_mul_le_mul_right hc hs).trans hMul
  have hm' : i ≤ budgetMultiplier K*(G.m+1) := by exact_mod_cast hm
  refine ⟨i,Nat.lt_succ_of_le hm',?_,?_⟩ <;> simpa only [budgetAt,Rat.cast_add,Rat.cast_one,Rat.cast_mul,Rat.cast_natCast,s] using
    (by first | exact hlo | exact hhi)

lemma box_at_grid_budget (G : Graph) (K : ℚ) (hK : 1 ≤ K) (hN : G.normal K) (hf : G.feasible univ)
    (i : ℕ) (hi : G.weakLp K + (budgetSpacing K : ℝ) ≤ (budgetAt K i : ℝ)) :
    ∃ w : Point G, (∀ e, 0 ≤ w e ∧ w e ≤ 1+2*(searchRadius K G.m : ℝ)) ∧
      ∀ y : Point G, (∀ e, |y e-w e| ≤ (searchRadius K G.m : ℝ)) → G.relaxedRegion K (budgetAt K i) y := by
  apply G.weak_lp_box K hK hN hf (searchRadius_pos hK _).le
  have hk : (0 : ℝ) < K := by exact_mod_cast zero_lt_one.trans_le hK
  have hs := sigma_pos hK
  apply le_trans _ hi
  apply add_le_add_right
  push_cast [searchRadius,budgetSpacing]
  rw [show 3*((sigma K : ℝ)/(12*(K : ℝ)*((G.m : ℝ)+1)))*(G.m : ℝ)*(K : ℝ) =
    ((sigma K : ℝ)/4)*((G.m : ℝ)/((G.m : ℝ)+1)) by field_simp; ring]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))

lemma grid_budget_price (G : Graph) (K : ℚ) (hK : 1 ≤ K) (hL : 1 ≤ G.weakLp K) {B : ℚ}
    (hB : (B : ℝ) ≤ G.weakLp K + 2*(budgetSpacing K : ℝ)) :
    (2-4*(sigma K : ℝ))*(B : ℝ) ≤ (2-(sigma K:ℝ))*G.weakLp K := by
  have hβ : 0 ≤ (2:ℝ)-4*(sigma K:ℝ) := (by norm_num : (0:ℝ) ≤ 1301/1000).trans (rounding_factor_lower hK)
  have hs := sigma_pos hK
  have hp := mul_le_mul_of_nonneg_left hB hβ
  push_cast [budgetSpacing] at hp
  have hσL := mul_le_mul_of_nonneg_left hL hs.le
  calc
    _ ≤ _ := hp
    _ = (2-4*(sigma K : ℝ))*G.weakLp K + (sigma K : ℝ) - 2*(sigma K : ℝ)^2 := by ring
    _ ≤ _ := by nlinarith only [hσL,hs,sq_nonneg (sigma K : ℝ)]

end BoundedWeights
