module

public import Model
import Solution.Graph.DegreeAccounting
import Solution.Packing.Discounts
import Solution.Packing.Existence
import Solution.Packing.Margin
import Solution.Paths.Selection
import Solution.Rounding.RelativeGreedy

/-! The two rounding regimes give a purchase or a violated thin row. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph

lemma sigma_pos {K : ℚ} (hK : 1 ≤ K) : 0 < (sigma K : ℝ) := by
  have hk : 0 < (K:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hK)
  norm_num [sigma]
  positivity

lemma sigma_upper {K : ℚ} (hK : 1 ≤ K) : (sigma K : ℝ) ≤ 1/10^17 := by
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  norm_num [sigma]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hk)

lemma rounding_factor_lower {K : ℚ} (hK : 1 ≤ K) : (1301/1000:ℝ) ≤ 2-4*(sigma K:ℝ) := by
  linarith [sigma_upper hK]

private lemma exists_large_regime_decision (G : Graph) (K : ℚ) (g : Guide G) (hx : G.context K (realPoint g))
    (hlarge : (gamma K : ℝ) ≤ G.slack (realPoint g)/G.z (realPoint g) ∨ (gamma K : ℝ) ≤ G.delta (realPoint g)) :
    (∃ T r U, G.treeFor T ∧ G.reference T r U ∧ ¬ G.thinRow K (realPoint g) T U) ∨
      ∃ H, G.purchase H ∧ (G.price H : ℝ) ≤ (2-4*sigma K)*G.z (realPoint g) := by
  classical
  let x := realPoint g
  let r : V G := ⟨0,by have := hx.2.1; omega⟩
  obtain ⟨w,hw,_⟩ := exists_arborescence_packing G g r hx.2.2.2.2
  let c (e : E G) : ℝ := if (gamma K : ℝ) ≤ G.slack x/G.z x then G.c e-1 else G.c e*(1-x e)
  let candidates (D : Pair G) := ∃ Q, G.minimumTree D Q c
  let Q (D : Pair G) : Edges G := if h : candidates D then h.choose else ∅
  have hmin (d : Pair G × ℚ) (hd : d ∈ w) : G.minimumTree d.1 (Q d.1) c := by
    have h : candidates d.1 := exists_minimum_connecting_tree G (hw.2.1 d hd) hx.2.2.1.1 c
    simpa only [Q,dite_eq_left h] using h.choose_spec
  rcases packing_margin G K x hx r w hw Q hlarge hmin with hthin | hbuy
  · obtain ⟨d,hd,U,W,n,hU,hRun,hbad⟩ := hthin
    have hQ := (hmin d hd).1
    have hRef := ((relative_greedy G K x hx r d.1 (Q d.1) U (hw.2.1 d hd) hQ hU).2 n (.inl W) hRun).2.1
    exact Or.inl ⟨G.free ∪ Q d.1,r,W,⟨hQ.2.2,subset_union_left⟩,hRef,hbad⟩
  · obtain ⟨H,_,hfeas,d,hd,hprice⟩ := hbuy
    exact Or.inr ⟨Q d.1 ∪ H d.1,hfeas d hd,hprice⟩

theorem exists_rounding_decision (G : Graph) (K : ℚ) (g : Guide G) (hx : G.context K (realPoint g)) :
    (∃ T r U, G.treeFor T ∧ G.reference T r U ∧ ¬ G.thinRow K (realPoint g) T U) ∨
      ∃ H, G.purchase H ∧ (G.price H : ℝ) ≤ (2-4*sigma K)*G.z (realPoint g) := by
  by_cases h : (gamma K : ℝ) ≤ G.slack (realPoint g)/G.z (realPoint g) ∨ (gamma K : ℝ) ≤ G.delta (realPoint g)
  · exact exists_large_regime_decision G K g hx h
  · push Not at h
    obtain ⟨H,hH,hprice⟩ := exists_small_regime_purchase G K g hx h.1 h.2
    have hz : 0 ≤ G.z (realPoint g) := by
      obtain ⟨_,_,_,_,_,_,hm,hz,_,_,_⟩ := degree_accounting G K (realPoint g) hx
      exact (Nat.cast_nonneg G.k).trans (hm.trans hz)
    exact Or.inr ⟨H,hH,hprice.le.trans (mul_le_mul_of_nonneg_right (rounding_factor_lower hx.1) hz)⟩

theorem exists_correct_rounding_reply (G : Graph) (K : ℚ) (hK : 1 ≤ K) (hn : 2 ≤ G.n)
    (hN : G.normal K) (hf : G.feasible univ) (g : Guide G) (B : ℚ) :
    ∃ a : Reply G, a.correct G K (realPoint g) B := by
  classical
  let x := realPoint g
  by_cases hb : (B : ℝ) < G.z x
  · exact ⟨.budget,hb⟩
  by_cases hc : G.cutFeasible x
  · rcases exists_rounding_decision G K g ⟨hK,hn,hN,hf,hc⟩ with hthin | hbuy
    · obtain ⟨T,r,U,hT,hU,hbad⟩ := hthin
      exact ⟨.thin T r U,hT,hU,hbad⟩
    · obtain ⟨H,hH,hprice⟩ := hbuy
      have hnonneg : (0:ℝ) ≤ 2-4*(sigma K:ℝ) := (by norm_num : (0:ℝ) ≤ 1301/1000).trans (rounding_factor_lower hK)
      exact ⟨.buy H,hH,hprice.trans (mul_le_mul_of_nonneg_left (le_of_not_gt hb) hnonneg)⟩
  · unfold cutFeasible at hc
    push Not at hc
    obtain ⟨row,hrow,hbad⟩ := hc
    exact ⟨.base row,hrow,hbad⟩

end BoundedWeights
