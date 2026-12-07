module

public import Model
import Solution.Graph.Connectivity
import Solution.Graph.DegreeAccounting
import Solution.Normalization.Optimum
import Solution.Relaxation.Benchmarks
import Solution.Relaxation.IntegralPoints
import Solution.Relaxation.RationalGuides
import Solution.Rounding.Decision

/-! Extend the rounding bound to real points and compare the LP benchmarks. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph

private lemma no_proper_shore (G : Graph) (hn : G.n < 2) (S : Shore G) : ¬ G.proper S := by
  rintro ⟨⟨v,hv⟩,hne⟩
  apply hne
  apply eq_univ_of_forall
  intro u
  have huv : u = v := Fin.ext (by have := u.isLt; have := v.isLt; omega)
  exact huv.symm ▸ hv

private lemma opt_zero_small_graph (G : Graph) (hn : G.n < 2) : G.opt ≤ 0 := by
  have h : G.feasible ∅ := fun S hS => (no_proper_shore G hn S hS).elim
  simpa [Graph.price] using opt_le_price G h

theorem opt_le_cut_thin (G : Graph) (K : ℚ) (hK : 1 ≤ K) (hN : G.normal K) (hf : G.feasible univ)
    (x : Point G) (hx : G.cutFeasible x) (ht : G.thinFeasible K x) :
    G.opt ≤ (2-4*sigma K)*G.z x := by
  have hβ : 0 < (2:ℝ)-4*(sigma K:ℝ) := (by norm_num : (0:ℝ) < 1301/1000).trans_le (rounding_factor_lower hK)
  by_cases hn : 2 ≤ G.n
  · by_contra! hbad
    let β : ℝ := 2-4*sigma K
    let ε := (G.opt-β*G.z x)/(2*β)
    have hε : 0 < ε := div_pos (sub_pos.mpr hbad) (by positivity)
    obtain ⟨g,hg,hthin,hprice⟩ := exists_rational_guide_above G K x hx ht hε
    rcases exists_rounding_decision G K g ⟨hK,hn,hN,hf,hg⟩ with bad | good
    · obtain ⟨T,r,U,hT,hU,hbad⟩ := bad
      exact hbad (hthin T hT r U hU)
    · obtain ⟨H,hH,hcost⟩ := good
      have hopt : G.opt ≤ (G.price H : ℝ) := by
        simpa only [price_union_free] using opt_le_price G hH.2
      have hguide := mul_le_mul_of_nonneg_left hprice hβ.le
      have hgap : ε*(2*β) = G.opt-β*G.z x := div_mul_cancel₀ _ (by positivity)
      change β*G.z x < G.opt at hbad
      change β*G.z (realPoint g) ≤ β*(G.z x+ε) at hguide
      change (G.price H : ℝ) ≤ β*G.z (realPoint g) at hcost
      linarith only [hguide,hcost,hopt,hgap,hbad]
  · have hz : 0 ≤ G.z x := by
      change 0 ≤ ∑ e ∈ G.links, (G.c e : ℝ) * x e
      exact sum_nonneg fun e he => mul_nonneg (by exact_mod_cast G.nonneg e) (cut_box G hx he).1
    exact (opt_zero_small_graph G (lt_of_not_ge hn)).trans (mul_nonneg hβ.le hz)

theorem opt_le_weak_lp (G : Graph) (K : ℚ) (hK : 1 ≤ K) (hN : G.normal K) (hf : G.feasible univ) :
    G.opt ≤ (2-4*sigma K)*G.weakLp K := by
  obtain ⟨x,hx,ht,hz⟩ := exists_weak_lp_point G K hK hf
  rw [hz]
  exact opt_le_cut_thin G K hK hN hf x hx ht

theorem exists_purchase_le_weak_lp (G : Graph) (K : ℚ) (hK : 1 ≤ K) (hN : G.normal K) (hf : G.feasible univ) :
    ∃ A, G.purchase A ∧ (G.price A : ℝ) ≤ (2-sigma K)*G.weakLp K ∧ G.weakLp K ≤ G.lp K := by
  obtain ⟨A,hA,hopt⟩ := opt_purchase_attained G hf
  obtain ⟨x,hx,_,hz⟩ := exists_weak_lp_point G K hK hf
  have hweak : 0 ≤ G.weakLp K := by
    rw [hz]
    change 0 ≤ ∑ e ∈ G.links, (G.c e : ℝ) * x e
    exact sum_nonneg fun e he => mul_nonneg (by exact_mod_cast G.nonneg e) (cut_box G hx he).1
  refine ⟨A,hA,?_,weak_lp_le_lp G K hK hf⟩
  rw [hopt]
  exact (opt_le_weak_lp G K hK hN hf).trans
    (mul_le_mul_of_nonneg_right (by linarith [sigma_pos hK]) hweak)

end BoundedWeights
