module

public import Solution.Ascending.FinalRepair
public import Solution.Ascending.PurchaseBudget
import Solution.Ascending.BandAccounting
import Solution.Parameters
import Mathlib.Tactic

/-! Finish a successful purchase history by repairing its one-edge cuts. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS
open Graph

theorem complete_purchase : ∃ M : Machine, ∀ (G : Graph) (g d : Guide G) (p : Grid) (t : Trace G),
    let a : Climb G := ⟨d,p,realPoint g⟩
    a.valid → a.plan t → a.history t p.count →
    a.resetCost t p.count ≤ G.dot d a.x / 10^58 →
    let B := t.bought p.count
    let R := a.reserve p.count B
    ∃ H, M.runs (frameWord (graphWord G) (frameWord (guideWord d) (frameWord (setWord B) (setWord R)))) (setWord H) ∧
      G.integral H ∧ (G.cost d H : ℝ) ≤
        2*G.gridWeight d p - (beta : ℝ)/3*G.largeWeight d p +
          G.dot d a.x/10^58 + 10^33*G.excessD d p a.x/(rho : ℝ) := by
  obtain ⟨M,hM⟩ := Graph.reserve_repair
  refine ⟨M,fun G g d p t ha hPlan hHist hReset => ?_⟩
  let a : Climb G := ⟨d,p,realPoint g⟩
  let B := t.bought p.count
  let R := a.reserve p.count B
  have hn : 0 < G.n := by have := ha.1.1; omega
  have hd (e : E G) : 0 ≤ d e := by
    by_cases h : e ∈ G.free
    · rw [show d e = 0 from ha.2.1.1 e h]
    · exact (G.nonneg e).trans (ha.2.1.2 e (mem_sdiff.mpr ⟨mem_univ _,h⟩)).1
  have hg (e : E G) : 0 ≤ g e := Rat.cast_nonneg.mp ((ha.1.2.2.2.1.1.1 e).1)
  obtain ⟨hFree,hDis,hConn,hCut⟩ := a.final_coverage ha hPlan hHist
  have hCover (S : Shore G) (f : E G) (hf : G.cut B S = {f}) : rho ≤ ∑ e ∈ G.cut R S, g e := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_sum]
    exact hCut S f hf
  obtain ⟨H,hRun,hH,hSub,hCost⟩ := hM G d g B R hn hd hg hConn hDis hCover
  refine ⟨H,hRun,⟨hH,hFree.trans hSub⟩,?_⟩
  have hPrice := Rat.cast_le (K := ℝ).mpr hCost
  simp only [Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_sum,Rat.cast_ofNat] at hPrice
  have hReserve := a.reserve_price_bound ha B
  have hρ := Rat.cast_pos (K := ℝ).mpr rho_pos
  have hR : 2*(∑ e ∈ R,(d e : ℝ)*(g e : ℝ))/(rho : ℝ) ≤ 2*G.excessD d p a.x/(rho : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hReserve (by norm_num)) hρ.le
  have hNon : 0 ≤ G.excessD d p a.x := by
    apply sum_nonneg
    intro i _
    exact mul_nonneg (Rat.cast_nonneg.mpr (p.top_pos ha.2.2.1.1 i).le)
      (G.bandExcess_nonneg ha.1.2.2.2.1.1 i)
  have hs : (3*10^32)*G.excessD d p a.x/(rho : ℝ) + 2*G.excessD d p a.x/(rho : ℝ) ≤
      10^33*G.excessD d p a.x/(rho : ℝ) := by
    rw [← add_div,← add_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hNon) hρ.le
  have hBought := a.bought_price_bound ha hPlan hHist
  change (G.cost d H : ℝ) ≤ (G.cost d B : ℝ) +
    2*(∑ e ∈ R,(d e : ℝ)*(g e : ℝ))/(rho : ℝ) at hPrice
  change (G.cost d B : ℝ) ≤ _ at hBought
  linarith only [hPrice,hBought,hR,hs,hReset]

end WeightedECSS
