module

public import Solution.Ascending.NearMSTContext
import Solution.Optimization.SpanningTree
import Solution.Ascending.Hierarchy
import Mathlib.Tactic

/-! The grid hierarchy is the same after rounding prices upwards.
Its weighted rank drops give the spanning-tree price at the upper prices. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

theorem rest_antitone_of_valid (ha : a.valid) : Antitone a.rest := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k _ ih => exact (a.rest_succ_subset ha k).trans ih

theorem mem_rest_of_band (ha : a.valid) {i j : ℕ} {e : E G} (he : e ∈ a.now j) :
    e ∈ a.rest i ↔ i ≤ j := by
  rw [a.band_eq_rest_diff] at he
  exact ⟨fun h => le_of_not_gt fun hj => (mem_sdiff.mp he).2 (a.rest_antitone_of_valid ha hj h),
    fun h => a.rest_antitone_of_valid ha h (mem_sdiff.mp he).1⟩

theorem upper_price_dominates (ha : a.valid) (e : E G) : a.d e ≤ G.upper a.d a.p e := by
  by_cases hf : e ∈ G.free
  · rw [ha.2.1.1 e hf,G.upper_eq_zero_of_free ha.2.2.1.1 ha.2.1 hf]
  · obtain ⟨j,hj,h⟩ := ha.2.2.1.2.2.2.2.2 e (mem_sdiff.mpr ⟨mem_univ _,hf⟩)
    rw [G.upper_eq_top ha.2.2.1.1 hj h]
    exact (mem_filter.mp h).2.2

theorem upper_pending (ha : a.valid) (i : ℕ) :
    (univ : Edges G).filter (fun e => a.p.top i/qGrid < G.upper a.d a.p e) = a.rest i := by
  ext e
  by_cases hf : e ∈ G.free
  · have hn : e ∉ a.rest i := by
      intro he
      have h := (mem_filter.mp he).2
      rw [ha.2.1.1 e hf] at h
      exact (not_lt_of_ge (div_nonneg (a.p.top_pos ha.2.2.1.1 i).le
        (zero_lt_one.trans qGrid_gt_one).le)) h
    rw [mem_filter,G.upper_eq_zero_of_free ha.2.2.1.1 ha.2.1 hf]
    simp only [mem_univ,true_and,hn,iff_false]
    exact not_lt_of_ge (div_nonneg (a.p.top_pos ha.2.2.1.1 i).le (zero_lt_one.trans qGrid_gt_one).le)
  · obtain ⟨j,hj,h⟩ := ha.2.2.1.2.2.2.2.2 e (mem_sdiff.mpr ⟨mem_univ _,hf⟩)
    rw [mem_filter,G.upper_eq_top ha.2.2.1.1 hj h,a.mem_rest_of_band ha h]
    simp only [mem_univ,true_and]
    constructor
    · intro he
      by_contra hn
      have hj' : j+1 ≤ i := Nat.succ_le_of_lt (lt_of_not_ge hn)
      have hMono := (a.p.top_strictMono ha.2.2.1.1).monotone hj'
      rw [a.p.top_succ] at hMono
      exact he.not_ge ((le_div_iff₀ (zero_lt_one.trans qGrid_gt_one)).mpr hMono)
    · intro h
      exact (div_lt_self (a.p.top_pos ha.2.2.1.1 i) qGrid_gt_one).trans_le
        ((a.p.top_strictMono ha.2.2.1.1).monotone h)

theorem upper_threshold (ha : a.valid) (i : ℕ) :
    (univ : Edges G).filter (fun e => G.upper a.d a.p e ≤ a.p.top i) = univ \ a.rest (i+1) := by
  have h := a.upper_pending ha (i+1)
  rw [a.p.top_succ,mul_div_cancel_right₀ _ (zero_lt_one.trans qGrid_gt_one).ne'] at h
  rw [← h]
  ext e
  simp [not_lt]

theorem upper_mst (ha : a.valid) : G.mst (G.upper a.d a.p) = G.gridWeight a.d a.p := by
  let d := G.upper a.d a.p
  let p := a.p
  let w (e : E G) := (d e : ℝ)
  have hd (e : E G) : 0 ≤ w e := Rat.cast_nonneg.mpr ((G.upper_spaced ha.2.1 ha.2.2.1).1 e).1
  have hn : 0 < G.n := by have := ha.1.1; omega
  obtain ⟨T,_,hT,hMin,hRank⟩ := G.exists_minimum_price_tree univ w hd hn
    (G.joined_univ_of_boxed ha.1.2.2.2.1.1)
  rw [G.mst_eq_of_minimum hT (fun S hS => hMin S (subset_univ _) hS)]
  have hObj : G.mass w T = G.dot d (G.incidence T) := by
    simp only [dot,incidence,mul_ite,mul_one,mul_zero,← sum_filter]
    rw [show (univ : Edges G).filter (· ∈ T) = T by ext e; simp]
    rfl
  rw [hObj,G.dot_upper_eq_bands a.d a.p (G.incidence T),gridWeight]
  apply sum_congr rfl
  intro i _
  congr 1
  have hCount (j : ℕ) : (T ∩ a.rest j).card = (a.parts j).card - 1 := by
    have h := hRank ((p.top j/qGrid : ℚ) : ℝ)
    have hCut : ∀ e : E G, ((p.top j/qGrid : ℚ) : ℝ) < w e ↔ e ∈ a.rest j := by
      intro e
      rw [← a.upper_pending ha j]
      simp only [w,d,p,Rat.cast_lt,mem_filter,mem_univ,true_and]
    have hA : T.filter (fun e => ((p.top j/qGrid : ℚ) : ℝ) < w e) = T ∩ a.rest j := by
      ext e
      simp only [mem_filter,mem_inter,hCut]
    have hB : (univ : Edges G).filter (fun e => w e ≤ ((p.top j/qGrid : ℚ) : ℝ)) = univ \ a.rest j := by
      ext e
      simp only [mem_filter,mem_univ,true_and,mem_sdiff,← not_lt,hCut]
    rw [hA,hB] at h
    exact h
  have hSub : T ∩ a.rest (i+1) ⊆ T ∩ a.rest i :=
    inter_subset_inter Subset.rfl (a.rest_succ_subset ha i)
  have hBand : (T ∩ a.rest i) \ (T ∩ a.rest (i+1)) = T ∩ a.now i := by
    rw [a.band_eq_rest_diff]
    ext e
    simp only [mem_sdiff,mem_inter]
    tauto
  have hCard := card_sdiff_of_subset hSub
  rw [hBand,hCount i,hCount (i+1)] at hCard
  have hPos : 0 < (a.parts (i+1)).card := card_pos.mpr
    ⟨G.component (univ \ a.rest (i+1)) ⟨0,hn⟩,(G.mem_components_iff _ _).mpr ⟨⟨0,hn⟩,rfl⟩⟩
  have h : (T ∩ a.now i).card = (a.parts i).card - (a.parts (i+1)).card := by omega
  change G.mass (G.incidence T) (a.now i) = _
  unfold mass incidence
  rw [← sum_filter]
  have he : (a.now i).filter (· ∈ T) = T ∩ a.now i := by ext e; simp [and_comm]
  rw [he,sum_const,nsmul_eq_mul,mul_one,h]
  rfl

end WeightedECSS.Graph.Climb
