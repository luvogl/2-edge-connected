module

public import Model
public import Solution.Flow.TightCuts
import Solution.Flow.EnteringArcs
import Solution.Flow.RootedCutRounding
import Solution.Graph.Connectivity
import Solution.Relaxation.IntegralPoints

/-! Project a rooted directed cut rounding to supported undirected edges. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable (G : Graph)

private lemma directed_mono (S : Shore G) {u v : Arc G → ℝ} (h : ∀ a, u a ≤ v a) :
    directedCutValue (fun a => (G.arcEnds a).1) (fun a => (G.arcEnds a).2) u S ≤
      directedCutValue (fun a => (G.arcEnds a).1) (fun a => (G.arcEnds a).2) v S := by
  unfold directedCutValue
  exact sum_le_sum fun a _ => by split <;> simp [h a]

private lemma same_cut_compl (A : Edges G) (S : Shore G) : G.cut A (univ \ S) = G.cut A S := by
  classical
  ext e
  simp only [mem_cut_iff, mem_sdiff, mem_univ, true_and]
  tauto

@[expose] def directedPurchaseProjection (y : Arc G → ℝ) : Edges G := by
  classical
  exact (univ.filter fun a => y a = 1).image Prod.fst

lemma supported_cut_projection (r : V G) (q c : Point G) (hc : ∀ e, 0 ≤ c e) (y : Arc G → ℝ)
    (hy : ∀ a, y a = 0 ∨ y a = 1) (hsupport : ∀ a, q a.1 = 0 → y a = 0)
    (hq : ∀ e, 0 ≤ q e)
    (hycut : ∀ S : Shore G, S.Nonempty → r ∉ S →
      2 ≤ directedCutValue (fun a => (G.arcEnds a).1) (fun a => (G.arcEnds a).2) y S)
    (hycost : (∑ a, c a.1 * y a) ≤ ∑ a : Arc G, c a.1 * q a.1) :
    let H := directedPurchaseProjection G y
    G.feasible H ∧ (∀ e ∈ H, 0 < q e) ∧ (∑ e ∈ H, c e) ≤ 2 * ∑ e, c e * q e := by
  classical
  let T : Arcs G := univ.filter fun a => y a = 1
  let H := directedPurchaseProjection G y
  have hon {a : Arc G} (ha : y a = 1) : a.1 ∈ H :=
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ a,ha⟩)
  have hsup (a : Arc G) : y a ≤ G.incidence H a.1 := by
    rcases hy a with hz | ho
    · simpa only [hz, incidence] using (show (0:ℝ) ≤ if a.1 ∈ H then 1 else 0 from by
        split <;> norm_num)
    · simp [incidence, ho, hon ho]
  have hproper (S : Shore G) (hne : S.Nonempty) (hr : r ∉ S) : 2 ≤ (G.cut H S).card := by
    have h := (hycut S hne hr).trans (directed_mono G S hsup)
    rw [directedCutValue_of_edge_caps G, cut_incidence_sum G, univ_inter] at h
    exact_mod_cast h
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    by_cases hr : r ∈ S
    · rw [← same_cut_compl G H S]
      apply hproper
      · exact sdiff_nonempty.mpr (fun hn => hS.2 (Subset.antisymm (subset_univ S) hn))
      · simp [hr]
    · exact hproper S hS.1 hr
  · intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    have hone := (mem_filter.mp ha).2
    apply lt_of_le_of_ne (hq a.1)
    intro hzero
    exact zero_ne_one ((hsupport a hzero.symm).symm.trans hone)
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hycost
    simp only [Fintype.sum_bool] at hycost
    have hcostR : (∑ e, (c e * q e + c e * q e)) = 2 * ∑ e, c e * q e := by
      simp only [← two_mul, mul_sum]
    rw [hcostR] at hycost
    apply le_trans _ hycost
    have hsum : (∑ e ∈ H, c e) = ∑ e, if e ∈ H then c e else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    rw [hsum]
    apply sum_le_sum
    intro e _
    have hn (b : Bool) : 0 ≤ y (e,b) := by rcases hy (e,b) with h | h <;> simp [h]
    by_cases he : e ∈ H
    · obtain ⟨⟨e',b⟩,ha,heq⟩ := mem_image.mp he
      change e' = e at heq
      subst e'
      have hb := (mem_filter.mp ha).2
      simp only [ite_eq_left he]
      have ho : 1 ≤ y (e,true) + y (e,false) := by cases b <;> linarith [hn false,hn true]
      simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left ho (hc e)
    · simp only [ite_eq_right he]
      exact add_nonneg (mul_nonneg (hc e) (hn true)) (mul_nonneg (hc e) (hn false))

/-- A box-feasible cut point of capacity at least two rounds at twice its weighted price. -/
theorem exists_supported_cut_augmentation (r : V G) (q c : Point G)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (hc : ∀ e, 0 ≤ c e)
    (hcut : ∀ S, G.proper S → 2 ≤ ∑ e ∈ G.cut univ S, q e) :
    ∃ H : Edges G, G.feasible H ∧ (∀ e ∈ H, 0 < q e) ∧
      (∑ e ∈ H, c e) ≤ 2 * ∑ e, c e * q e := by
  classical
  obtain ⟨y, hy, hsupport, hycut, hycost⟩ := integral_rooted_cut_point
    (fun a => (G.arcEnds a).1) (fun a => (G.arcEnds a).2) r 2
    (fun a => q a.1) (fun a => c a.1) (fun a => hq a.1) (by
      intro S hS hr
      rw [directedCutValue_of_edge_caps G]
      exact hcut S ⟨hS,fun he => hr (he.symm ▸ mem_univ r)⟩)
  exact ⟨directedPurchaseProjection G y,supported_cut_projection G r q c hc y hy hsupport (fun e => (hq e).1) hycut hycost⟩

end BoundedWeights
