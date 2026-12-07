module

public import Model
import Solution.Graph.Connectivity
import Solution.Graph.DegreeAccounting
import Solution.Surplus.TreeBackups

/-! Bound the unit-price contribution to the coupled LP. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Graph

private lemma positive_links {G : Graph} (hm : G.minCost = 1) :
    G.links = univ := by
  ext e
  simp only [mem_links_iff,mem_univ,iff_true]
  have hp : 1 ≤ G.c e := hm ▸ minCost_le G e
  exact (zero_lt_one.trans_le hp).ne'

lemma vertex_lower_bound (G : Graph) (hn : 2 ≤ G.n) (hm : G.minCost = 1)
    (x : Point G) (hx : G.cutFeasible x) : (G.n : ℝ) ≤ G.z x-G.surplus.spend x univ := by
  classical
  let A := (univ : Edges G).filter fun e => (G.ends e).1 ≠ (G.ends e).2
  have hlinks := positive_links hm
  have hfree : G.free = ∅ := by
    ext e
    have h := mem_links_iff G e
    rw [hlinks] at h
    simp [mem_free_iff, (h.mp (mem_univ _))]
  have hcut (S : Shore G) : G.cut A S = G.cut G.links S := by
    ext e
    simp only [hlinks, mem_cut_iff, A, mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨fun he => h (by rw [he]),h⟩⟩
  have hlocal (v : V G) : (2 : ℝ) ≤ ∑ e ∈ G.cut A {v}, x e := by
    rw [hcut]
    have hS : G.proper {v} := ⟨singleton_nonempty v, by
      intro he
      have hcard := congrArg Finset.card he
      simp only [card_singleton,card_univ,Fintype.card_fin] at hcard
      omega⟩
    have h := (cutFeasible_iff_capacity G x).mp hx |>.2 {v} hS
    have he : G.cut ∅ {v} = ∅ := by simp [cut]
    simpa only [hfree,he,card_empty,Nat.cast_zero,zero_add] using h
  have hsum : (2:ℝ)*G.n ≤ ∑ v : V G, ∑ e ∈ G.cut A {v}, x e := by
    calc
      _ = ∑ _v : V G, (2 : ℝ) := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun v _ => hlocal v
  rw [sum_singleton_cut G A x (fun e he => (mem_filter.mp he).2)] at hsum
  have hpos (e : E G) : 0 ≤ x e := (cut_box G hx (hlinks.symm ▸ mem_univ e)).1
  have hle : ∑ e ∈ A, x e ≤ ∑ e : E G, x e := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => hpos e
  have he : G.z x = (∑ e : E G, x e) + G.surplus.spend x univ := by
    simp only [z,hlinks,spend]
    change (∑ e : E G, (G.c e : ℝ)*x e) = (∑ e : E G, x e) + ∑ e : E G, (G.surplus.c e : ℝ)*x e
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    have hc := congrArg (fun q : ℚ => (q : ℝ)) (cost_eq_one_add_surplus G hm e)
    push_cast at hc
    rw [hc]
    ring
  linarith only [hsum,hle,he]

end BoundedWeights
