module

public import Model
import Solution.Graph.Connectivity

/-! Feasibility and surplus cost of the tree-plus-backups candidate. -/

public section
noncomputable section
open scoped BigOperators
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable (G : Graph)

theorem minCost_le (e : E G) : G.minCost ≤ G.c e := by
  classical
  have hn : (univ : Edges G).Nonempty := ⟨e, mem_univ e⟩
  rw [minCost, dite_eq_left hn]
  exact min'_le _ _ (mem_image_of_mem _ (mem_univ e))

theorem cost_eq_one_add_surplus (hm : G.minCost = 1) (e : E G) :
    G.c e = 1 + G.surplus.c e := by
  have h := minCost_le G e
  simp only [surplus, hm, max_eq_right (sub_nonneg.mpr (hm ▸ h))]
  ring

private theorem price_le_card_add_surplus {H B : Edges G} (hm : G.minCost = 1)
    (hH : H ⊆ G.surplus.free ∪ B) : G.price H ≤ (H.card : ℚ) + G.surplus.price B := by
  have hz {e : E G} (he : e ∈ H) (hb : e ∉ B) : G.surplus.c e = 0 := by
    have hf : e ∈ G.surplus.free := (mem_union.mp (hH he)).resolve_right hb
    exact ((mem_filter (p := fun i : E G.surplus => G.surplus.c i = 0)).mp hf).2
  have hprice : G.price H = (H.card : ℚ) + G.surplus.price H := by
    let s : E G → ℚ := fun e => G.surplus.c e
    change (∑ e ∈ H, G.c e) = (H.card : ℚ) + ∑ e ∈ H, s e
    calc
      _ = ∑ e ∈ H, (1 + s e) := sum_congr rfl (fun e _ => cost_eq_one_add_surplus G hm e)
      _ = _ := by rw [sum_add_distrib]; simp
  have hrestrict : G.surplus.price (H ∩ B) = G.surplus.price H := by
    apply sum_subset inter_subset_left
    intro e he hnot
    exact hz he (fun hb => hnot (mem_inter.mpr ⟨he, hb⟩))
  have hsurplus : G.surplus.price H ≤ G.surplus.price B := by
    rw [← hrestrict]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun e _ _ => G.surplus.nonneg e)
  rw [hprice]
  linarith

/-- lem:cand1. The baseline cost has been scaled to one. -/
theorem tree_plus_backups (G : Graph) (hn : 2 ≤ G.n) (hm : G.minCost = 1)
    (B T : Edges G) (a : E G → E G) (ht : G.backups B T a) :
    let H := T ∪ T.image a
    G.feasible H ∧ G.price H ≤ 2*((G.n:ℚ)-1) + G.surplus.price B := by
  obtain ⟨htree, hT, _, ha⟩ := ht
  dsimp only
  refine ⟨feasible_of_route_cover G htree (fun f hf => ⟨a f, mem_image_of_mem _ hf,
    (mem_sdiff.mp (ha f hf).1).2, (ha f hf).2⟩), ?_⟩
  have hs : T ∪ T.image a ⊆ G.surplus.free ∪ B := by
    intro e he
    rcases mem_union.mp he with he | he
    · exact hT he
    · obtain ⟨f, hf, rfl⟩ := mem_image.mp he
      exact (mem_sdiff.mp (ha f hf).1).1
  have hcard := (card_union_le T (T.image a)).trans (Nat.add_le_add_left card_image_le T.card)
  have htc := tree_card G htree (by omega)
  have htc' : (T.card : ℚ) + 1 = G.n := by
    exact_mod_cast (show T.card + 1 = G.n by omega)
  have hcard' : ((T ∪ T.image a).card : ℚ) ≤ 2 * ((G.n : ℚ) - 1) := by
    have hcast : ((T ∪ T.image a).card : ℚ) ≤ (T.card : ℚ) + T.card := by exact_mod_cast hcard
    linarith
  exact (price_le_card_add_surplus G hm hs).trans (add_le_add_left hcard' _)

end BoundedWeights
