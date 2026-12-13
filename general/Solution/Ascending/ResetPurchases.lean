module

public import Solution.Ascending.ResetAverage
public import Solution.Ascending.ResetLeaves
import Solution.Ascending.SmallDeferralBudget
import Mathlib.Tactic

/-! Each reset buys at most one stored list per earlier band for each leaf.
The geometric upper prices bound the total over all earlier bands. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

private theorem stored_card {t : Trace G} {j : ℕ} (h : a.bandStep t j)
    {C : Shore G} (hC : C ∈ a.parts (j+1)) : (t.stored j C).card ≤ 4*largeL := by
  have hr := h.2.2.2.2 C hC
  split at hr
  · simp [hr.1]
  · split at hr
    · simp [hr.2.2]
    · have hp := hr.2.2.2
      split at hp
      · simp [hp.2.1]
      · exact hp.2.2.2.1

private theorem past_top_sum (ha : a.valid) (i : ℕ) :
    ∑ j ∈ range i, (a.p.top j : ℝ) ≤ a.p.top i / ((qGrid : ℝ)-1) := by
  have hq : (1 : ℝ) < qGrid := by exact_mod_cast qGrid_gt_one
  have hpos : (0 : ℝ) ≤ a.p.top 0 := by exact_mod_cast (a.p.top_pos ha.2.2.1.1 0).le
  have hs (i : ℕ) : (∑ j ∈ range i, (a.p.top j : ℝ)) * ((qGrid : ℝ)-1) = a.p.top i - a.p.top 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ,add_mul,ih,a.p.top_succ,Rat.cast_mul]
      ring
  exact (le_div_iff₀ (sub_pos.mpr hq)).mpr (by rw [hs]; linarith only [hpos])

private theorem chosen_card_le {W : Finset (Shore G)} {K : Shore G} (hsub : K ⊆ W.biUnion id)
    (hk : ∀ B ∈ W, (B ∩ K).card = 1) : K.card ≤ W.card := by
  have hb : K ⊆ W.biUnion (fun B => B ∩ K) := by
    intro u hu
    obtain ⟨B,hB,huB⟩ := mem_biUnion.mp (hsub hu)
    exact mem_biUnion.mpr ⟨B,hB,mem_inter.mpr ⟨huB,hu⟩⟩
  calc
    K.card ≤ (W.biUnion (fun B => B ∩ K)).card := card_le_card hb
    _ ≤ ∑ B ∈ W, (B ∩ K).card := card_biUnion_le
    _ = ∑ _ ∈ W, 1 := sum_congr rfl hk
    _ = W.card := by simp

private theorem chosen_parts_card_le (i : ℕ) (K : Shore G) :
    ((a.parts i).filter (fun C => (C ∩ K).Nonempty)).card ≤ K.card := by
  let W := (a.parts i).filter (fun C => (C ∩ K).Nonempty)
  have hsub : W.biUnion (fun C => C ∩ K) ⊆ K := by
    intro u hu
    obtain ⟨_,_,hu⟩ := mem_biUnion.mp hu
    exact (mem_inter.mp hu).2
  have hdis : (↑W : Set (Shore G)).PairwiseDisjoint (fun C => C ∩ K) := by
    intro C hC D hD hne
    exact (G.components_disjoint _ C (mem_filter.mp hC).1 D (mem_filter.mp hD).1 hne).mono
      inter_subset_left inter_subset_left
  calc
    W.card = ∑ _ ∈ W, 1 := by simp
    _ ≤ ∑ C ∈ W, (C ∩ K).card := sum_le_sum fun C hC => card_pos.mpr (mem_filter.mp hC).2
    _ = (W.biUnion (fun C => C ∩ K)).card := (card_biUnion hdis).symm
    _ ≤ K.card := card_le_card hsub

theorem reset_purchase_bound {t : Trace G} {i : ℕ} (ha : a.valid) (hi : i ≤ a.p.count)
    (h : a.history t i) (hr : a.resetRule t i) :
    (G.cost a.d (t.entry i \ t.bought i) : ℝ) ≤
      12*(largeL : ℝ) * a.p.top i * G.mass a.x (a.rest i) / ((qGrid : ℝ)-1) := by
  let price := realPoint a.d
  have hmass (D : Edges G) : (G.cost a.d D : ℝ) = G.mass price D := by
    simp only [cost,Rat.cast_sum,mass,price,realPoint]
  have hd (e : E G) : 0 ≤ price e := by
    change (0 : ℝ) ≤ a.d e
    by_cases h : e ∈ G.free
    · simp [ha.2.1.1 e h]
    · exact_mod_cast (G.nonneg e).trans ((ha.2.1.2 e (mem_sdiff.mpr ⟨mem_univ _,h⟩)).1)
  have hq : (0 : ℝ) ≤ qGrid - 1 := (sub_pos.mpr (by exact_mod_cast qGrid_gt_one : (1 : ℝ) < qGrid)).le
  have htop : (0 : ℝ) ≤ a.p.top i := by exact_mod_cast (a.p.top_pos ha.2.2.1.1 i).le
  have hfrac : 0 ≤ G.mass a.x (a.rest i) := G.mass_nonneg (fun e => (ha.1.2.2.2.1.1.1 e).1) _
  have hcost0 : (0 : ℝ) ≤ 12*(largeL : ℝ) * a.p.top i * G.mass a.x (a.rest i) / ((qGrid : ℝ)-1) :=
    div_nonneg (mul_nonneg (mul_nonneg (by positivity) htop) hfrac) hq
  cases i with
  | zero => simpa [a.entry_zero hr,cost] using hcost0
  | succ i =>
    unfold resetRule at hr
    split at hr
    · obtain ⟨chosen,hcover,hchosen,hentry⟩ := hr
      let Select (j : ℕ) := (a.parts (j+1)).filter (fun C => (C ∩ chosen).Nonempty)
      let lists (j : ℕ) := (Select j).biUnion (t.stored j)
      have hsub : t.entry (i+1) \ t.bought (i+1) ⊆ (range (i+1)).biUnion lists := by
        rw [hentry]
        intro e he
        obtain ⟨he,hno⟩ := mem_sdiff.mp he
        exact (mem_union.mp he).resolve_left hno
      have hd' (j : ℕ) (hj : j < i+1) : G.mass price (lists j) ≤
          ((chosen.card : ℝ)* (4*(largeL : ℝ))) * a.p.top j := by
        have hs := (h.2.2.2 j hj).2.2.2.2
        have hcap (C : Shore G) (hC : C ∈ Select j) : G.mass price (t.stored j C) ≤
            (4*(largeL : ℝ)) * a.p.top j := by
          have hC' : C ∈ a.parts (j+1) := (mem_filter.mp hC).1
          have htop' : (0 : ℝ) ≤ a.p.top j := by exact_mod_cast (a.p.top_pos ha.2.2.1.1 j).le
          calc
            _ ≤ ∑ e ∈ t.stored j C, (a.p.top j : ℝ) := by
              apply sum_le_sum
              intro e he
              have hnow : e ∈ a.now j := (mem_filter.mp (mem_filter.mp (a.stored_external hs hC' he)).1).1
              change (a.d e : ℝ) ≤ a.p.top j
              exact_mod_cast (mem_filter.mp hnow).2.2
            _ = ((t.stored j C).card : ℝ) * a.p.top j := by simp [nsmul_eq_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast a.stored_card hs hC') htop'
        have hcard : ((Select j).card : ℝ) ≤ chosen.card := by exact_mod_cast a.chosen_parts_card_le (j+1) chosen
        have hcoef : 0 ≤ (4*(largeL : ℝ)) * a.p.top j := mul_nonneg (by positivity) (by
          exact_mod_cast (a.p.top_pos ha.2.2.1.1 j).le)
        calc
          _ ≤ ∑ C ∈ Select j, G.mass price (t.stored j C) := G.mass_biUnion_le hd _ _
          _ ≤ ∑ _ ∈ Select j, (4*(largeL : ℝ)) * a.p.top j := sum_le_sum hcap
          _ = ((Select j).card : ℝ) * ((4*(largeL : ℝ)) * a.p.top j) := by simp [nsmul_eq_mul]
          _ ≤ (chosen.card : ℝ) * ((4*(largeL : ℝ)) * a.p.top j) := mul_le_mul_of_nonneg_right hcard hcoef
          _ = _ := by ring
      have hChosen : (chosen.card : ℝ) ≤
          (((a.parts (i+1)).biUnion (a.leaves (i+1) (t.bought (i+1)))).card : ℝ) := by
        exact_mod_cast chosen_card_le hcover hchosen
      have hc := hChosen.trans (a.history_leaves_count ha (Nat.lt_of_succ_le hi) h)
      have htopdiv : (0 : ℝ) ≤ a.p.top (i+1) / ((qGrid : ℝ)-1) := div_nonneg htop hq
      have hfour : (0 : ℝ) ≤ 4*(largeL : ℝ) := by positivity
      rw [hmass]
      calc
        _ ≤ G.mass price ((range (i+1)).biUnion lists) := sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hd e)
        _ ≤ ∑ j ∈ range (i+1), G.mass price (lists j) := G.mass_biUnion_le hd _ _
        _ ≤ ∑ j ∈ range (i+1), ((chosen.card : ℝ) * (4*(largeL : ℝ))) * a.p.top j :=
          sum_le_sum fun j hj => hd' j (mem_range.mp hj)
        _ = ((chosen.card : ℝ)*(4*(largeL : ℝ))) * (∑ j ∈ range (i+1), (a.p.top j : ℝ)) := by rw [mul_sum]
        _ ≤ ((chosen.card : ℝ)*(4*(largeL : ℝ))) * (a.p.top (i+1) / ((qGrid : ℝ)-1)) :=
          mul_le_mul_of_nonneg_left (a.past_top_sum ha (i+1)) (by positivity)
        _ ≤ (3 * G.mass a.x (a.rest (i+1)) * (4*(largeL : ℝ))) * (a.p.top (i+1) / ((qGrid : ℝ)-1)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hfour) htopdiv
        _ = _ := by ring
    · rw [hr,sdiff_self]
      simpa [cost] using hcost0

theorem reset_prefix_cost {t : Trace G} {n : ℕ} (ha : a.valid) (hn : n ≤ a.p.count)
    (h : a.history t n) : a.resetCost t n ≤ a.resetBound t.residue := by
  let bound (i : ℕ) : ℝ := 12*(largeL : ℝ) * a.p.top i * G.mass a.x (a.rest i) / ((qGrid : ℝ)-1)
  have hnon (i : ℕ) : 0 ≤ bound i := by
    have hb : (0 : ℝ) ≤ a.p.top i := by exact_mod_cast (a.p.top_pos ha.2.2.1.1 i).le
    have hq : (0 : ℝ) ≤ qGrid - 1 := (sub_pos.mpr (by exact_mod_cast qGrid_gt_one : (1 : ℝ) < qGrid)).le
    have hm := G.mass_nonneg (fun e => (ha.1.2.2.2.1.1.1 e).1) (a.rest i)
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) hb) hm) hq
  unfold resetCost resetBound
  rw [sum_filter]
  calc
    _ ≤ ∑ i ∈ range n, if i % periodB = t.residue then bound i else 0 := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      have hr := (h.2.2.2 i hi').1
      by_cases hres : i % periodB = t.residue
      · rw [ite_eq_left hres]
        exact a.reset_purchase_bound ha (hi'.le.trans hn) (a.history_prefix h hi'.le) hr
      · rw [ite_eq_right hres]
        unfold resetRule resetAt at hr
        rw [ite_eq_right hres] at hr
        rw [hr,sdiff_self]
        simp [cost]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun i _ _ => by split <;> simp [hnon])

end WeightedECSS.Graph.Climb
