module

public import Solution.Ascending.MergerAccounting
import Solution.Ascending.LargeAccounts
import Solution.Ascending.SmallDeferralBudget
import Mathlib.Tactic

/-! Charge a surviving reserve label to its first internal band account. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

theorem reserve_price_bound (ha : a.valid) (B : Edges G) :
    ∑ e ∈ a.reserve a.p.count B, (a.d e : ℝ) * a.x e ≤ G.excessD a.d a.p a.x := by
  let w (e : E G) := (a.d e : ℝ) * a.x e
  let L (j : ℕ) := (a.parts j).biUnion (G.internal (a.now j))
  have hx (e : E G) : 0 ≤ a.x e := (ha.1.2.2.2.1.1.1 e).1
  have hd (e : E G) : (0 : ℝ) ≤ a.d e := by
    by_cases h : e ∈ G.free
    · simp [ha.2.1.1 e h]
    · exact_mod_cast (G.nonneg e).trans (ha.2.1.2 e (mem_sdiff.mpr ⟨mem_univ _,h⟩)).1
  have hw (e : E G) : 0 ≤ w e := mul_nonneg (hd e) (hx e)
  have hI (j : ℕ) (C : Shore G) (hC : C ∈ a.parts j) :
      G.mass w (G.internal (a.now j) C) ≤ (a.p.top j : ℝ) * a.account j C := by
    have hb : (0 : ℝ) ≤ a.p.top j := by exact_mod_cast (a.p.top_pos ha.2.2.1.1 j).le
    have hs : G.internal (a.now j) C ⊆ G.internal (a.rest j) C := by
      intro e he
      obtain ⟨he,hL,hR⟩ := mem_filter.mp he
      rw [a.band_eq_rest_diff] at he
      exact mem_filter.mpr ⟨(mem_sdiff.mp he).1,hL,hR⟩
    have hl := G.halfSlack_nonneg ha.1.2.2.2.1.1 C (G.components_nonempty _ hC)
    calc
      _ ≤ ∑ e ∈ G.internal (a.now j) C, (a.p.top j : ℝ) * a.x e := by
        apply sum_le_sum
        intro e he
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_filter.mp (mem_filter.mp he).1).2.2) (hx e)
      _ = (a.p.top j : ℝ) * G.mass a.x (G.internal (a.now j) C) := (mul_sum _ _ _).symm
      _ ≤ (a.p.top j : ℝ) * G.mass a.x (G.internal (a.rest j) C) :=
        mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs (fun e _ _ => hx e)) hb
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hl) hb
  change G.mass w (a.reserve a.p.count B) ≤ _
  calc
    _ ≤ G.mass w ((range a.p.count).biUnion L) := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun e _ _ => hw e)
    _ ≤ ∑ j ∈ range a.p.count, G.mass w (L j) := G.mass_biUnion_le hw _ _
    _ ≤ ∑ j ∈ range a.p.count, (a.p.top j : ℝ) * G.bandExcess a.d a.p a.x j := by
      apply sum_le_sum
      intro j _
      have hb : (0 : ℝ) ≤ a.p.top j := by exact_mod_cast (a.p.top_pos ha.2.2.1.1 j).le
      calc
        _ ≤ ∑ C ∈ a.parts j, G.mass w (G.internal (a.now j) C) := G.mass_biUnion_le hw _ _
        _ ≤ ∑ C ∈ a.parts j, (a.p.top j : ℝ) * a.account j C := sum_le_sum (hI j)
        _ = (a.p.top j : ℝ) * (∑ C ∈ a.parts j, a.account j C) := (mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (a.sum_accounts_le_excess j) hb
    _ = _ := rfl

end WeightedECSS.Graph.Climb
