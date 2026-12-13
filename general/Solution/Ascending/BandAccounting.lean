module

public import Solution.Ascending.GridPrices
import Solution.Optimization.SpanningTree
import Solution.Ascending.ResetHistory
import Mathlib.Tactic

/-! Partition the fractional purchase by price bands and compare its
upper-priced cost with the merger weight. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem bandExcess_nonneg {d : Guide G} {p : Grid} {x : Point G} (hx : G.boxed x) (i : ℕ) :
    0 ≤ G.bandExcess d p x i := by
  let R := G.pending d p i
  let W := (univ : Edges G) \ R
  have hsub : G.crossingLabels W ⊆ R := by
    intro e he
    by_contra hn
    exact (G.mem_crossingLabels W e).mp he (G.joined_of_mem (mem_sdiff.mpr ⟨mem_univ _,hn⟩))
  have hmass := (G.mass_crossingLabels_ge_components hx W).trans
    (sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => (hx.1 e).1))
  change ((G.components W).card - 1 : ℕ) ≤ G.mass x R at hmass
  have hcast : ((G.components W).card : ℝ) ≤ ((G.components W).card - 1 : ℕ) + 1 := by
    exact_mod_cast (show (G.components W).card ≤ ((G.components W).card - 1) + 1 by omega)
  change 0 ≤ G.mass x R - (G.components W).card + 1
  linarith only [hmass,hcast]

theorem pending_final_empty {d : Guide G} {p : Grid} (hd : G.admissible d) (hp : G.bands d p) :
    G.pending d p p.count = ∅ := by
  let a : Climb G := ⟨d,p,fun _ => 0⟩
  have hrest : Antitone a.rest := by
    intro i j hij e he
    apply mem_filter.mpr
    exact ⟨mem_univ _,(div_le_div_of_nonneg_right ((p.top_strictMono hp.1).monotone hij)
      (zero_lt_one.trans WeightedECSS.qGrid_gt_one).le).trans_lt (mem_filter.mp he).2⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  have hlink : e ∈ G.links := by
    refine mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩
    have he := (mem_filter.mp he).2
    rw [hd.1 e h] at he
    exact (not_lt_of_ge (div_nonneg (p.top_pos hp.1 p.count).le
      (zero_lt_one.trans WeightedECSS.qGrid_gt_one).le)) he
  obtain ⟨j,hj,h⟩ := hp.2.2.2.2.2 e hlink
  have h' : e ∈ a.now j := h
  rw [a.band_eq_rest_diff] at h'
  exact (mem_sdiff.mp h').2 (hrest (Nat.succ_le_iff.mpr hj) he)

theorem dot_upper_le {d : Guide G} {p : Grid} {x : Point G} (hx : ∀ e, 0 ≤ x e)
    (hd : G.admissible d) (hp : G.bands d p) : G.dot (G.upper d p) x ≤ (qGrid : ℝ) * G.dot d x := by
  have hu (e : E G) : G.upper d p e ≤ qGrid * d e := by
    by_cases h : e ∈ G.free
    · rw [G.upper_eq_zero_of_free hp.1 hd h,hd.1 e h,mul_zero]
    · obtain ⟨i,hi,he⟩ := hp.2.2.2.2.2 e (mem_sdiff.mpr ⟨mem_univ _,h⟩)
      rw [G.upper_eq_top hp.1 hi he,mul_comm]
      exact ((div_lt_iff₀ (zero_lt_one.trans WeightedECSS.qGrid_gt_one)).mp (mem_filter.mp he).2.1).le
  unfold dot
  rw [mul_sum]
  apply sum_le_sum
  intro e _
  rw [← mul_assoc,← Rat.cast_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu e) (hx e)

theorem dot_upper_eq_bands (d : Guide G) (p : Grid) (x : Point G) :
    G.dot (G.upper d p) x = ∑ i ∈ range p.count, (p.top i : ℝ) * G.mass x (G.band d p i) := by
  unfold dot upper mass
  simp only [Rat.cast_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  unfold band
  rw [sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases h : p.top i / qGrid < d e ∧ d e ≤ p.top i
  · have hb : e ∈ (univ : Edges G).filter (fun e => p.top i / qGrid < d e ∧ d e ≤ p.top i) :=
      mem_filter.mpr ⟨mem_univ _,h⟩
    rw [ite_eq_left h,ite_eq_left hb]
  · have hb : e ∉ (univ : Edges G).filter (fun e => p.top i / qGrid < d e ∧ d e ≤ p.top i) :=
      fun hb => h (mem_filter.mp hb).2
    rw [ite_eq_right h,ite_eq_right hb,Rat.cast_zero,zero_mul]

private theorem weighted_excess_bound (b v : ℕ → ℝ) (hb : Monotone b) (hb0 : ∀ i, 0 ≤ b i)
    (hv : ∀ i, 0 ≤ v i) (n : ℕ) :
    0 ≤ (∑ i ∈ range n, b i * (v i - v (i+1))) + b (n-1) * v n := by
  induction n with
  | zero => simpa only [range_zero,sum_empty,zero_add,Nat.zero_sub] using mul_nonneg (hb0 0) (hv 0)
  | succ n ih =>
    rw [sum_range_succ, Nat.add_sub_cancel]
    have h := mul_le_mul_of_nonneg_right (hb (Nat.sub_le n 1)) (hv n)
    linarith only [h,ih]

theorem bandExcess_final_zero {d : Guide G} {p : Grid} {x : Point G} (hx : G.context x)
    (hd : G.admissible d) (hp : G.bands d p) : G.bandExcess d p x p.count = 0 := by
    have he := G.pending_final_empty hd hp
    have hc : G.components (univ : Edges G) = {univ} := by
      ext C
      rw [mem_singleton]
      constructor
      · intro hC
        obtain ⟨u,rfl⟩ := (G.mem_components_iff _ _).mp hC
        exact eq_univ_of_forall (fun w => (G.mem_component_iff _ _ _).mpr
          (G.joined_univ_of_boxed hx.2.2.2.1.1 u w))
      · intro hC
        subst C
        have hu : 0 < G.n := by have := hx.1; omega
        refine (G.mem_components_iff _ _).mpr ⟨⟨0,hu⟩,eq_univ_of_forall ?_⟩
        exact fun w => (G.mem_component_iff _ _ _).mpr (G.joined_univ_of_boxed hx.2.2.2.1.1 _ w)
    simp [bandExcess,oldParts,he,hc,mass]

theorem dot_upper_sub_weight {d : Guide G} {p : Grid} {x : Point G}
    (hp : G.bands d p) : G.dot (G.upper d p) x = G.gridWeight d p +
      ∑ i ∈ range p.count, (p.top i : ℝ) * (G.bandExcess d p x i - G.bandExcess d p x (i+1)) := by
  let a : Climb G := ⟨d,p,x⟩
  let b (i : ℕ) := (p.top i : ℝ)
  let v := G.bandExcess d p x
  rw [G.dot_upper_eq_bands,gridWeight,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hsub : a.rest (i+1) ⊆ a.rest i := by
    rw [a.rest_succ_eq]
    intro e he
    exact mem_filter.mpr ⟨mem_univ _,(div_le_self (p.top_pos hp.1 i).le WeightedECSS.qGrid_gt_one.le).trans_lt
      (mem_filter.mp he).2⟩
  have hmass : G.mass x (a.now i) + G.mass x (a.rest (i+1)) = G.mass x (a.rest i) := by
    rw [a.band_eq_rest_diff]
    exact sum_sdiff hsub
  have hcard : (a.parts (i+1)).card ≤ (a.parts i).card := G.components_card_antitone
    (sdiff_subset_sdiff_right univ hsub)
  change b i * G.mass x (a.now i) = b i * ((a.parts i).card - (a.parts (i+1)).card : ℕ) + b i * (v i - v (i+1))
  rw [Nat.cast_sub hcard,← mul_add]
  congr 1
  change G.mass x (a.now i) = _ + ((G.mass x (a.rest i) - (a.parts i).card + 1) -
    (G.mass x (a.rest (i+1)) - (a.parts (i+1)).card + 1))
  linarith only [hmass]

theorem gridWeight_le_dot_upper {d : Guide G} {p : Grid} {x : Point G} (hx : G.context x)
    (hd : G.admissible d) (hp : G.bands d p) : G.gridWeight d p ≤ G.dot (G.upper d p) x := by
  let b (i : ℕ) := (p.top i : ℝ)
  let v := G.bandExcess d p x
  have hlast : v p.count = 0 := G.bandExcess_final_zero hx hd hp
  have hbn : ∀ i, 0 ≤ b i := fun i => by
    change (0 : ℝ) ≤ p.top i
    exact_mod_cast (p.top_pos hp.1 i).le
  have hbm : Monotone b := fun i j h => by
    change (p.top i : ℝ) ≤ p.top j
    exact_mod_cast (p.top_strictMono hp.1).monotone h
  have hv := weighted_excess_bound b v hbm hbn (G.bandExcess_nonneg hx.2.2.2.1.1) p.count
  rw [hlast,mul_zero,add_zero] at hv
  have hsum := G.dot_upper_sub_weight (x := x) hp
  linarith only [hsum,hv]

theorem dot_upper_sub_weight_le_excess {d : Guide G} {p : Grid} {x : Point G}
    (hx : G.boxed x) (hp : G.bands d p) :
    G.dot (G.upper d p) x - G.gridWeight d p ≤ G.excessD d p x := by
  rw [G.dot_upper_sub_weight hp,add_sub_cancel_left]
  simp only [mul_sub,sum_sub_distrib,excessD]
  exact sub_le_self _ (sum_nonneg fun i _ =>
    mul_nonneg (Rat.cast_nonneg.mpr (p.top_pos hp.1 i).le) (G.bandExcess_nonneg hx (d := d) (p := p) (i+1)))

theorem gridWeight_le {d : Guide G} {p : Grid} {x : Point G} (hx : G.context x)
    (hd : G.admissible d) (hp : G.bands d p) : G.gridWeight d p ≤ (qGrid : ℝ) * G.dot d x :=
  (G.gridWeight_le_dot_upper hx hd hp).trans (G.dot_upper_le (fun e => (hx.2.2.2.1.1.1 e).1) hd hp)

end WeightedECSS.Graph
