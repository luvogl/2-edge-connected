module

public import Solution.Packing.Hull
import Solution.Flow.RootedPair
import Mathlib.Tactic

/-! A common base saturates the head counts. The two-forest bound then
implies the rooted cuts needed to extract the two trees. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph

variable (G : Graph)

theorem exists_packing_of_feasible (r : V G) (hf : G.feasible univ) :
    ∃ D : Arcs G, G.packing r D := by
  have hc : ∀ S : Shore G, S.Nonempty → r ∉ S → 2 ≤ (enteringArcs G univ S).card := by
    intro S hs hr
    have hS : G.proper S := ⟨hs, fun h => hr (h.symm ▸ mem_univ _)⟩
    have he : ((enteringArcs G univ S).card : ℚ) = ((G.cut univ S).card : ℚ) := by
      rw [← directedCutValue_incidence G]
      simp only [mem_univ,ite_true]
      rw [directedCutValue_of_edge_caps G (fun _ => 1)]
      simp
    have hcard : (enteringArcs G univ S).card = (G.cut univ S).card := by exact_mod_cast he
    rw [hcard]
    exact hf S hS
  obtain ⟨A,B,hA,hB,hd,_⟩ := pack_two_rooted_arborescences G r univ hc
  exact ⟨A ∪ B,A,B,hA,hB,hd,rfl⟩

private theorem sum_head_cap (r : V G) :
    (∑ v : V G, if v = r then (0 : ℕ) else 2) = 2 * (G.n-1) := by
  rw [G.sum_except_root univ r (2 : ℕ), card_erase_of_mem (mem_univ r),card_univ,
    Fintype.card_fin,smul_eq_mul,mul_comm]

theorem headIndependent_card {r : V G} {D : Arcs G} (hD : G.headIndependent r D) :
    D.card ≤ 2 * (G.n-1) := by
  rw [← G.card_all_heads D,← G.sum_head_cap r]
  exact sum_le_sum (fun v _ => hD v)

theorem packing_baseOf (r : V G) {D : Arcs G} (hD : G.packing r D) :
    G.baseOf G.twoForests D ∧ G.baseOf (G.headIndependent r) D := by
  constructor
  · refine ⟨G.packing_twoForests hD, ?_⟩
    intro F hF hDF
    apply eq_of_subset_of_card_le hDF
    have h := G.twoForests_internal_card hF univ (⟨r,mem_univ _⟩)
    rw [G.packing_card hD]
    simpa [insideArcs] using h
  · refine ⟨fun v => (G.packing_heads hD v).le,?_⟩
    intro F hF hDF
    apply eq_of_subset_of_card_le hDF
    rw [G.packing_card hD]
    exact G.headIndependent_card hF

theorem headBase_saturated {r : V G} {D : Arcs G} (hf : G.feasible univ)
    (hD : G.baseOf (G.headIndependent r) D) (v : V G) :
    (D ∩ G.heads v).card = if v = r then 0 else 2 := by
  obtain ⟨Y,hY⟩ := G.exists_packing_of_feasible r hf
  refine le_antisymm (hD.1 v) ?_
  by_contra! h
  have hlt : (D ∩ G.heads v).card < (Y ∩ G.heads v).card := by rwa [G.packing_heads hY]
  obtain ⟨a,ha,han⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hv := (mem_inter.mp ha).2
  have haD : a ∉ D := fun he => han (mem_inter.mpr ⟨he,hv⟩)
  have he (w : V G) : insert a D ∩ G.heads w =
      if a ∈ G.heads w then insert a (D ∩ G.heads w) else D ∩ G.heads w := by
    ext b
    by_cases h : a ∈ G.heads w <;> simp [h]
  have hins : G.headIndependent r (insert a D) := by
    intro w
    rw [he w]
    by_cases hw : w = v
    · subst w
      rw [ite_eq_left hv, card_insert_of_notMem han]
      omega
    · have hnot : a ∉ G.heads w :=
        fun hm => disjoint_left.mp (G.heads_disjoint hw) hm hv
      simpa only [ite_eq_right hnot] using hD.1 w
  have heq := hD.2 (insert a D) hins (subset_insert _ _)
  exact haD (heq.symm ▸ mem_insert_self _ _)

theorem packing_of_common_bases (r : V G) {D : Arcs G} (hf : G.feasible univ)
    (hA : G.baseOf G.twoForests D) (hB : G.baseOf (G.headIndependent r) D) :
    G.packing r D := by
  have hrw : G.packingRows r (G.arcIndicator D) := by
    refine ⟨?_,?_,?_⟩
    · intro a
      unfold arcIndicator
      split <;> simp
    · intro v
      rw [G.sum_arcIndicator,G.headBase_saturated hf hB]
      split <;> norm_num
    · intro S hs
      have h := G.twoForests_internal_card hA.1 S hs
      have hn : 1 ≤ S.card := card_pos.mpr hs
      rw [G.sum_arcIndicator,← Nat.cast_one,← Nat.cast_sub hn,← Nat.cast_ofNat (R := ℝ),
        ← Nat.cast_mul]
      exact_mod_cast h
  apply G.packing_of_entering_card _ (G.headIndependent_card hB.1)
  intro S hs hS
  have h := G.packing_rows_cut hrw S hs hS
  rw [directedCutValue_eq_sum_entering,G.sum_arcIndicator] at h
  have he : D ∩ enteringArcs G univ S = enteringArcs G D S := by
    ext a
    simp only [mem_inter,mem_enteringArcs,mem_univ,true_and]
  rw [he] at h
  exact_mod_cast h

end Graph

open Graph

/-- Rooted packings are the common bases, and their real hull is described
by the coordinate bounds, head equations, and internal arc inequalities. -/
theorem common_bases (G : Graph) (hf : G.feasible univ) (r : V G) :
    (∀ D, G.packing r D ↔ G.baseOf G.twoForests D ∧ G.baseOf (G.headIndependent r) D) ∧
    ∀ y, G.packingHull r y ↔
      (∀ a, y a ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ v, (∑ a ∈ G.heads v, y a) = if v = r then 0 else 2) ∧
      ∀ S : Shore G, S.Nonempty → (∑ a ∈ G.insideArcs S, y a) ≤ 2*((S.card : ℝ)-1) :=
  ⟨fun _ => ⟨G.packing_baseOf r, fun h => G.packing_of_common_bases r hf h.1 h.2⟩,
    G.packing_hull_iff_rows r⟩

end WeightedECSS
