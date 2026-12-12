module

public import Model
import Solution.Graph.Connectivity
import Solution.Graph.DegreeAccounting
import Solution.Relaxation.IntegralPoints

/-! Turning selected free edges into unit links preserves the cut system. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph) {R : Edges G}

lemma promote_cost (R : Edges G) (e : E G) :
    (G.promote R).c e = if e ∈ R then 1 else G.c e := rfl

lemma extend_value (R : Edges G) (x : Point G) (e : E G) :
    G.extend R x e = @ite ℝ (e ∈ R) (Classical.propDecidable _) 1 (x e) := rfl

lemma promote_free (R : Edges G) : (G.promote R).free = G.free \ R := by
  classical
  apply Finset.ext
  intro e
  change E G at e
  refine (mem_free_iff (G.promote R) e).trans ?_
  change (G.promote R).c e = 0 ↔ e ∈ G.free \ R
  rw [promote_cost G R e,mem_sdiff,mem_free_iff]
  by_cases he : e ∈ R <;> simp [he]

lemma promote_links (R : Edges G) : (G.promote R).links = G.links ∪ R := by
  classical
  apply Finset.ext
  intro e
  change E G at e
  refine (mem_links_iff (G.promote R) e).trans ?_
  change (G.promote R).c e ≠ 0 ↔ e ∈ G.links ∪ R
  rw [promote_cost G R e,mem_union,mem_links_iff]
  by_cases he : e ∈ R <;> simp [he]

lemma free_links_disjoint : Disjoint G.links G.free := by
  classical
  rw [links]
  exact sdiff_disjoint

lemma promote_cut_capacity {x : Point G} (hr : R ⊆ G.free) (S : Shore G) :
    ((G.promote R).cut (G.promote R).free S).card +
      (∑ e ∈ (G.promote R).cut (G.promote R).links S, G.extend R x e) =
      (G.cut G.free S).card + ∑ e ∈ G.cut G.links S, x e := by
  classical
  rw [promote_free, promote_links]
  let y : E G → ℝ := fun e => @ite ℝ (e ∈ R) (Classical.propDecidable _) 1 (x e)
  change ((G.cut (G.free \ R) S).card : ℝ) + (∑ e ∈ G.cut (G.links ∪ R) S, y e) = _
  have hdisj : Disjoint (G.cut G.links S) (G.cut R S) :=
    (free_links_disjoint G).mono (filter_subset _ _)
      ((filter_subset _ _).trans hr)
  have hdisj' : Disjoint (G.cut (G.free \ R) S) (G.cut R S) :=
    sdiff_disjoint.mono (filter_subset _ _) (filter_subset _ _)
  have hadd : G.cut (G.free \ R) S ∪ G.cut R S = G.cut G.free S := by
    rw [← cut_union, sdiff_union_of_subset hr]
  have hcard := card_union_of_disjoint hdisj'
  rw [hadd] at hcard
  have hc : ((G.cut G.free S).card : ℝ) =
      (G.cut (G.free \ R) S).card + (G.cut R S).card := by exact_mod_cast hcard
  have hx1 : (∑ e ∈ G.cut G.links S, y e) = ∑ e ∈ G.cut G.links S, x e := by
    apply sum_congr rfl
    intro e he
    have hL := (mem_cut_iff G _ _ _).mp he |>.1
    have hR : e ∉ R := fun hh => disjoint_left.mp (free_links_disjoint G) hL (hr hh)
    simp [y,hR]
  have hx2 : (∑ e ∈ G.cut R S, y e) = ((G.cut R S).card : ℝ) := by
    calc
      _ = ∑ _e ∈ G.cut R S, (1:ℝ) := sum_congr rfl fun e he => by
        simp [y, (mem_cut_iff G _ _ _).mp he |>.1]
      _ = _ := by simp
  rw [cut_union, sum_union hdisj, hx1, hx2, hc]
  ring

lemma promote_context {K : ℚ} {x : Point G} (hx : G.context K x) (hr : R ⊆ G.free) :
    (G.promote R).context K (G.extend R x) := by
  classical
  obtain ⟨hK, hn, ⟨hf, hl, hb, hc⟩, hfeas, hcut⟩ := hx
  refine ⟨hK, hn, ⟨?_, hl, hb, ?_⟩, hfeas, ?_⟩
  · rw [promote_free]
    exact forest_mono G hf sdiff_subset
  · intro e he
    change E G at e
    rw [promote_cost G R e]
    by_cases heR : e ∈ R
    · simp [heR,hK]
    · have heL := (mem_union.mp ((promote_links G R) ▸ he)).resolve_right heR
      simpa only [ite_eq_right heR] using (show _ from hc e heL)
  · apply (cutFeasible_iff_capacity _ _).mpr
    refine ⟨?_,fun S hS => ?_⟩
    · intro e he
      by_cases heR : e ∈ R
      · simp [extend,heR]
      · have heL := (mem_union.mp ((promote_links G R) ▸ he)).resolve_right heR
        simpa [extend,heR] using cut_box G hcut heL
    · have h := (cutFeasible_iff_capacity G x).mp hcut |>.2 S hS
      rw [promote_cut_capacity G hr S]
      exact h

lemma promote_purchase (hr : R ⊆ G.free) (H : Edges G) (hH : (G.promote R).purchase H) :
    G.purchase (H ∩ G.links) ∧ G.price (H ∩ G.links) ≤ (G.promote R).price H := by
  classical
  refine ⟨⟨inter_subset_right, ?_⟩, ?_⟩
  · refine feasible_mono G (union_subset ?_ ?_) hH.2
    · rw [promote_free]
      exact sdiff_subset.trans subset_union_left
    · intro e he
      by_cases hl : e ∈ G.links
      · exact mem_union_right _ (mem_inter.mpr ⟨he,hl⟩)
      · exact mem_union_left _ (by simpa [links] using hl)
  · unfold price
    refine (sum_le_sum fun e he => ?_).trans
      (sum_le_sum_of_subset_of_nonneg inter_subset_left fun e _ _ => (G.promote R).nonneg e)
    have h : e ∉ R := fun hR => disjoint_left.mp (free_links_disjoint G) (mem_inter.mp he).2 (hr hR)
    simp [promote,h]

end BoundedWeights.Graph
