module

public import Solution.Exchanges.ScanCost
import Solution.Graph.CutSums
import Mathlib.Tactic

/-! Mark the finer components within touched good components. Their mean
counts one initial mark and then the extra parts of the refinement. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph

variable (G : Graph)

theorem cheapArcs_mono (D : Arcs G) {s t : ℝ} (h : s ≤ t) :
    G.cheapArcs D s ⊆ G.cheapArcs D t := by
  intro a ha
  exact mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans h⟩

@[expose] def goodParts (D : Arcs G) (w : Mix (Arcs G)) (γ t : ℝ) : Finset (Shore G) :=
  G.priceParts D t \ G.badParts D w γ t

@[expose] def marks (D : Arcs G) (w : Mix (Arcs G)) (γ s t : ℝ) (Y : Arcs G) :
    Finset (Shore G) :=
  (G.goodParts D w γ t ∩ G.touched D Y t).biUnion (G.subcomponents (G.proj (G.cheapArcs D s)))

theorem marks_subset (D : Arcs G) (w : Mix (Arcs G)) (γ s t : ℝ) (Y : Arcs G) :
    G.marks D w γ s t Y ⊆ G.priceParts D s := by
  intro C hC
  obtain ⟨T,_,hh⟩ := mem_biUnion.mp hC
  exact (mem_filter.mp hh).1

theorem mean_marks_le (D : Arcs G) {w : Mix (Arcs G)} (hw : distribution w)
    {γ : ℝ} (hγ : 0 ≤ γ) {s t : ℝ} (hst : s ≤ t) :
    mean w (fun Y => ((G.marks D w γ s t Y).card : ℝ)) ≤
      2 * mean w (fun Y => (G.rankGain D Y t : ℝ)) +
        γ * (((G.priceParts D s).card - (G.priceParts D t).card : ℕ) : ℝ) := by
  let A := G.proj (G.cheapArcs D s)
  let B := G.proj (G.cheapArcs D t)
  let I := G.goodParts D w γ t
  let k (C : Shore G) := (G.subcomponents A C).card
  let q (C : Shore G) (Y : Arcs G) : ℝ := if C ∈ G.touched D Y t then 1 else 0
  have hAB : A ⊆ B := G.proj_mono (G.cheapArcs_mono D hst)
  have hI : I ⊆ G.components B := sdiff_subset
  have hk (C : Shore G) (hC : C ∈ I) : 1 ≤ k C :=
    card_pos.mpr (G.subcomponents_nonempty hAB (hI hC))
  have hgood (C : Shore G) (hC : C ∈ I) : mean w (q C) ≤ γ := by
    apply le_of_not_gt
    intro h
    exact (mem_sdiff.mp hC).2 (mem_filter.mpr ⟨(mem_sdiff.mp hC).1,h⟩)
  have hcount (Y : Arcs G) :
      ((G.marks D w γ s t Y).card : ℝ) =
        ∑ C ∈ I, (q C Y + (q C Y) * ((k C - 1 : ℕ) : ℝ)) := by
    have hdis : (↑(I ∩ G.touched D Y t) : Set (Shore G)).PairwiseDisjoint (G.subcomponents A) := by
      intro X hX W hW hne
      exact G.subcomponents_disjoint A B (hI (mem_inter.mp hX).1) (hI (mem_inter.mp hW).1) hne
    change (((I ∩ G.touched D Y t).biUnion (G.subcomponents A)).card : ℝ) = _
    rw [card_biUnion hdis,Nat.cast_sum,← filter_mem_eq_inter,sum_filter]
    apply sum_congr rfl
    intro C hC
    by_cases h : C ∈ G.touched D Y t
    · simp only [q,h,ite_true,one_mul,Nat.cast_sub (hk C hC),Nat.cast_one]
      ring
    · simp [q,h]
  have hfirst (Y : Arcs G) : (∑ C ∈ I, q C Y) ≤ 2 * (G.rankGain D Y t : ℝ) := by
    have he : (∑ C ∈ I, q C Y) = ((I ∩ G.touched D Y t).card : ℝ) := by
      simp only [q,← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one]
    rw [he,G.rankGain_eq_components]
    exact_mod_cast (card_le_card inter_subset_right |>.trans (G.touched_card D Y t) :
      (I ∩ G.touched D Y t).card ≤ 2 * ((G.priceParts D t).card - (G.priceParts (D ∪ Y) t).card))
  have hsecond : (∑ C ∈ I, mean w (fun Y => q C Y * ((k C - 1 : ℕ) : ℝ))) ≤
      γ * (((G.priceParts D s).card - (G.priceParts D t).card : ℕ) : ℝ) := by
    have he (C : Shore G) : mean w (fun Y => q C Y * ((k C - 1 : ℕ) : ℝ)) =
        ((k C - 1 : ℕ) : ℝ) * mean w (q C) := by
      simp_rw [mul_comm (q C _),mean_scale]
    simp_rw [he]
    calc
      _ ≤ ∑ C ∈ I, ((k C - 1 : ℕ) : ℝ) * γ := sum_le_sum fun C hC =>
        mul_le_mul_of_nonneg_left (hgood C hC) (Nat.cast_nonneg _)
      _ ≤ ∑ C ∈ G.components B, ((k C - 1 : ℕ) : ℝ) * γ :=
        sum_le_sum_of_subset_of_nonneg hI (fun C _ _ => mul_nonneg (Nat.cast_nonneg _) hγ)
      _ = _ := by
        rw [← sum_mul,← Nat.cast_sum]
        change ((∑ C ∈ G.components B, ((G.subcomponents A C).card - 1) : ℕ) : ℝ) * γ = _
        rw [G.sum_subcomponents_excess hAB]
        exact mul_comm _ _
  simp_rw [hcount,sum_add_distrib,mean_add]
  rw [mean_finset_sum w I (fun C Y => q C Y * ((k C - 1 : ℕ) : ℝ))]
  apply add_le_add _ hsecond
  rw [← mean_scale]
  exact mean_mono_support w hw.1 (fun a _ => hfirst a.1)

end Graph
end WeightedECSS
