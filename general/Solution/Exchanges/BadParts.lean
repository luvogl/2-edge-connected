module

public import Solution.Exchanges.IntegratedComparison
public import Solution.Graph.ComponentRefinement
import Mathlib.Tactic

/-! A component that is touched by a second set of edges belongs to a
larger component of their union. A finite averaging bound counts bad parts. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph

variable (G : Graph)

theorem touched_components_card (A B : Edges G) :
    ((G.components A).filter (fun C => (G.cut B C).Nonempty)).card ≤
      2 * ((G.components A).card - (G.components (A ∪ B)).card) := by
  let W := G.components (A ∪ B)
  let p := G.subcomponents A
  let touched (C : Shore G) := (G.cut B C).Nonempty
  have hAB : A ⊆ A ∪ B := subset_union_left
  have hp (C : Shore G) (hC : C ∈ W) : 1 ≤ (p C).card :=
    card_pos.mpr (G.subcomponents_nonempty hAB hC)
  have he : (G.components A).filter touched = W.biUnion (fun C => (p C).filter touched) := by
    rw [← G.subcomponents_partition hAB]
    ext C
    simp only [mem_filter,mem_biUnion,W,p,touched]
    tauto
  have hdis : (↑W : Set (Shore G)).PairwiseDisjoint (fun C => (p C).filter touched) := by
    intro X hX Y hY hne
    exact (G.subcomponents_disjoint A (A ∪ B) hX hY hne).mono (filter_subset _ _) (filter_subset _ _)
  have hlocal (C : Shore G) (hC : C ∈ W) :
      ((p C).filter touched).card ≤ 2 * ((p C).card - 1) := by
    by_cases h : (p C).card = 1
    · obtain ⟨S,hS⟩ := card_eq_one.mp h
      have hSC : S = C := by simpa [p,hS] using (G.subcomponents_cover hAB hC)
      rw [hSC] at hS
      have hcut : G.cut B C = ∅ := by
        obtain ⟨u,rfl⟩ := (mem_components_iff G _ _).mp hC
        exact subset_empty.mp ((G.cut_mono (subset_union_right : B ⊆ A ∪ B) _).trans_eq
          (G.cut_component (A ∪ B) u))
      simp [hS,touched,hcut]
    · have hp' := hp C hC
      have hle : ((p C).filter touched).card ≤ (p C).card := card_filter_le _ _
      omega
  have hsum : ∑ C ∈ W, ((p C).card - 1) = (G.components A).card - W.card := by
    have hsum' : (∑ C ∈ W, ((p C).card - 1)) + W.card = (G.components A).card := by
      calc
        _ = ∑ C ∈ W, ((p C).card - 1 + 1) := by simp [sum_add_distrib]
        _ = ∑ C ∈ W, (p C).card := sum_congr rfl fun C hC => Nat.sub_add_cancel (hp C hC)
        _ = _ := G.sum_subcomponents_card hAB
    omega
  change ((G.components A).filter touched).card ≤ 2 * ((G.components A).card - W.card)
  rw [he,card_biUnion hdis,← hsum,mul_sum]
  exact sum_le_sum hlocal

theorem touched_card (D Y : Arcs G) (t : ℝ) :
    (G.touched D Y t).card ≤
      2*((G.priceParts D t).card - (G.priceParts (D ∪ Y) t).card) := by
  simp only [touched,priceParts,G.cheapArcs_union,G.proj_union]
  exact G.touched_components_card _ _

theorem badParts_card_le {w : Mix (Arcs G)} (hw : distribution w)
    (D : Arcs G) {γ : ℝ} (hγ : 0 < γ) (t : ℝ) :
    ((G.badParts D w γ t).card : ℝ) ≤ (2/γ) * mean w (fun Y => (G.rankGain D Y t : ℝ)) := by
  let q (S : Shore G) (Y : Arcs G) : ℝ := if S ∈ G.touched D Y t then 1 else 0
  let C := G.priceParts D t
  let F := G.badParts D w γ t
  have hF : F ⊆ C := filter_subset _ _
  have hn (S : Shore G) : 0 ≤ mean w (q S) := by
    have h := mean_mono_support w (f := fun _ => 0) (g := q S) hw.1 (fun a _ => by
      unfold q
      split <;> norm_num)
    simpa [mean_const] using h
  have hsum : γ * (F.card : ℝ) ≤ ∑ S ∈ C, mean w (q S) := by
    calc
      _ = ∑ _ ∈ F, γ := by simp [mul_comm]
      _ ≤ ∑ S ∈ F, mean w (q S) := sum_le_sum fun S hS => ((mem_filter.mp hS).2 : γ < mean w (q S)).le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hF (fun S _ _ => hn S)
  have hcard (Y : Arcs G) : (∑ S ∈ C, q S Y) = ((G.touched D Y t).card : ℝ) := by
    unfold q
    rw [← sum_filter]
    have he : C.filter (· ∈ G.touched D Y t) = G.touched D Y t := by
      ext S
      simp only [C,mem_filter,touched]
      tauto
    rw [he]
    simp
  rw [← mean_finset_sum] at hsum
  simp_rw [hcard] at hsum
  have hbound : mean w (fun Y => ((G.touched D Y t).card : ℝ)) ≤
      2 * mean w (fun Y => (G.rankGain D Y t : ℝ)) := by
    rw [← mean_scale]
    apply mean_mono_support w hw.1
    intro a _
    rw [G.rankGain_eq_components]
    exact_mod_cast G.touched_card D a.1 t
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hγ).mpr (by linarith only [hsum,hbound])

end Graph

open Graph

/-- Touched components are charged to the number of mergers. The integral
of bad parts is bounded by the integrated expected gain. -/
theorem few_bad_parts (G : Graph) (h : ℚ) (x : Point G) (r : V G)
    (w : Mix (Arcs G)) (D : Arcs G) (hs : G.atStop h x r w D) (γ : ℝ) (hγ : 0 < γ) :
    (∀ t : ℝ, ∀ Y : Arcs G, (G.touched D Y t).card ≤
      2*((G.priceParts D t).card - (G.priceParts (D ∪ Y) t).card)) ∧
    G.priceIntegral (fun t => (G.badParts D w γ t).card) ≤ 2/γ * mean w (G.mstGain D) ∧
    2/γ * mean w (G.mstGain D) ≤ 10*(smallA h : ℝ)/γ * G.z x := by
  have hw := hs.2.2.2.1
  have hD := hs.2.2.2.2.1
  refine ⟨fun t Y => G.touched_card D Y t,?_,?_⟩
  · have hg : G.mstGain D = fun Y => G.priceIntegral (fun t => (G.rankGain D Y t : ℝ)) :=
      funext (G.mstGain_integral hD)
    rw [hg,G.mean_priceIntegral]
    calc
      _ ≤ G.priceIntegral (fun t => (2/γ) * mean w (fun Y => (G.rankGain D Y t : ℝ))) :=
        G.priceIntegral_mono (G.badParts_card_le hw.1 D hγ)
      _ = _ := by unfold priceIntegral; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  · calc
      _ ≤ 2/γ * (5*(smallA h : ℝ)*G.z x) :=
        mul_le_mul_of_nonneg_left (integrated_comparison G h x r w D hs).1
          (div_nonneg (by norm_num) hγ.le)
      _ = _ := by ring

end WeightedECSS
