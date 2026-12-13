module

public import Model
import Solution.Graph.Connectivity
import Solution.Graph.RobustConnectivity
import Solution.Relaxation.IntegralPoints
import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Solution.ThinSets.Decomposition
import Solution.ThinSets.Ratio

/-! A decomposition of covering shadows gives a valid price row for an integral purchase. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace WeightedECSS

open Graph
variable (G : Graph)

private lemma route_cover_purchase (T H : Edges G) (ht : G.treeFor T) (hh : G.integral H) :
    ∀ f ∈ T, ∃ e ∈ H \ T, f ∈ G.route T e := by
  classical
  intro f hf
  obtain ⟨S, hsep, hcut⟩ := bridge_cut G (ht.1.1 f hf)
  have hfS : G.proper S := ⟨⟨_, hsep.1⟩, fun h => hsep.2 (h.symm ▸ mem_univ _)⟩
  have hcount := hh.1 S hfS
  obtain ⟨e, he, hne⟩ : ∃ e ∈ G.cut H S, e ≠ f := by
    by_contra hn
    push Not at hn
    have hs : G.cut H S ⊆ {f} := fun e he => mem_singleton.mpr (hn e he)
    simpa using hcount.trans (card_le_card hs)
  obtain ⟨heF, hcross⟩ := (mem_cut_iff G _ _ _).mp he
  have heT : e ∉ T := by
    intro h
    have hm := (mem_cut_iff G _ _ _).mpr ⟨h,hcross⟩
    rw [hcut, mem_singleton] at hm
    exact hne hm
  have hj := ht.1.2 (G.ends e).1 (G.ends e).2
  exact ⟨e,mem_sdiff.mpr ⟨heF,heT⟩, mem_filter.mpr ⟨hf,hj,fun h =>
     hcross ((joined_erase_iff_of_singleton_cut G hcut hj).mp h)⟩⟩

private lemma shadows_of_purchase (T H : Edges G) (ht : G.treeFor T) (hH : G.integral H) :
    ∃ W, (∀ P ∈ W, G.shadow T P) ∧ G.covers T W ∧ G.familyPrice T W ≤ G.price (H \ T) := by
  classical
  let A := (H \ T).filter fun e => (G.route T e).Nonempty
  let W := A.image (G.route T)
  have hprovider (e : E G) (he : e ∈ A) : e ∈ G.providers T (G.route T e) := by
    obtain ⟨he, _⟩ := mem_filter.mp he
    obtain ⟨_, heT⟩ := mem_sdiff.mp he
    have heL : e ∈ G.links := mem_sdiff.mpr ⟨mem_univ _, fun hf => heT (ht.2 hf)⟩
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨heL,heT⟩, Subset.rfl⟩
  refine ⟨W,?_,?_,?_⟩
  · intro P hP
    obtain ⟨e, he, rfl⟩ := mem_image.mp hP
    exact ⟨(mem_filter.mp he).2, ⟨_, _, rfl⟩, ⟨e,hprovider e he⟩⟩
  · intro f hf
    obtain ⟨e,he,hfr⟩ := route_cover_purchase G T H ht hH f hf
    exact mem_biUnion.mpr ⟨G.route T e,mem_image_of_mem _ (mem_filter.mpr ⟨he,f,hfr⟩),hfr⟩
  · calc
      _ ≤ ∑ e ∈ A, G.shadowPrice T (G.route T e) := sum_image_le_of_nonneg (fun P _ => shadowPrice_nonneg G T P)
      _ ≤ ∑ e ∈ A, G.c e := by
        apply sum_le_sum
        intro e he
        have hp := hprovider e he
        rw [shadowPrice, dite_eq_left (show (G.providers T (G.route T e)).Nonempty from ⟨e,hp⟩)]
        exact min'_le _ _ (mem_image_of_mem _ hp)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun e _ _ => G.nonneg e)

private lemma familyPrice_biUnion_le {ι : Type} (T : Edges G) (S : Finset ι) (F : ι → Finset (Edges G)) :
    G.familyPrice T (S.biUnion F) ≤ ∑ s ∈ S, G.familyPrice T (F s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [familyPrice]
  | @insert a S ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have hu := sum_union_inter (s₁ := F a) (s₂ := S.biUnion F) (f := G.shadowPrice T)
    have hn : 0 ≤ G.familyPrice T (F a ∩ S.biUnion F) := familyPrice_nonneg G _ _
    unfold familyPrice at hn ih ⊢
    linarith only [hu,hn,ih]

private lemma price_from_partition (K : ℚ) (T : Edges G) (r : V G) (hK : 0 < K) (hK' : K ≤ 1/100)
    (U W : Finset (Edges G)) (hU : G.reference T r U)
    (blocks : Finset (Finset (Edges G))) (hcover : blocks.biUnion id = W)
    (hthin : ∀ C ∈ blocks, G.thin T (thinness K) C)
    (hdisj : ∀ C ∈ blocks, ∀ D ∈ blocks, C ≠ D → Disjoint C D)
    (hleft : G.familyPrice T (U \ blocks.biUnion (G.drop U)) ≤ alpha K * G.familyPrice T U) :
    (1 - alpha K) * G.familyPrice T U * G.h T (thinness K) U ≤ G.familyPrice T W := by
  classical
  let b := thinness K
  let p := G.h T b U
  let D := blocks.biUnion (G.drop U)
  obtain ⟨_,_,_,hp,_⟩ := h_attained G hU (thinness_pos hK hK')
  have hD : D ⊆ U := by
    intro P hP
    obtain ⟨C, _, hm⟩ := mem_biUnion.mp hP
    exact drop_subset G _ _ hm
  have hsplit : G.familyPrice T (U \ D) + G.familyPrice T D = G.familyPrice T U := sum_sdiff hD
  have hbound : (1-alpha K)*G.familyPrice T U ≤ G.familyPrice T D := by
    change G.familyPrice T (U \ D) ≤ _ at hleft
    linarith only [hleft, hsplit]
  have heach (C : Finset (Edges G)) (hc : C ∈ blocks) : p * G.familyPrice T (G.drop U C) ≤ G.familyPrice T C := by
    have hn := familyPrice_nonneg G T (G.drop U C)
    rcases hn.eq_or_lt with hzero | hpos
    · rw [← hzero, mul_zero]
      exact familyPrice_nonneg G T C
    · exact (le_div_iff₀ hpos).mp (h_le_ratio G ⟨hthin C hc,hpos⟩)
  have hdis : (↑blocks : Set (Finset (Edges G))).PairwiseDisjoint id := fun C hc D hd hn => hdisj C hc D hd hn
  have hsum : G.familyPrice T W = ∑ C ∈ blocks, G.familyPrice T C := by
    rw [← hcover]
    exact sum_biUnion hdis
  calc
    _ = p * ((1-alpha K)*G.familyPrice T U) := by unfold p b; ring
    _ ≤ p * G.familyPrice T D := mul_le_mul_of_nonneg_left hbound hp.le
    _ ≤ p * ∑ C ∈ blocks, G.familyPrice T (G.drop U C) :=
      mul_le_mul_of_nonneg_left (familyPrice_biUnion_le G T blocks (G.drop U)) hp.le
    _ ≤ _ := by rw [mul_sum, hsum]; exact sum_le_sum heach

/-- Partition the shadows of the purchased labels to obtain the price row. -/
theorem thin_price_valid (h : ℚ) (hh : 0 < h) (hh' : h ≤ 1/100)
    (G : Graph) (T : Edges G) (r : V G) (U : Finset (Edges G)) (H : Edges G)
    (ht : G.treeFor T) (hu : G.reference T r U) (hf : G.integral H) :
    ((1-alpha h)*G.familyPrice T U*G.h T (thinness h) U : ℚ) ≤ G.z (G.incidence H) := by
  classical
  obtain ⟨W,hw,hcovers,hW⟩ := shadows_of_purchase G T H ht hf
  obtain ⟨blocks,hcover,hblock,hdisj,hleft⟩ := decomposition G h hh hh' T r U W ht hu hw hcovers
  have hp := price_from_partition G h T r hh hh' U W hu blocks hcover
    (fun C hc => (hblock C hc).2) hdisj hleft
  have hsub : G.price (H \ T) ≤ G.price H :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun e _ _ => G.nonneg e)
  rw [z_incidence]
  exact_mod_cast hp.trans (hW.trans hsub)

end WeightedECSS
