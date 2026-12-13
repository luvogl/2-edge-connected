module

public import Solution.Graph.ForestScan
public import Solution.Graph.CutSums
public import Solution.Optimization.PriceIntegral
import Solution.Relaxation.IntegralPoints
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-! A price-ordered forest scan minimizes tree cost and gives a lower
bound on the ordinary cut objective. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph

variable (G : Graph)

theorem joined_univ_of_boxed {x : Point G} (hx : G.boxed x) (u v : V G) :
    G.joined univ u v := by
  intro S hs
  have hp : G.proper S := ⟨⟨u,hs.1⟩, fun h => hs.2 (h.symm ▸ mem_univ v)⟩
  by_contra hn
  have h := hx.2 S hp
  rw [not_nonempty_iff_eq_empty.mp hn] at h
  norm_num [mass] at h

theorem components_eq_of_spans {A B : Edges G} (hAB : A ⊆ B)
    (hspan : ∀ e ∈ B, G.joined A (G.ends e).1 (G.ends e).2) :
    G.components A = G.components B := by
  have he : G.component A = G.component B := by
    funext u
    ext v
    exact (mem_component_iff G A u v).trans
      (Iff.trans ⟨joined_mono G hAB, joined_of_spans G hspan⟩ (mem_component_iff G B u v).symm)
  simp only [components, he]

theorem forest_card_le_of_spans {A B U : Edges G} (hA : G.forest A) (hB : G.forest B)
    (hAU : A ⊆ U) (hBU : B ⊆ U) (hBspan : ∀ e ∈ U, G.joined B (G.ends e).1 (G.ends e).2) :
    A.card ≤ B.card := by
  obtain ⟨T,hAT,hTU,hT,hspan⟩ := G.exists_spanning_forest_extension hA hAU
  have he := G.forest_card_of_spans hT hB hTU hBU (fun e he => hspan _ _ (joined_of_mem G he)) hBspan
  exact (card_le_card hAT).trans_eq he

private theorem scan_spans_price (d : Point G) (U A : Edges G) (l : List (E G))
    (hA : G.forest A)
    (hs : l.Pairwise fun e f => d e ≤ d f)
    (hcost : ∀ a ∈ A, ∀ e ∈ l, d a ≤ d e) :
    let T := l.foldl (G.forestScanStep U) A
    ∀ e ∈ l, e ∈ U → G.joined (T.filter fun a => d a ≤ d e) (G.ends e).1 (G.ends e).2 := by
  induction l generalizing A with
  | nil => simp
  | cons f l ih =>
    intro T e he hU
    let B := G.forestScanStep U A f
    obtain ⟨hAB,hsub,hB,hf⟩ := G.forestScanStep_spec U A f hA
    have hs' := List.pairwise_cons.mp hs
    have hstep : B ⊆ insert f A := by
      unfold B forestScanStep
      split
      · exact Subset.rfl
      · exact subset_insert _ _
    rcases List.mem_cons.mp he with rfl | he
    · have hBT := (G.forestScan_list U B l hB).1
      refine joined_mono G ?_ (hf hU)
      intro a ha
      apply mem_filter.mpr
      refine ⟨hBT ha, ?_⟩
      rcases mem_insert.mp (hstep ha) with rfl | ha
      · exact le_rfl
      · exact hcost a ha e (List.mem_cons_self ..)
    · apply ih B hB hs'.2 _ e he hU
      intro a ha b hb
      rcases mem_insert.mp (hstep ha) with rfl | ha
      · exact hs'.1 _ hb
      · exact hcost a ha b (List.mem_cons_of_mem _ hb)

/-- There is a single forest spanning the cheap labels at all thresholds. -/
theorem exists_price_spanning_forest (d : Point G) (U : Edges G) :
    ∃ T ⊆ U, G.forest T ∧ (∀ e ∈ U, G.joined T (G.ends e).1 (G.ends e).2) ∧
      ∀ w : ℝ, ∀ e ∈ U.filter (fun f => d f ≤ w),
        G.joined (T.filter fun f => d f ≤ w) (G.ends e).1 (G.ends e).2 := by
  let l := (U.sort (· ≤ ·)).mergeSort (fun e f => decide (d e ≤ d f))
  let T := l.foldl (G.forestScanStep U) ∅
  have hF : G.forest ∅ := by simp [forest]
  have hmem {e : E G} : e ∈ l ↔ e ∈ U :=
    List.mem_mergeSort.trans (mem_sort (· ≤ ·))
  obtain ⟨_,hTU,hT,hspan⟩ := G.forestScan_list U ∅ l hF
  refine ⟨T,by simpa only [empty_union] using hTU,hT,
    fun e he => hspan e (hmem.mpr he) he,?_⟩
  intro w e he
  obtain ⟨heU,hew⟩ := mem_filter.mp he
  have hsort : l.Pairwise fun e f => d e ≤ d f :=
    by
      have hh := List.pairwise_mergeSort (le := fun e f : E G => decide (d e ≤ d f))
        (fun a b c hab hbc => by simpa using
          (of_decide_eq_true hab).trans (of_decide_eq_true hbc))
        (fun a b => by simpa using le_total (d a) (d b)) (U.sort (· ≤ ·))
      simpa only [l, decide_eq_true_eq] using hh
  apply joined_mono G _ (G.scan_spans_price d U ∅ l hF hsort (by simp) e (hmem.mpr heU) heU)
  intro f hf
  obtain ⟨hfT,hfD⟩ := mem_filter.mp hf
  exact mem_filter.mpr ⟨hfT,hfD.trans hew⟩

theorem mass_crossingLabels_ge_components {x : Point G} (hx : G.boxed x) (A : Edges G) :
    ((G.components A).card - 1 : ℕ) ≤ G.mass x (G.crossingLabels A) := by
  classical
  let B := G.components A
  let P := G.crossingLabels A
  have hn := G.mass_nonneg (fun e => (hx.1 e).1) P
  by_cases hB : B.card ≤ 1
  · have he : B.card - 1 = 0 := Nat.sub_eq_zero_of_le hB
    change ((B.card - 1 : ℕ) : ℝ) ≤ _
    simpa only [he,Nat.cast_zero] using hn
  · have hproper (C : Shore G) (hC : C ∈ B) : G.proper C := by
      refine ⟨G.components_nonempty A hC, ?_⟩
      intro he
      have hB' : B ⊆ {C} := by
        intro D hD
        apply mem_singleton.mpr
        by_contra hne
        obtain ⟨v,hv⟩ := G.components_nonempty A hD
        exact (disjoint_left.mp (G.components_disjoint A D hD C hC hne)) hv
          (he.symm ▸ mem_univ _)
      exact hB ((card_le_card hB').trans_eq (card_singleton _))
    have h := G.sum_cut_blocks B P (G.components_disjoint A) (G.crossingLabels_ends A)
      B Subset.rfl x
    rw [components_biUnion] at h
    have hInt : G.internal P univ = P := by
      unfold internal
      simp
    rw [hInt,show G.cut P univ = ∅ by simp [cut], show G.mass x ∅ = 0 by simp [mass],
      add_zero] at h
    have hc : 2 * (B.card : ℝ) ≤ ∑ C ∈ B, G.mass x (G.cut P C) := by
      calc
        _ = ∑ _ ∈ B, (2 : ℝ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
        _ ≤ _ := sum_le_sum fun C hC => by
          change 2 ≤ G.mass x (G.cut (G.crossingLabels A) C)
          rw [G.cut_crossingLabels_component A C hC]
          exact hx.2 C (hproper C hC)
    change ((B.card - 1 : ℕ) : ℝ) ≤ G.mass x P
    have hs : ((B.card - 1 : ℕ) : ℝ) ≤ B.card := by exact_mod_cast Nat.sub_le B.card 1
    linarith

/- The positive-size hypothesis is used only for the component count of a tree. -/
theorem card_price_tail (d : Point G) {T U : Edges G} (hT : G.tree T) (hn : 0 < G.n)
    (hTU : T ⊆ U) (w : ℝ) (hspan : ∀ e ∈ U.filter (fun e => d e ≤ w),
      G.joined (T.filter fun e => d e ≤ w) (G.ends e).1 (G.ends e).2) :
    (T.filter fun e => w < d e).card = (G.components (U.filter fun e => d e ≤ w)).card - 1 := by
  have hc := G.forest_card (T.filter fun e => d e ≤ w)
    (G.forest_mono hT.1 (filter_subset _ _))
  rw [G.components_eq_of_spans (filter_subset_filter _ hTU) hspan] at hc
  have ht := G.tree_card hT hn
  have hs : (T.filter (fun e => w < d e)).card + (T.filter (fun e => d e ≤ w)).card = T.card := by
    simpa only [not_lt] using card_filter_add_card_filter_not (s := T) (fun e => w < d e)
  omega

theorem mass_priceIntegral (d : Point G) (A : Edges G) (P : Finset ℝ)
    (hP : ∀ w ∈ P, 0 ≤ w) (hA : ∀ e ∈ A, d e ∈ P) :
    G.mass d A = ∑ w ∈ P, (w - PriceIntegral.previous P 0 w) *
      ((A.filter fun f => PriceIntegral.previous P 0 w < d f).card : ℝ) := by
  simpa only [mass, mul_one, sum_const, nsmul_eq_mul] using
    PriceIntegral.sum_price_mul A d (fun _ => 1) P hP hA

/-- A spanning tree can be chosen to realize all cheap-edge ranks and to
minimize the objective over the allowed labels. -/
theorem exists_minimum_price_tree (U : Edges G) (d : Point G) (hd : ∀ e, 0 ≤ d e)
    (hn : 0 < G.n) (hU : ∀ u v, G.joined U u v) :
    ∃ T ⊆ U, G.tree T ∧ (∀ S ⊆ U, G.tree S → G.mass d T ≤ G.mass d S) ∧
      ∀ w : ℝ, (T.filter fun e => w < d e).card =
        (G.components (U.filter fun e => d e ≤ w)).card - 1 := by
  obtain ⟨T,hTU,hF,hspan,hprice⟩ := G.exists_price_spanning_forest d U
  have hT : G.tree T := ⟨hF, fun u v => joined_of_spans G hspan (hU u v)⟩
  have ht := G.tree_card hT hn
  refine ⟨T,hTU,hT,?_,fun w => G.card_price_tail d hT hn hTU w (hprice w)⟩
  intro S hSU hS
  have hs := G.tree_card hS hn
  let P := U.image d
  have hP : ∀ w ∈ P, 0 ≤ w := by
    intro w hw
    obtain ⟨e,_,rfl⟩ := mem_image.mp hw
    exact hd e
  rw [G.mass_priceIntegral d T P hP (fun e he => mem_image_of_mem _ (hTU he)),
    G.mass_priceIntegral d S P hP (fun e he => mem_image_of_mem _ (hSU he))]
  apply sum_le_sum
  intro w hw
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (PriceIntegral.previous_le P (hP w hw)))
  let t := PriceIntegral.previous P 0 w
  have hcards : (S.filter fun e => d e ≤ t).card ≤ (T.filter fun e => d e ≤ t).card :=
    G.forest_card_le_of_spans
      (G.forest_mono hS.1 (filter_subset _ _)) (G.forest_mono hF (filter_subset _ _))
      (filter_subset_filter _ hSU) (filter_subset_filter _ hTU) (hprice t)
  have heS : (S.filter (fun e => t < d e)).card + (S.filter (fun e => d e ≤ t)).card = S.card := by
    simpa only [not_lt] using card_filter_add_card_filter_not (s := S) (fun e => t < d e)
  have heT : (T.filter (fun e => t < d e)).card + (T.filter (fun e => d e ≤ t)).card = T.card := by
    simpa only [not_lt] using card_filter_add_card_filter_not (s := T) (fun e => t < d e)
  exact_mod_cast (show (T.filter fun e => t < d e).card ≤ (S.filter fun e => t < d e).card by omega)

theorem mass_price_tail_ge_components {x : Point G} (hx : G.boxed x) (d : Point G) (w : ℝ) :
    (((G.components (univ.filter fun e => d e ≤ w)).card - 1 : ℕ) : ℝ) ≤
      G.mass x (univ.filter fun e => w < d e) := by
  apply (G.mass_crossingLabels_ge_components hx _).trans
  apply sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => (hx.1 e).1)
  intro e he
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra! h
  exact (mem_crossingLabels G _ _).mp he (joined_of_mem G (mem_filter.mpr ⟨mem_univ _,h⟩))

end Graph

open Graph

/-- An ordinary guide puts at least as much price above each threshold as
the cheapest spanning tree does. -/
theorem spanning_tree_bound (G : Graph) (x : Point G) (hx : G.ordinary x)
    (d : Point G) (hd : ∀ e, 0 ≤ d e) :
    ∃ T, G.tree T ∧ (∀ S, G.tree S → G.mass d T ≤ G.mass d S) ∧
      G.mass d T ≤ ∑ e, d e * x e := by
  by_cases hn : 0 < G.n
  · obtain ⟨T,hTU,hT,hopt,htail⟩ :=
      G.exists_minimum_price_tree univ d hd hn (G.joined_univ_of_boxed hx.1)
    refine ⟨T,hT,fun S hS => hopt S (subset_univ _) hS,?_⟩
    let P := (univ : Edges G).image d
    have hP : ∀ w ∈ P, 0 ≤ w := by
      intro w hw
      obtain ⟨e,_,rfl⟩ := mem_image.mp hw
      exact hd e
    rw [G.mass_priceIntegral d T P hP (fun e _ => mem_image_of_mem _ (mem_univ e)),
      PriceIntegral.sum_price_mul univ d x P hP (fun e he => mem_image_of_mem _ he)]
    apply sum_le_sum
    intro w hw
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (PriceIntegral.previous_le P (hP w hw)))
    rw [htail]
    exact G.mass_price_tail_ge_components hx.1 d _
  · have hn' : G.n = 0 := by omega
    have hV : IsEmpty (V G) := ⟨fun v => by have := v.isLt; omega⟩
    have hE : IsEmpty (E G) := ⟨fun e => hV.false (G.ends e).1⟩
    have hu : (univ : Edges G) = ∅ := by
      ext e
      exact (hE.false e).elim
    refine ⟨∅,⟨by simp [forest],fun u _ => (hV.false u).elim⟩, ?_, ?_⟩
    · intro S _
      have hS : S = ∅ := subset_empty.mp (hu ▸ subset_univ S)
      rw [hS]
    · simp [mass]

end WeightedECSS
