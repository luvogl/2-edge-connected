module

public import Solution.Exchanges.Marks
import Solution.Graph.CutSums
import Mathlib.Tactic

/-! Bound expensive arcs entering the marked region by counting the
components of the outcome it meets, then charging its local defects. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph

variable (G : Graph)

theorem marked_components_card (A B : Edges G) {L Q : Finset (Shore G)}
    (hL : L ⊆ G.components A) (hQ : Q ⊆ G.components B)
    (hmeet : ∀ C ∈ Q, ∃ M ∈ L, (C ∩ M).Nonempty) :
    Q.card ≤ L.card + ((G.components B).card - (G.components (A ∪ B)).card) := by
  let W := G.components (A ∪ B)
  have hA : A ⊆ A ∪ B := subset_union_left
  have hB : B ⊆ A ∪ B := subset_union_right
  have hlocal (J : Shore G) (hJ : J ∈ W) :
      (G.subcomponents B J ∩ Q).card ≤ (G.subcomponents A J ∩ L).card +
        ((G.subcomponents B J).card - 1) := by
    by_cases h : (G.subcomponents B J ∩ Q).Nonempty
    · obtain ⟨C,hC⟩ := h
      obtain ⟨hCJ,hCQ⟩ := mem_inter.mp hC
      obtain ⟨M,hML,v,hv⟩ := hmeet C hCQ
      have hMA := hL hML
      rw [← G.subcomponents_partition hA] at hMA
      obtain ⟨J',hJ',hMJ'⟩ := mem_biUnion.mp hMA
      have hvJ := (mem_filter.mp hCJ).2 (mem_inter.mp hv).1
      have hvJ' := (mem_filter.mp hMJ').2 (mem_inter.mp hv).2
      have he : J' = J := by
        by_contra hn
        exact disjoint_left.mp (G.components_disjoint _ J' hJ' J hJ hn) hvJ' hvJ
      have hpos : 0 < (G.subcomponents A J ∩ L).card :=
        card_pos.mpr ⟨M,mem_inter.mpr ⟨he ▸ hMJ',hML⟩⟩
      have hcnt : (G.subcomponents B J ∩ Q).card ≤ (G.subcomponents B J).card :=
        card_le_card inter_subset_left
      omega
    · simp [not_nonempty_iff_eq_empty.mp h]
  calc
    Q.card = ∑ J ∈ W, (G.subcomponents B J ∩ Q).card := (G.sum_selected_subcomponents hB hQ).symm
    _ ≤ _ := sum_le_sum hlocal
    _ = _ := by rw [sum_add_distrib,G.sum_selected_subcomponents hA hL,G.sum_subcomponents_excess hB]

theorem sum_component_sizes (A : Edges G) : (∑ C ∈ G.components A, C.card) = G.n := by
  calc
    _ = ((G.components A).biUnion id).card := (card_biUnion (t := id)
      (fun X hX Y hY hne => G.components_disjoint A X hX Y hY hne)).symm
    _ = _ := by rw [G.components_biUnion]; simp

theorem sum_internal_arc_components (A : Arcs G) :
    (∑ C ∈ G.components (G.proj A), (A ∩ G.insideArcs C).card) = A.card := by
  have hpart : (G.components (G.proj A)).biUnion (fun C => A ∩ G.insideArcs C) = A := by
    ext a
    refine ⟨fun h => ?_,fun ha => ?_⟩
    · obtain ⟨C,hC,h⟩ := mem_biUnion.mp h
      exact (mem_inter.mp h).1
    · let u := (G.ends a.1).1
      exact mem_biUnion.mpr ⟨G.component (G.proj A) u,(mem_components_iff G _ _).mpr ⟨u,rfl⟩,
        mem_inter.mpr ⟨ha,(G.mem_insideArcs_iff a _).mpr
          ⟨(mem_component_iff G _ _ _).mpr (joined_refl G _ _),
            (mem_component_iff G _ _ _).mpr (joined_of_mem G (mem_image_of_mem Prod.fst ha))⟩⟩⟩
  have hdis : (↑(G.components (G.proj A)) : Set (Shore G)).PairwiseDisjoint
      (fun C => A ∩ G.insideArcs C) := by
    intro X hX Y hY hne
    apply disjoint_left.mpr
    intro a ha hb
    exact disjoint_left.mp (G.components_disjoint _ X hX Y hY hne)
      ((G.mem_insideArcs_iff a X).mp (mem_inter.mp ha).2).1
      ((G.mem_insideArcs_iff a Y).mp (mem_inter.mp hb).2).1
  rw [← card_biUnion hdis,hpart]

@[expose] def expensiveHeads (Y : Arcs G) (s : ℝ) (C : Shore G) : Arcs G :=
  (Y \ G.cheapArcs Y s) ∩ G.headIn C

@[expose] def internalDefect (Y : Arcs G) (s : ℝ) (C : Shore G) : ℕ :=
  2 * (C.card - 1) - (G.cheapArcs Y s ∩ G.insideArcs C).card

theorem internalDefect_card_le {r : V G} {Y : Arcs G} (hY : G.packing r Y)
    (s : ℝ) (C : Shore G) (hC : C.Nonempty) :
    (G.cheapArcs Y s ∩ G.insideArcs C).card ≤ 2 * (C.card - 1) :=
  (card_le_card (inter_subset_inter (G.cheapArcs_subset Y s) Subset.rfl)).trans
    (G.twoForests_internal_card (G.packing_twoForests hY) C hC)

theorem sum_internalDefect {r : V G} {Y : Arcs G} (hY : G.packing r Y) (s : ℝ) :
    (∑ C ∈ G.priceParts Y s, (G.internalDefect Y s C : ℝ)) = G.defect Y s := by
  let A := G.cheapArcs Y s
  let B := G.components (G.proj A)
  have hc : ∑ C ∈ B, C.card = G.n := G.sum_component_sizes _
  have hn := G.components_card_le_vertices (G.proj A)
  have hi := G.sum_internal_arc_components A
  change (∑ C ∈ B, (G.internalDefect Y s C : ℝ)) = 2 * ((G.n - B.card : ℕ) : ℝ) - A.card
  calc
    _ = ∑ C ∈ B, (2 * ((C.card : ℝ) - 1) - (A ∩ G.insideArcs C).card) := by
      apply sum_congr rfl
      intro C hC
      have hne := G.components_nonempty _ hC
      rw [internalDefect,Nat.cast_sub (G.internalDefect_card_le hY s C hne),Nat.cast_mul,
        Nat.cast_sub (card_pos.mpr hne)]
      norm_num
      rfl
    _ = _ := by
      rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,hi,hc,
        Nat.cast_sub hn,sum_const,nsmul_eq_mul,mul_one]

theorem expensiveHeads_card_le {r : V G} {Y : Arcs G} (hY : G.packing r Y) (s : ℝ)
    {C : Shore G} (hC : C ∈ G.priceParts Y s) :
    (G.expensiveHeads Y s C).card ≤ 2 + G.internalDefect Y s C := by
  let A := G.cheapArcs Y s
  have hcut : G.cut (G.proj A) C = ∅ := by
    obtain ⟨u,rfl⟩ := (mem_components_iff G _ _).mp hC
    exact G.cut_component _ _
  have hi : A ∩ G.headIn C = A ∩ G.insideArcs C := by
    ext a
    simp only [mem_inter,insideArcs,headIn,mem_filter,mem_univ,true_and]
    have hn (ha : a ∈ A) := (cut_eq_empty_iff G _ _).mp hcut _ (mem_image_of_mem Prod.fst ha)
    constructor
    · rintro ⟨ha,hh⟩
      refine ⟨ha,?_,hh⟩
      obtain ⟨e,b⟩ := a
      cases b
      · exact (hn ha).mpr hh
      · exact (hn ha).mp hh
    · exact fun ⟨ha,_,hh⟩ => ⟨ha,hh⟩
  have hsplit : Y ∩ G.headIn C = (A ∩ G.insideArcs C) ∪ G.expensiveHeads Y s C := by
    rw [← hi]
    ext a
    simp only [expensiveHeads,mem_inter,mem_union,mem_sdiff]
    have hs : a ∈ A → a ∈ Y := fun h => G.cheapArcs_subset Y s h
    tauto
  have hdis : Disjoint (A ∩ G.insideArcs C) (G.expensiveHeads Y s C) := by
    apply disjoint_left.mpr
    intro a ha hb
    exact (mem_sdiff.mp (mem_inter.mp hb).1).2 (mem_inter.mp ha).1
  have hcard := G.card_headIn Y C
  rw [hsplit,card_union_of_disjoint hdis] at hcard
  change (G.cheapArcs Y s ∩ G.insideArcs C).card + (G.expensiveHeads Y s C).card =
    ∑ v ∈ C, (Y ∩ G.heads v).card at hcard
  have hsum : (∑ v ∈ C, (Y ∩ G.heads v).card) ≤ C.card * 2 := by
    calc
      _ ≤ ∑ _ ∈ C, (2 : ℕ) := sum_le_sum (fun v _ => by rw [G.packing_heads hY]; split <;> omega)
      _ = _ := by simp
  have hne := card_pos.mpr (G.components_nonempty (G.proj A) hC)
  unfold internalDefect
  omega

theorem expensiveHeads_union_le {r : V G} {Y : Arcs G} (hY : G.packing r Y) (s : ℝ)
    {Q : Finset (Shore G)} (hQ : Q ⊆ G.priceParts Y s) :
    ((Q.biUnion (G.expensiveHeads Y s)).card : ℝ) ≤ 2 * (Q.card : ℝ) + G.defect Y s := by
  have hdis : (↑Q : Set (Shore G)).PairwiseDisjoint (G.expensiveHeads Y s) := by
    intro C hC T hT hne
    apply disjoint_left.mpr
    intro a ha hb
    exact disjoint_left.mp (G.components_disjoint _ C (hQ hC) T (hQ hT) hne)
      (mem_filter.mp (mem_inter.mp ha).2).2 (mem_filter.mp (mem_inter.mp hb).2).2
  rw [card_biUnion hdis,Nat.cast_sum,← G.sum_internalDefect hY s]
  calc
    _ ≤ ∑ C ∈ Q, (2 + (G.internalDefect Y s C : ℝ)) := sum_le_sum fun C hC => by
      exact_mod_cast G.expensiveHeads_card_le hY s (hQ hC)
    _ = 2 * (Q.card : ℝ) + ∑ C ∈ Q, (G.internalDefect Y s C : ℝ) := by
      simp [sum_add_distrib,mul_comm]
    _ ≤ _ := add_le_add_right
      (sum_le_sum_of_subset_of_nonneg hQ (fun C _ _ => Nat.cast_nonneg _)) _

end Graph
end WeightedECSS
