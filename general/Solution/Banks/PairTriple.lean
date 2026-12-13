module

public import Solution.Graph.CutSums
import Solution.Relaxation.IntegralPoints
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Cut accounting for the complementary-bank graph. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace WeightedECSS
open Graph

/-- Each bank deficit is nonnegative. Pairs and triples of children have
a proper union, so their boundary contributes at least two units of mass. -/
theorem pair_triple_bounds (G : Graph) (F X R : Edges G) (C : Shore G)
    (U : Finset (Shore G)) (x : Point G) (h : G.bankInstance F X R C U x) :
    let Y := G.complementaryLabels F X U
    (∀ D ∈ G.bankChildren F C, 0 ≤ G.bankDeficit Y x D) ∧
    ∀ B ⊆ G.bankChildren F C, B.card = 2 ∨ B.card = 3 →
      G.mass x (G.internal Y (B.biUnion id)) ≤
        (B.card : ℝ) - 1 + ∑ D ∈ B, G.childSlack x D := by
  classical
  let Y := G.complementaryLabels F X U
  have hc : G.bankChildren F C ⊆ G.components F := filter_subset _ _
  have hx := h.2.2.2.2.2.2.2.2.2.2.1
  have hcuts := h.2.2.2.2.2.2.2.2.2.2.2
  have mass_mono {A B : Edges G} (hAB : A ⊆ B) : G.mass x A ≤ G.mass x B :=
    sum_le_sum_of_subset_of_nonneg hAB fun e _ _ => hx e
  constructor
  · intro D _
    have hb := mass_mono (cut_mono G (subset_univ Y) D)
    unfold bankDeficit childSlack
    linarith
  · intro B hB hb
    let W := B.biUnion id
    have hcard : B.card < (G.bankChildren F C).card := by
      have hh := h.2.2.1
      omega
    obtain ⟨D,hD,hnD⟩ := exists_mem_notMem_of_card_lt_card hcard
    obtain ⟨v,hv⟩ := G.components_nonempty F (hc hD)
    have hproper : G.proper W := by
      constructor
      · have hbpos : 0 < B.card := by omega
        obtain ⟨D',hD'⟩ := card_pos.mp hbpos
        obtain ⟨v',hv'⟩ := G.components_nonempty F (hc (hB hD'))
        exact ⟨v',mem_biUnion.mpr ⟨D',hD',hv'⟩⟩
      · intro hall
        obtain ⟨D',hD',hv'⟩ := mem_biUnion.mp (show v ∈ W from hall ▸ mem_univ v)
        have hne : D ≠ D' := fun hh => hnD (hh ▸ hD')
        exact (disjoint_left.mp (G.components_disjoint F D (hc hD) D' (hc (hB hD')) hne)) hv hv'
    let P := G.crossingLabels F
    have hY : Y ⊆ P := by
      intro e he
      apply (mem_crossingLabels G F e).mpr
      refine h.2.2.2.1 e ?_
      exact (mem_filter.mp (mem_filter.mp he).1).1
    have hmass := mass_mono (filter_subset_filter _ hY :
      G.internal Y W ⊆ G.internal P W)
    change G.mass x (G.internal Y W) ≤ G.mass x (G.internal P W) at hmass
    have heq := G.sum_cut_blocks (G.components F) P (G.components_disjoint F)
      (G.crossingLabels_ends F) B (hB.trans hc) x
    rw [G.cut_crossingLabels F B (hB.trans hc)] at heq
    have ht : (∑ D ∈ B, G.mass x (G.cut P D)) =
        ∑ D ∈ B, G.mass x (G.cut univ D) :=
      sum_congr rfl fun D hD => congrArg (G.mass x) (G.cut_crossingLabels_component F D (hc (hB hD)))
    rw [ht] at heq
    have hs : (∑ D ∈ B, G.mass x (G.cut univ D)) =
        2 * ∑ D ∈ B, G.childSlack x D + 2 * (B.card : ℝ) := by
      have hcount : (∑ _ ∈ B, (2 : ℝ)) = 2 * (B.card : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
      rw [mul_sum, ← hcount, ← sum_add_distrib]
      apply sum_congr rfl
      intro D _
      unfold childSlack
      ring
    rw [hs] at heq
    have hl := hcuts W hproper
    change G.mass x (G.internal Y W) ≤ _
    change _ = 2 * G.mass x (G.internal P W) + G.mass x (G.cut univ W) at heq
    linarith

end WeightedECSS
