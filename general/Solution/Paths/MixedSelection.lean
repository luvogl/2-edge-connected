module

public import Solution.Paths.BlockDefinitions
import Solution.Paths.BlockAccounting
import Solution.Paths.BlockExtremes
import Solution.Paths.MixedBlock
import Solution.Paths.QuotientBlocks
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Combine the local retained blocks and sum their budgets on the two classes of vertices. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem exists_mixed_links (P X : Edges G) (hp : G.paths P) (I : Groups G) (hI : I ⊆ G.components P)
    (hIs : ∀ D ∈ I, D.card = 1) :
    ∃ Y, G.retained P X Y ∧ Y.card ≤ 2 * I.card + 4 * (G.components P \ I).card := by
  let C := G.components P
  let blocks := C.powerset.filter (G.block P X)
  choose keep hk using fun B : blocks => G.exists_mixed_block hp hIs (mem_filter.mp B.property).2
  let Y := (univ : Finset blocks).biUnion keep
  have hsize : Y.card ≤ 2 * I.card + 4 * (C \ I).card := calc
    _ ≤ ∑ B : blocks, (keep B).card := card_biUnion_le
    _ ≤ ∑ B : blocks, (2*(B.val.card-1) + 2*((B.val \ I).card-1)) := sum_le_sum fun B _ => (hk B).2.1
    _ = 2 * (∑ B ∈ blocks, (B.card-1)) + 2 * (∑ B ∈ blocks, ((B \ I).card-1)) := by
      rw [sum_coe_sort blocks (fun B => 2*(B.card-1) + 2*((B \ I).card-1)),
        sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 2 * I.card + 4 * (C \ I).card := by
      have hAll := G.sum_block_sizes_le P X
      have hOpen := G.sum_block_marked_sizes_le P X (C \ I) sdiff_subset
      have heq (B : Groups G) (hB : B ∈ blocks) : (B ∩ (C \ I)).card - 1 = (B \ I).card - 1 := by
        have hs := ((mem_filter.mp hB).2).1
        rw [show B ∩ (C \ I) = B \ I by
          ext D
          simp only [mem_inter,mem_sdiff]
          exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hs h.1,h.2⟩⟩]
      change (∑ B ∈ blocks, ((B ∩ (C \ I)).card - 1)) ≤ (C \ I).card at hOpen
      rw [sum_congr rfl heq] at hOpen
      change (∑ B ∈ blocks, (B.card - 1)) ≤ C.card at hAll
      have hPartition : (C \ I).card + I.card = C.card := card_sdiff_add_card_eq_card hI
      omega
  refine ⟨Y,⟨?_,?_⟩,hsize⟩
  · intro e he
    obtain ⟨B,_,heB⟩ := mem_biUnion.mp he
    exact (hk B).1 heB
  · intro B hB
    let b : blocks := ⟨B,mem_filter.mpr ⟨mem_powerset.mpr hB.1,hB⟩⟩
    have hKY : keep b ⊆ Y := subset_biUnion_of_mem keep (mem_univ b)
    obtain ⟨hcore,hext,hbanks⟩ := (hk b).2.2
    refine ⟨⟨hcore.1,G.qConnected_mono hKY hcore.2.1,
      fun v hv => G.qConnected_mono hKY (hcore.2.2 v hv)⟩,
      fun v hv => G.extremes_mono hKY (hext v hv),?_⟩
    intro h₂ hcard
    exact (hbanks h₂ hcard).trans (card_le_card (filter_subset_filter _ hKY))

end WeightedECSS.Graph
