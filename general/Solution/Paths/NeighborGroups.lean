module

public import Solution.Paths.BlockDefinitions
import Solution.Paths.QuotientBlocks
import Solution.Paths.QuotientCycles

/-! Retained blocks preserve the neighbor groups and the extreme attachment positions. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

open Graph
variable (G : Graph)

private lemma positions_eq_of_neighbor_iff {X Y : Edges G} (hYX : Y ⊆ X)
    {v : Shore G} {A B : Groups G} (hvA : v ∉ A) (hvB : v ∉ B)
    (hAB : ∀ u, G.adjacent X v u → (u ∈ A ↔ u ∈ B)) :
    G.positions Y v A = G.positions Y v B := by
  classical
  have h (C D : Groups G) (hvC : v ∉ C)
      (hCD : ∀ u, G.adjacent X v u → u ∈ C → u ∈ D) :
      G.positions Y v C ⊆ G.positions Y v D := by
    intro a ha
    obtain ⟨_,hav,e,he,b,hb,hfar⟩ := mem_filter.mp ha
    obtain ⟨u,hu,hu'⟩ := mem_biUnion.mp hfar
    have hne : v ≠ u := fun heq => hvC (heq.symm ▸ hu)
    have hadj : G.adjacent X v u := ⟨hne,e,hYX he,b,hb.symm ▸ hav,hu'⟩
    exact mem_filter.mpr ⟨mem_univ _,hav,e,he,b,hb,mem_biUnion.mpr ⟨u,hCD u hadj hu,hu'⟩⟩
  exact Subset.antisymm (h A B hvA (fun u hu => (hAB u hu).mp))
    (h B A hvB (fun u hu => (hAB u hu).mpr))

/-- cl:groups -/
theorem neighbor_groups (P X Y : Edges G) (_hp : G.paths P) (_hx : X ⊆ G.exterior P) (hy : G.retained P X Y)
    (v : Shore G) (hv : v ∈ G.components P) (Z : Groups G) (hz : G.neighborGroup P X v Z) :
    (∃ B, G.block P X B ∧ v ∈ B ∧ ∀ u, G.adjacent X v u → u ∈ G.components P → (u ∈ Z ↔ u ∈ B)) ∧
    G.qConnected Y Z ∧ G.extremes P X Y v Z := by
  classical
  have hvZ : v ∉ Z := fun h => (mem_erase.mp (hz.1 h)).1 rfl
  obtain ⟨u,hu,hvu⟩ := hz.2.2.1
  have huP := (mem_erase.mp (hz.1 hu)).2
  obtain ⟨B,hB,hvB,huB⟩ := block_of_adjacent G hv huP hvu
  have part_in_group (D : Groups G) (hD : G.block P X D) {a : Shore G} (ha : a ∈ D) (haZ : a ∈ Z) :
      D.erase v ⊆ Z := by
    refine subset_closed_connected G hz.2.2.2 ?_ (qBlockCore_erase G hD.2.1 v) ?_
    · intro c hc
      exact mem_erase.mpr ⟨(mem_erase.mp hc).1,hD.1 (mem_erase.mp hc).2⟩
    · have hne := (mem_erase.mp (hz.1 haZ)).1
      exact ⟨a,mem_inter.mpr ⟨mem_erase.mpr ⟨hne,ha⟩,haZ⟩⟩
  have hBZ := part_in_group B hB huB hu
  have hmatch (w : Shore G) (hvw : G.adjacent X v w) : w ∈ Z ↔ w ∈ B := by
    refine ⟨fun hw => ?_, fun hw => hBZ (mem_erase.mpr ⟨Ne.symm hvw.1,hw⟩)⟩
    by_cases huw : u = w
    · exact huw ▸ huB
    obtain ⟨C,hCZ,hC,hvC,huC,hwC⟩ := cycle_core_through_neighbors G hz.2.1 hvZ hu hw huw hvu hvw
    have hCP : C ⊆ G.components P := hCZ.trans (insert_subset hv (hz.1.trans (erase_subset _ _)))
    have hBC : 2 ≤ (B ∩ C).card := by
      have hsub : ({v,u} : Groups G) ⊆ B ∩ C :=
        insert_subset (mem_inter.mpr ⟨hvB,hvC⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨huB,huC⟩))
      simpa [card_pair hvu.1] using card_le_card hsub
    have he := hB.2.2 (B ∪ C) (union_subset hB.1 hCP) subset_union_left (qBlockCore_union G hB.2.1 hC hBC)
    exact he.symm ▸ mem_union_right B hwC
  refine ⟨⟨B,hB,hvB,fun w hw _ => hmatch w hw⟩,?_,?_⟩
  · exact retained_connected_without G hy hz.1 hz.2.1 hz.2.2.2
  · have hmatch' (w : Shore G) (hw : G.adjacent X v w) : w ∈ Z ↔ w ∈ B.erase v := by
      exact ⟨fun h => mem_erase.mpr ⟨Ne.symm hw.1,(hmatch w hw).mp h⟩,
        fun h => (hmatch w hw).mpr (mem_erase.mp h).2⟩
    have hX := positions_eq_of_neighbor_iff G (Subset.rfl : X ⊆ X) hvZ (notMem_erase _ _) hmatch'
    have hY := positions_eq_of_neighbor_iff G hy.1 hvZ (notMem_erase _ _) hmatch'
    simpa only [extremes,hX,hY] using (hy.2 B hB).2.1 v hvB

end WeightedECSS
