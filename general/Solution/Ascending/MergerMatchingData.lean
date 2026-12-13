module

public import Solution.Ascending.MergerPathData
import Solution.Graph.Connectivity
import Solution.Graph.ComponentEdges
import Solution.Graph.ForestPaths
import Mathlib.Tactic

/-! Project a terminal matching to a provisional selection on the scoped working graph. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb.Merger

variable (c : Merger)

structure Matching (J : Edges c.G) : Prop where
  labels : J ⊆ c.a.candidates c.i c.A c.C
  slots : ∀ B ∈ c.a.candidateBlocks c.i c.A c.C, (c.G.cut J B).card ≤ terminalDemandAt c.A B

theorem matching_of_terminal {T : Terminal c.G} {J : Edges c.G} (hT : c.a.terminalAt c.t c.i c.C T)
    (hJ : J ⊆ T.labels) (hDegree : ∀ B ∈ T.blocks, (c.G.cut J B).card ≤ T.demand B) : c.Matching J := by
  refine ⟨hT.2.1 ▸ hJ,fun B hB => ?_⟩
  have hB' : B ∈ T.blocks := hT.1.symm ▸ hB
  simpa only [c.a.terminalAt_demand_eq hT hB'] using hDegree B hB'

theorem matching_subset {J : Edges c.G} (hJ : c.Matching J) : J ⊆ c.X := hJ.labels.trans (filter_subset _ _)

theorem matching_supported {J : Edges c.G} (hJ : c.Matching J) : J ⊆ c.Q.internal c.X c.eligibleShore := by
  intro e he
  obtain ⟨heX,hL,hR⟩ := mem_filter.mp (hJ.labels he)
  exact mem_filter.mpr ⟨heX,((c.candidates_end_iff _).mp hL).1,((c.candidates_end_iff _).mp hR).1⟩

theorem scoped_eligible_vertex (u : V c.Q) (hu : u ∈ c.scope) :
    c.projectVertex u ∈ c.scopedEligible.biUnion id ↔ u ∈ c.eligibleShore := by
  have eq (D : Shore c.Q) : c.projectVertex u ∈ c.project D ↔ u ∈ D := by
    simp only [projectShore,mem_filter,mem_univ,true_and,c.Q.shoreVertex_shoreIndex c.scope c.scope_pos hu]
  constructor
  · intro hm
    obtain ⟨B,hB,huB⟩ := mem_biUnion.mp hm
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hB
    exact mem_biUnion.mpr ⟨D,hD,(eq D).mp huB⟩
  · intro hm
    obtain ⟨D,hD,huD⟩ := mem_biUnion.mp hm
    exact mem_biUnion.mpr ⟨c.project D,mem_image.mpr ⟨D,hD,rfl⟩,(eq D).mpr huD⟩

theorem matching_block_mem {J : Edges c.G} (hJ : c.Matching J) {u : V c.G}
    (hcut : (c.G.cut J (c.G.component c.inside u)).Nonempty) : c.G.component c.inside u ∈ c.a.candidateBlocks c.i c.A c.C := by
  obtain ⟨e,he⟩ := hcut
  obtain ⟨heJ,hcross⟩ := (c.G.mem_cut_iff _ _ _).mp he
  have ht := (mem_filter.mp (hJ.labels heJ)).2
  have h (z : V c.G) (hz : z ∈ c.G.component c.inside u) (hsite : z ∈ (c.a.candidateBlocks c.i c.A c.C).biUnion id) :
      c.G.component c.inside u ∈ c.a.candidateBlocks c.i c.A c.C := by
    obtain ⟨B,hB,hzB⟩ := mem_biUnion.mp hsite
    obtain ⟨D,_,hB'⟩ := mem_biUnion.mp hB
    have hBComp := (mem_filter.mp (mem_filter.mp hB').1).1
    have hUComp : c.G.component c.inside u ∈ c.G.components c.inside := (c.G.mem_components_iff _ _).mpr ⟨u,rfl⟩
    have hEq := (c.G.component_eq_of_mem hBComp hzB).symm.trans (c.G.component_eq_of_mem hUComp hz)
    exact hEq ▸ hB
  by_cases heL : (c.G.ends e).1 ∈ c.G.component c.inside u
  · exact h _ heL ht.1
  · have heR : (c.G.ends e).2 ∈ c.G.component c.inside u := by by_contra hn; exact hcross (iff_of_false heL hn)
    exact h _ heR ht.2

theorem matching_degree {J R : Edges c.G} (hJ : c.Matching J) (hR : c.Splits R)
    {q : V c.Q} (hq : q ∈ c.scope) : c.Q.degree ((c.old \ R) ∪ J) q ≤ 2 := by
  obtain ⟨u,hu⟩ := c.G.denseComponent_surjective c.inside c.n_pos q
  change c.vertex u = q at hu
  have hScope : c.vertex u ∈ c.scope := hu.symm ▸ hq
  subst q
  let B := c.G.component c.inside u
  by_cases hcut : (c.G.cut J B).Nonempty
  · have hB := c.matching_block_mem hJ hcut
    obtain ⟨D,_,hTerm⟩ := mem_biUnion.mp hB
    have hcard := (mem_filter.mp hTerm).2
    change (c.G.cut c.A B).card ≤ 1 at hcard
    have hSlot := hJ.slots B hB
    have hAdd : (c.G.cut c.A B).card + (c.G.cut J B).card ≤ 2 := by
      unfold terminalDemandAt at hSlot
      by_cases hc : c.G.cut c.A B = ∅
      · rw [ite_eq_left hc] at hSlot
        rw [hc,card_empty,zero_add]
        exact hSlot
      · rw [ite_eq_right hc] at hSlot
        omega
    have hsum : c.Q.degree c.old (c.vertex u) + c.Q.degree J (c.vertex u) ≤ 2 := by
      rw [c.block_degree,show c.Q.degree J (c.vertex u) = (c.G.cut J B).card from congrArg Finset.card (c.cut_at_block J u)]
      exact hAdd
    have hLe : c.Q.degree (c.old ∪ J) (c.vertex u) ≤ c.Q.degree c.old (c.vertex u) + c.Q.degree J (c.vertex u) := by
      rw [degree,c.Q.cut_union]
      exact card_union_le _ _
    exact (c.Q.degree_mono (union_subset_union sdiff_subset Subset.rfl) _).trans (hLe.trans hsum)
  · have hc : c.Q.cut J {c.vertex u} = ∅ := (c.cut_at_block J u).trans (not_nonempty_iff_eq_empty.mp hcut)
    change (c.Q.cut ((c.old \ R) ∪ J) {c.vertex u}).card ≤ 2
    rw [c.Q.cut_union,hc,union_empty]
    exact c.split_degree hR hScope

theorem provisional {J R : Edges c.G} (hJ : c.Matching J) (hR : c.Splits R) :
    c.scopedGraph.provisional c.scopedForest c.X R J c.scopedEligible := by
  refine ⟨c.scopedForest_forest,c.scoped_between,c.split_support hR,c.scoped_split_paths hR,
    c.scoped_eligible_components,c.scoped_eligible_splits hR,?_,?_⟩
  · intro e he
    obtain ⟨heX,hL,hR⟩ := mem_filter.mp (c.matching_supported hJ he)
    obtain ⟨hL',hR'⟩ := (mem_filter.mp (c.external_supported heX)).2
    exact mem_filter.mpr ⟨heX,(c.scoped_eligible_vertex _ hL').mpr hL,(c.scoped_eligible_vertex _ hR').mpr hR⟩
  · intro v
    let u := c.Q.shoreVertex c.scope v
    have hu : u ∈ c.scope := c.Q.shoreVertex_mem c.scope v
    have hSub : (c.scopedForest \ R) ∪ J ⊆ c.Q.internal univ c.scope :=
      union_subset (sdiff_subset.trans c.scopedForest_supported) ((c.matching_subset hJ).trans c.external_supported)
    have hMono : (c.scopedForest \ R) ∪ J ⊆ (c.old \ R) ∪ J :=
      union_subset_union (sdiff_subset_sdiff_left R (filter_subset _ _)) Subset.rfl
    rw [← c.Q.shoreIndex_shoreVertex c.scope c.scope_pos v,c.Q.shoreGraph_degree c.scope c.scope_pos hSub hu]
    exact (c.Q.degree_mono hMono u).trans (c.matching_degree hJ hR hu)

end WeightedECSS.Graph.Climb.Merger
