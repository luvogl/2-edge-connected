module

public import Solution.Ascending.MergerBanks
public import Solution.Banks.ScopedCertificate
import Solution.Graph.Connectivity
import Solution.Graph.ComponentEdges
import Solution.Graph.ForestPaths
import Solution.Graph.PathEnds
import Solution.Parameters
import Mathlib.Tactic

/-! Restrict the working quotient to the parent for the path and cycle purchase. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb.Merger

variable (c : Merger)

theorem scope_pos : 0 < c.scope.card := by
  obtain ⟨u,hu⟩ := c.G.components_nonempty _ c.large.1
  exact card_pos.mpr ⟨c.vertex u,(c.in_scope u).mpr hu⟩

@[reducible, expose] def scopedGraph : Graph := c.Q.shoreGraph c.scope c.scope_pos

abbrev scopedForest := c.Q.internal c.old c.scope
abbrev project := c.Q.projectShore c.scope
abbrev scopedEligible := c.eligible.image c.project
abbrev projectVertex := c.Q.shoreIndex c.scope c.scope_pos

theorem scopedForest_supported : c.scopedForest ⊆ c.Q.internal univ c.scope := filter_subset_filter _ (subset_univ _)

theorem scope_old_flat : c.Q.cut c.old c.scope = ∅ := by
  rw [c.a.workingGraph_cut c.n_pos _ c.parent_flat]
  have h := c.a.working_parent_flat c.ready.1 c.pre c.large.1
  exact subset_empty.mp ((c.G.cut_mono (c.a.workingForest_subset c.i c.A) c.C).trans_eq h)

theorem scope_child_joined {u v : V c.Q} (hu : u ∈ c.scope) :
    c.Q.joined c.scopedForest u v ↔ c.Q.joined c.old u v := by
  refine ⟨c.Q.joined_mono (filter_subset _ _),fun h => ?_⟩
  let D := c.Q.component c.old u
  have hD : D ∈ c.Q.components c.old := (c.Q.mem_components_iff _ _).mpr ⟨u,rfl⟩
  have hSub : D ⊆ c.scope := fun w hw =>
    ((c.Q.joined_iff _ _ _).mp ((c.Q.mem_component_iff _ _ _).mp hw) _ c.scope_old_flat).mp hu
  have hI : c.Q.componentEdges c.old D ⊆ c.scopedForest := by
    intro e he
    obtain ⟨hF,hL⟩ := c.Q.mem_componentEdges.mp he
    exact mem_filter.mpr ⟨hF,hSub hL,hSub ((c.Q.componentEnds hD hF).mp hL)⟩
  exact c.Q.joined_mono hI (c.Q.joined_componentEdges_of_mem hD ((c.Q.mem_component_iff _ _ _).mpr
    (c.Q.joined_refl _ _)) ((c.Q.mem_component_iff _ _ _).mpr h))

theorem scoped_component_eq {u : V c.Q} (hu : u ∈ c.scope) : c.Q.component c.scopedForest u = c.Q.component c.old u := by
  ext v
  rw [c.Q.mem_component_iff,c.Q.mem_component_iff,c.scope_child_joined hu]

theorem scoped_children_eq : c.Q.bankChildren c.scopedForest c.scope = c.Q.bankChildren c.old c.scope := by
  ext D
  constructor
  · intro hD
    obtain ⟨hD,hsub⟩ := mem_filter.mp hD
    obtain ⟨u,hu⟩ := c.Q.components_nonempty _ hD
    exact mem_filter.mpr ⟨(c.Q.mem_components_iff _ _).mpr ⟨u,
      (c.scoped_component_eq (hsub hu)).symm.trans (c.Q.component_eq_of_mem hD hu)⟩,hsub⟩
  · intro hD
    obtain ⟨hD,hsub⟩ := mem_filter.mp hD
    obtain ⟨u,hu⟩ := c.Q.components_nonempty _ hD
    exact mem_filter.mpr ⟨(c.Q.mem_components_iff _ _).mpr ⟨u,
      (c.scoped_component_eq (hsub hu)).trans (c.Q.component_eq_of_mem hD hu)⟩,hsub⟩

theorem scoped_count : (c.scopedGraph.components c.scopedForest).card = c.kids.card := by
  rw [c.Q.shoreGraph_components_card c.scope c.scope_pos c.scopedForest_supported,c.scoped_children_eq,c.children_count]

theorem scopedForest_forest : c.scopedGraph.forest c.scopedForest :=
  (c.Q.shoreGraph_forest c.scope c.scope_pos c.scopedForest_supported).mpr (c.Q.forest_mono c.forest (filter_subset _ _))

theorem scoped_between : c.scopedGraph.betweenChildren c.scopedForest c.X := by
  intro e he h
  obtain ⟨hu,hv⟩ := (mem_filter.mp (c.external_supported he)).2
  exact c.external_between e he (c.Q.joined_mono (filter_subset _ _)
    ((c.Q.shoreGraph_joined c.scope c.scope_pos c.scopedForest_supported hu hv).mp h))

theorem scope_degree (u : V c.Q) (hu : u ∈ c.scope) : c.Q.degree c.scopedForest u = c.Q.degree c.old u := by
  have hcut : c.Q.cut c.scopedForest {u} = c.Q.cut c.old {u} := by
    ext e
    simp only [mem_cut_iff,internal,mem_filter,mem_singleton]
    refine ⟨fun ⟨h,hc⟩ => ⟨h.1,hc⟩,fun ⟨he,hc⟩ => ?_⟩
    have hscope := (c.Q.cut_eq_empty_iff _ _).mp c.scope_old_flat e he
    by_cases h : (c.Q.ends e).1 = u
    · have hU : (c.Q.ends e).1 ∈ c.scope := by rw [h]; exact hu
      exact ⟨⟨he,hU,hscope.mp hU⟩,hc⟩
    · have h' : (c.Q.ends e).2 = u := by by_contra hn; exact hc (iff_of_false h hn)
      have hU : (c.Q.ends e).2 ∈ c.scope := by rw [h']; exact hu
      exact ⟨⟨he,hscope.mpr hU,hU⟩,hc⟩
  exact congrArg Finset.card hcut

theorem cut_scoped {K : Edges c.G} (hK : K ⊆ c.Q.internal univ c.scope) (S : Shore c.Q) :
    c.scopedGraph.cut K (c.project S) = c.Q.cut K S := c.Q.shoreGraph_project_cut c.scope c.scope_pos hK S

theorem scoped_eligible_components : c.scopedEligible ⊆ c.scopedGraph.components c.scopedForest := by
  intro V hV
  obtain ⟨D,hD,rfl⟩ := mem_image.mp hV
  have hD' := c.eligible_subset hD
  rw [← c.scoped_children_eq] at hD'
  obtain ⟨hComp,hSub⟩ := mem_filter.mp hD'
  obtain ⟨u,hu⟩ := c.Q.components_nonempty _ hComp
  refine (c.scopedGraph.mem_components_iff _ _).mpr ⟨c.projectVertex u,?_⟩
  ext v
  simp only [projectShore,mem_filter,mem_univ,true_and]
  rw [← c.Q.component_eq_of_mem hComp hu,c.Q.mem_component_iff,c.scopedGraph.mem_component_iff]
  conv_lhs => rw [← c.Q.shoreIndex_shoreVertex c.scope c.scope_pos v]
  exact c.Q.shoreGraph_joined c.scope c.scope_pos c.scopedForest_supported (hSub hu) (c.Q.shoreVertex_mem c.scope v)

theorem scoped_eligible_splits {R : Edges c.G} (hR : c.Splits R) (D : Shore c.scopedGraph) (hD : D ∈ c.scopedEligible) :
    c.scopedGraph.internal R D = ∅ := by
  obtain ⟨W,hW,rfl⟩ := mem_image.mp hD
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨he,hL,hR'⟩ := mem_filter.mp he
  have hend := (mem_filter.mp (c.split_support hR he)).2
  have move (u : V c.Q) (hu : u ∈ c.scope) (h : c.projectVertex u ∈ c.project W) : u ∈ W := by
    have ht := (mem_filter.mp h).2
    rwa [c.Q.shoreVertex_shoreIndex c.scope c.scope_pos hu] at ht
  have hI : e ∈ c.Q.internal R W := mem_filter.mpr ⟨he,move _ hend.1 hL,move _ hend.2 hR'⟩
  exact notMem_empty e (c.split_eligible hR hW ▸ hI)

theorem scoped_split_paths {R : Edges c.G} (hR : c.Splits R) : c.scopedGraph.paths (c.scopedForest \ R) := by
  refine ⟨c.scopedGraph.forest_mono c.scopedForest_forest sdiff_subset,fun v => ?_⟩
  let u := c.Q.shoreVertex c.scope v
  have hu : u ∈ c.scope := c.Q.shoreVertex_mem c.scope v
  have hsub : c.scopedForest \ R ⊆ c.Q.internal univ c.scope := sdiff_subset.trans c.scopedForest_supported
  rw [← c.Q.shoreIndex_shoreVertex c.scope c.scope_pos v,c.Q.shoreGraph_degree c.scope c.scope_pos hsub hu]
  exact (c.Q.degree_mono (sdiff_subset_sdiff_left R (filter_subset _ _)) u).trans (c.split_degree hR hu)

end WeightedECSS.Graph.Climb.Merger
