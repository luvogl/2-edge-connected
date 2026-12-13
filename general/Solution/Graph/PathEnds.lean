module

public import Solution.Graph.PathComponents
import Solution.Graph.Connectivity
import Solution.Graph.ComponentEdges
import Solution.Graph.ComponentRootedPaths
import Solution.Graph.CutSums
import Solution.Graph.ForestPaths
import Solution.Graph.RobustConnectivity
import Mathlib.Tactic

/-! The two terminal vertices of a path lie on opposite sides of its single-edge cuts. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem componentEdges_eq_internal {F : Edges G} {D : Shore G} (hD : D ∈ G.components F) :
    G.componentEdges F D = G.internal F D := by
  ext e
  rw [mem_componentEdges,internal,mem_filter]
  exact ⟨fun ⟨he,h⟩ => ⟨he,h,(G.componentEnds hD he).mp h⟩,fun h => ⟨h.1,h.2.1⟩⟩

theorem joined_in_component {F : Edges G} {D : Shore G} (hD : D ∈ G.components F)
    {u v : V G} (hu : u ∈ D) (hv : v ∈ D) : G.joined F u v :=
  G.joined_mono (fun _ he => (G.mem_componentEdges.mp he).1) (G.joined_componentEdges_of_mem hD hu hv)

theorem component_of_componentEdges {F : Edges G} {D : Shore G} (hD : D ∈ G.components F) :
    D ∈ G.components (G.componentEdges F D) := by
  obtain ⟨u,hu⟩ := G.components_nonempty _ hD
  refine (G.mem_components_iff _ _).mpr ⟨u,?_⟩
  ext v
  rw [G.mem_component_iff]
  exact ⟨fun h => (G.component_eq_of_mem hD hu) ▸ (G.mem_component_iff _ _ _).mpr
    (G.joined_mono (fun _ he => (G.mem_componentEdges.mp he).1) h),fun hv => G.joined_componentEdges_of_mem hD hu hv⟩

theorem componentEdges_paths {F : Edges G} (hF : G.forest F) {D : Shore G} (hD : D ∈ G.components F)
    (hdeg : ∀ u ∈ D, G.degree F u ≤ 2) : G.paths (G.componentEdges F D) := by
  refine ⟨G.forest_mono hF (fun _ he => (G.mem_componentEdges.mp he).1),fun u => ?_⟩
  rw [G.degree_componentEdges hD]
  by_cases hu : u ∈ D <;> simp [hu,hdeg]

theorem path_component_terminals {F : Edges G} (hF : G.forest F) {D : Shore G} (hD : D ∈ G.components F)
    (hdeg : ∀ u ∈ D, G.degree F u ≤ 2) {u v : V G} (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v)
    (hdu : G.degree F u ≤ 1) (hdv : G.degree F v ≤ 1) : G.path F u v = G.componentEdges F D := by
  let Z := G.componentEdges F D
  have hZ := G.componentEdges_paths hF hD hdeg
  have hDZ := G.component_of_componentEdges hD
  have hZZ : G.componentEdges Z D = Z := by
    ext e
    rw [G.mem_componentEdges]
    exact ⟨And.left,fun he => ⟨he,(G.mem_componentEdges.mp he).2⟩⟩
  have hUV := G.joined_componentEdges_of_mem hD hu hv
  have hn : Z.Nonempty := (hUV {u} ⟨mem_singleton_self _,by simp [Ne.symm huv]⟩).mono
    (fun e he => (G.mem_cut_iff _ _ _).mp he |>.1)
  have hdU : G.degree Z u = 1 := by
    have hpos : 0 < G.degree Z u := card_pos.mpr (hUV {u} ⟨mem_singleton_self _,by simp [Ne.symm huv]⟩)
    rw [G.degree_componentEdges hD,if_pos hu] at hpos ⊢
    omega
  have hdV : G.degree Z v = 1 := by
    have hpos : 0 < G.degree Z v := card_pos.mpr (G.joined_symm hUV {v} ⟨mem_singleton_self _,by simp [huv]⟩)
    rw [G.degree_componentEdges hD,if_pos hv] at hpos ⊢
    omega
  obtain ⟨p,hp,q,hq,hpq,hdp,hdq,hpath⟩ := G.component_is_path hZ hDZ (hZZ.symm ▸ hn)
  rw [hZZ] at hpath
  have hface : D.filter (fun w => G.degree Z w = 1) = {u,v} := by
    apply eq_of_superset_of_card_ge
    · intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact mem_filter.mpr ⟨hu,hdU⟩
      · obtain rfl := mem_singleton.mp hw
        exact mem_filter.mpr ⟨hv,hdV⟩
    · rw [card_pair huv,G.component_degree_one_count hZ hDZ (hZZ.symm ▸ hn)]
  have heP : p ∈ ({u,v} : Shore G) := hface ▸ mem_filter.mpr ⟨hp,hdp⟩
  have heQ : q ∈ ({u,v} : Shore G) := hface ▸ mem_filter.mpr ⟨hq,hdq⟩
  have hpath' : G.path Z u v = Z := by
    simp only [mem_insert,mem_singleton] at heP heQ
    rcases heP with rfl | rfl <;> rcases heQ with rfl | rfl
    · exact (hpq rfl).elim
    · exact hpath
    · rwa [G.path_symm]
    · exact (hpq rfl).elim
  exact (G.path_eq_of_forest_extension hZ.1 hF (fun _ he => (G.mem_componentEdges.mp he).1) hUV).symm.trans hpath'

theorem path_terminals_cross_singleton {F : Edges G} (hF : G.forest F) {D S : Shore G} (hD : D ∈ G.components F)
    (hdeg : ∀ u ∈ D, G.degree F u ≤ 2) {u v : V G} (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v)
    (hdu : G.degree F u ≤ 1) (hdv : G.degree F v ≤ 1) {f : E G}
    (hf : G.cut F S = {f}) (hfD : f ∈ G.componentEdges F D) : ¬ (u ∈ S ↔ v ∈ S) := by
  have heq := G.path_component_terminals hF hD hdeg hu hv huv hdu hdv
  have hh := (mem_filter.mp (heq.symm ▸ hfD)).2.2
  exact fun hs => hh ((G.joined_erase_iff_of_singleton_cut hf (G.joined_in_component hD hu hv)).mpr hs)

end WeightedECSS.Graph
