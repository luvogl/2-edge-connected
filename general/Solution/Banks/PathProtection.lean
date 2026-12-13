module

public import Solution.Graph.RobustConnectivity
import Solution.Graph.ForestPaths
import Solution.Paths.PruneConditions
import Mathlib.Tactic

/-! A protected connection between the ends of a forest path protects the whole path. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem robust_of_protected_route {A B : Edges G} {u v : V G} (h : G.joined B u v)
    (hB : ∀ e ∈ B, G.protectedLabel A e) : G.robust A u v := by
  intro S hS
  obtain ⟨e,he⟩ := h S hS
  exact G.robust_crossing_cut (hB e ((G.mem_cut_iff _ _ _).mp he).1) ((G.mem_cut_iff _ _ _).mp he).2

theorem protected_forest_path {A P : Edges G} (hPA : P ⊆ A) {r s : V G} (h : G.robust A r s)
    {e : E G} (he : e ∈ G.path P r s) : G.protectedLabel A e := by
  obtain ⟨heP,hJ,hNo⟩ := mem_filter.mp he
  apply (G.robust_ends_iff_not_bridge (hPA heP)).mpr
  intro hb
  exact hNo (G.joined_erase_of_common_bridge hPA heP hb hJ (((G.robust_iff_erase A r s).mp h).2 e (hPA heP)))

theorem protected_forest_path_by_insert {A P : Edges G} (hPA : P ⊆ A) {f : E G}
    (h : G.joined P (G.ends f).1 (G.ends f).2) (hf : f ∉ P)
    {e : E G} (he : e ∈ G.path P (G.ends f).1 (G.ends f).2) : G.protectedLabel (insert f A) e := by
  have hr : G.protectedLabel (insert f A) f := by
    apply (G.robust_ends_iff_not_bridge (mem_insert_self _ _)).mpr
    intro hb
    have hSub : P ⊆ (insert f A).erase f :=
      fun g hg => mem_erase.mpr ⟨fun hEq => hf (hEq ▸ hg),mem_insert_of_mem (hPA hg)⟩
    exact hb.2 (G.joined_mono hSub h)
  exact G.protected_forest_path (hPA.trans (subset_insert _ _)) hr he

theorem robust_along_forest_path {A P : Edges G} (hPA : P ⊆ A) {r s v : V G}
    (h : G.robust A r s) (hV : G.joined (G.path P r s) r v) : G.robust A r v :=
  G.robust_of_protected_route hV (fun _ he => G.protected_forest_path hPA h he)

end WeightedECSS.Graph
