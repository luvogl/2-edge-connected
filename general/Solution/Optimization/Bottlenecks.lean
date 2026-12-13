module

public import Solution.Graph.RootedPaths
import Solution.Graph.Connectivity
import Solution.Graph.ForestPaths
import Solution.Graph.RobustConnectivity
import Solution.Graph.SpanningForest
import Mathlib.Tactic

/-! A minimum-price tree realizes the lowest feasible bottleneck of
each pair of endpoints in its ambient graph. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph

variable (G : Graph)

theorem tree_swap {T : Edges G} (hT : G.tree T) {S : Shore G} {f e : E G}
    (hf : G.cut T S = {f}) (he : ¬ ((G.ends e).1 ∈ S ↔ (G.ends e).2 ∈ S)) :
    G.tree (insert e (T.erase f)) := by
  have hfT := ((mem_cut_iff G T S f).mp (hf ▸ mem_singleton_self f)).1
  have hno : ¬ G.joined (T.erase f) (G.ends e).1 (G.ends e).2 :=
    fun h => he ((joined_erase_iff_of_singleton_cut G hf (hT.2 _ _)).mp h)
  have heN : e ∉ T.erase f := fun h => hno (joined_of_mem G h)
  have ht := G.forest_insert (G.forest_mono hT.1 (erase_subset _ _)) hno
  have hc : (insert e (T.erase f)).card = T.card := by
    rw [card_insert_of_notMem heN,card_erase_add_one hfT]
  have hcomp := G.forest_card _ ht
  rw [hc,G.tree_card hT (by have := (G.ends e).1.isLt; omega)] at hcomp
  refine ⟨ht,fun u v => (component_eq_iff G _ _ _).mp ?_⟩
  apply card_le_one.mp (show (G.components (insert e (T.erase f))).card ≤ 1 by
    have := (G.ends e).1.isLt
    omega)
  · exact (mem_components_iff G _ _).mpr ⟨u,rfl⟩
  · exact (mem_components_iff G _ _).mpr ⟨v,rfl⟩

theorem bottleneck_le_of_route_le {T : Edges G} {e : E G} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ f ∈ G.route T e, (G.c f : ℝ) ≤ d) : (G.bottleneck T e : ℝ) ≤ d := by
  change (((insert 0 ((G.route T e).image G.c)).max' _) : ℝ) ≤ d
  have hw := max'_mem (insert 0 ((G.route T e).image G.c)) (insert_nonempty _ _)
  rcases mem_insert.mp hw with hh | hh
  · rw [hh]
    simpa using hd
  · obtain ⟨f,hf,he⟩ := mem_image.mp hh
    rw [← he]
    exact h f hf

theorem minimum_tree_bottleneck {A T : Edges G} (hTA : T ⊆ A) (hT : G.tree T)
    (hm : ∀ S ⊆ A, G.tree S → G.price T ≤ G.price S) {w : ℝ} (hw : 0 ≤ w)
    (e : E G) (hj : G.joined (A.filter fun f => (G.c f : ℝ) ≤ w) (G.ends e).1 (G.ends e).2) :
    (G.bottleneck T e : ℝ) ≤ w := by
  apply G.bottleneck_le_of_route_le hw
  intro f hf
  let S := G.rootedShore T (G.ends e).1 f
  obtain ⟨hfT,hfS⟩ := (mem_path_iff_crosses G hT (G.ends e).1 (G.ends e).1 (G.ends e).2 f).mp hf
  have hfcut := cut_rootedShore G hT (G.ends e).1 hfT
  have hsome : (G.cut (A.filter fun f => (G.c f : ℝ) ≤ w) S).Nonempty := by
    by_contra! h
    exact hfS ((joined_iff G _ _ _).mp hj S h)
  obtain ⟨g,hg⟩ := hsome
  obtain ⟨hg',hcross⟩ := (mem_cut_iff G _ S g).mp hg
  obtain ⟨hgA,hgw⟩ := mem_filter.mp hg'
  have hswap := G.tree_swap hT hfcut hcross
  have hcost := hm _ (insert_subset hgA ((erase_subset f T).trans hTA)) hswap
  have hgN : g ∉ T.erase f := by
    intro h
    have he := (mem_cut_iff G T S g).mpr ⟨(mem_erase.mp h).2,hcross⟩
    rw [hfcut,mem_singleton] at he
    exact (mem_erase.mp h).1 he
  have hfN := notMem_erase f T
  have hTinsert : G.price T = G.c f + G.price (T.erase f) := by
    rw [← insert_erase hfT,price,sum_insert hfN,erase_insert hfN]
    rfl
  rw [hTinsert,show G.price (insert g (T.erase f)) = G.c g + G.price (T.erase f) by
    unfold price; rw [sum_insert hgN]] at hcost
  exact (by exact_mod_cast (le_of_add_le_add_right hcost) : (G.c f : ℝ) ≤ G.c g).trans hgw

theorem bottleneck_le_label {T : Edges G} {e : E G} (he : e ∈ T) :
    (G.bottleneck T e : ℝ) ≤ G.c e := by
  apply G.bottleneck_le_of_route_le (by exact_mod_cast G.nonneg e)
  intro f hf
  have hs : G.route T e ⊆ {e} := path_subset_of_joined G (singleton_subset_iff.mpr he)
    (joined_of_mem G (mem_singleton_self e))
  rw [mem_singleton.mp (hs hf)]

end Graph
end WeightedECSS
