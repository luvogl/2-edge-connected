module

public import Solution.Graph.PathComponents
public import Solution.Graph.ComponentEdges
import Solution.Graph.Connectivity
import Solution.Graph.CutSums
import Mathlib.Tactic

/-! Two singleton cuts using path edges in the same component agree in
parity on every pair of its terminals. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem terminal_cut_parity {P : Edges G} (hp : G.paths P) {C T U : Shore G}
    (hC : C ∈ G.components P) {e f : E G} (he : e ∈ G.componentEdges P C)
    (hf : f ∈ G.componentEdges P C) (hT : G.cut P T = {e}) (hU : G.cut P U = {f})
    {u v : V G} (hu : u ∈ C) (hv : v ∈ C) (hu₁ : G.degree P u ≤ 1) (hv₁ : G.degree P v ≤ 1) :
    (¬ (u ∈ T ↔ u ∈ U)) ↔ (¬ (v ∈ T ↔ v ∈ U)) := by
  obtain ⟨a,ha,b,hb,hab,ha₁,hb₁,hpath⟩ := G.component_is_path hp hC ⟨e,he⟩
  have hcount := G.component_degree_one_count hp hC ⟨e,he⟩
  have hpair : {a,b} = C.filter (fun v => G.degree P v = 1) := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_filter.mpr ⟨ha,ha₁⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hb,hb₁⟩))
    · rw [card_pair hab,hcount]
  have hdeg (w : V G) (hw : w ∈ C) : 0 < G.degree P w := by
    have H (z : V G) (hz : z ∈ C) (hn : z ≠ w) : 0 < G.degree P w := by
      have hj := G.joined_mono (fun _ hf => (G.mem_componentEdges.mp hf).1)
        (G.joined_componentEdges_of_mem hC hw hz)
      exact card_pos.mpr (hj {w} ⟨mem_singleton_self _,fun h => hn (mem_singleton.mp h)⟩)
    by_cases hw' : a = w
    · exact H b hb (fun h => hab (hw'.trans h.symm))
    · exact H a ha hw'
  have hu' : u = a ∨ u = b := by
    have h := hdeg u hu
    exact mem_insert.mp (hpair.symm ▸ (mem_filter.mpr ⟨hu,by omega⟩ : u ∈ C.filter (fun v => G.degree P v = 1))) |>.imp_right mem_singleton.mp
  have hv' : v = a ∨ v = b := by
    have h := hdeg v hv
    exact mem_insert.mp (hpair.symm ▸ (mem_filter.mpr ⟨hv,by omega⟩ : v ∈ C.filter (fun v => G.degree P v = 1))) |>.imp_right mem_singleton.mp
  have hj := G.joined_mono (fun _ he => (G.mem_componentEdges.mp he).1)
    (G.joined_componentEdges_of_mem hC ha hb)
  have hsep₁ : ¬ (a ∈ T ↔ b ∈ T) := fun h => (mem_filter.mp (hpath.symm ▸ he)).2.2
    ((G.joined_erase_iff_of_singleton_cut hT hj).mpr h)
  have hsep₂ : ¬ (a ∈ U ↔ b ∈ U) := fun h => (mem_filter.mp (hpath.symm ▸ hf)).2.2
    ((G.joined_erase_iff_of_singleton_cut hU hj).mpr h)
  rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> tauto

theorem component_flat_away_from_cut {P : Edges G} {C D T : Shore G}
    (hC : C ∈ G.components P) (hD : D ∈ G.components P) (hne : D ≠ C)
    {e : E G} (he : e ∈ G.componentEdges P C) (hT : G.cut P T = {e})
    {u v : V G} (hu : u ∈ D) (hv : v ∈ D) : u ∈ T ↔ v ∈ T := by
  have hcut : G.cut (G.componentEdges P D) T = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro f hf
    obtain ⟨hf,hs⟩ := (G.mem_cut_iff _ _ _).mp hf
    obtain ⟨hfP,hfD⟩ := G.mem_componentEdges.mp hf
    have heq : f = e := mem_singleton.mp (hT ▸ (G.mem_cut_iff _ _ _).mpr ⟨hfP,hs⟩)
    exact disjoint_left.mp (G.components_disjoint P D hD C hC hne) hfD
      (heq.symm ▸ (G.mem_componentEdges.mp he).2)
  exact (G.joined_iff _ _ _).mp (G.joined_componentEdges_of_mem hD hu hv) T hcut

end WeightedECSS.Graph
