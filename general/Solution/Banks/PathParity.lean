module

public import Solution.Banks.TerminalChoices
import Solution.Graph.ForestPaths
import Solution.Graph.PathComponents
import Mathlib.Tactic

/-! Propagate terminal choices along a rooted quotient path by parity. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem path_root_mask_nonempty {A : Edges G} (hA : G.paths A) (v : V G) :
    (G.bankTerminalMask A (G.component A v)).Nonempty := by
  let C := G.component A v
  have hC : C ∈ G.components A := (G.mem_components_iff _ _).mpr ⟨v,rfl⟩
  have hv : v ∈ C := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
  by_cases hn : 1 < C.card
  · have hh := G.bankTerminalMask_count hC ⟨G.forest_mono hA.1 (filter_subset _ _),
      fun u => (G.degree_mono (filter_subset _ _) u).trans (hA.2 u)⟩ hn
    exact card_pos.mp (hh.symm ▸ (by decide : 0 < 2))
  · have hEq : C = {v} := by
      apply Eq.symm
      exact eq_of_subset_of_card_le (singleton_subset_iff.mpr hv) (by rw [card_singleton]; omega)
    have hCut : G.cut A {v} = ∅ := hEq ▸ G.cut_component A v
    exact ⟨v,mem_filter.mpr ⟨hv,by simp [degree,hCut]⟩⟩

@[expose] def pathRoot {A : Edges G} (hA : G.paths A) (v : V G) : V G :=
  (G.bankTerminalMask A (G.component A v)).min' (G.path_root_mask_nonempty hA v)

theorem pathRoot_mem {A : Edges G} (hA : G.paths A) (v : V G) :
    G.pathRoot hA v ∈ G.component A v := (mem_filter.mp (min'_mem _ _)).1

theorem pathRoot_degree {A : Edges G} (hA : G.paths A) (v : V G) :
    G.degree A (G.pathRoot hA v) ≤ 1 := by
  have hh : G.pathRoot hA v ∈ G.bankTerminalMask A (G.component A v) := min'_mem _ _
  exact (mem_filter.mp hh).2

theorem pathRoot_eq {A : Edges G} (hA : G.paths A) {u v : V G} (h : G.joined A u v) :
    G.pathRoot hA u = G.pathRoot hA v := by
  have hEq := (G.component_eq_iff _ _ _).mpr h
  simp only [pathRoot,hEq]

theorem root_side_of_edge {A : Edges G} {e : E G} (he : e ∈ A)
    {r : V G} (hr : G.joined A r (G.ends e).1) :
    G.joined (A.erase e) r (G.ends e).1 ∨ G.joined (A.erase e) r (G.ends e).2 := by
  rw [← insert_erase he,G.joined_insert_iff] at hr
  rcases hr with h | h | h
  · exact Or.inl h
  · exact Or.inl h.1
  · exact Or.inr h.1

theorem rooted_forest_path_step {A : Edges G} (hA : G.forest A) {e : E G} (he : e ∈ A)
    {r u v : V G}
    (hEnds : ((G.ends e).1 = u ∧ (G.ends e).2 = v) ∨ ((G.ends e).1 = v ∧ (G.ends e).2 = u))
    (hr : G.joined (A.erase e) r u) :
    e ∉ G.path A r u ∧ G.path A r v = insert e (G.path A r u) := by
  have hBridge : ¬ G.joined (A.erase e) u v := by
    intro h
    rcases hEnds with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · exact (hA e he).2 (h0.symm ▸ h1.symm ▸ h)
    · exact (hA e he).2 (h0.symm ▸ h1.symm ▸ G.joined_symm h)
  have hEdge {B : Edges G} (hf : e ∈ B) : G.joined B u v := by
    rcases hEnds with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · exact h0 ▸ h1 ▸ G.joined_of_mem hf
    · exact h0 ▸ h1 ▸ G.joined_symm (G.joined_of_mem hf)
  have hu := G.joined_mono (erase_subset _ _) hr
  have hv := G.joined_trans hu (hEdge he)
  refine ⟨fun h => (mem_filter.mp h).2.2 hr,?_⟩
  ext f
  simp only [path,mem_filter,hu,hv,true_and,mem_insert]
  by_cases hf : f = e
  · subst f
    simp only [he,true_and,true_or]
    exact iff_of_true (fun h => hBridge (G.joined_trans (G.joined_symm hr) h)) trivial
  · simp only [hf,false_or]
    have hEq : G.joined (A.erase f) r u ↔ G.joined (A.erase f) r v := by
      have hh := hEdge (mem_erase.mpr ⟨Ne.symm hf,he⟩)
      exact ⟨fun h => G.joined_trans h hh,fun h => G.joined_trans h (G.joined_symm hh)⟩
    exact and_congr_right (fun _ => not_congr hEq.symm)

@[expose] def pathParity (A : Edges G) (value : E G → Bool) (r v : V G) : Bool :=
  decide ((∑ e ∈ G.path A r v, (if value e then 1 else 0 : ℕ)) % 2 = 1)

theorem pathParity_step {A : Edges G} (value : E G → Bool) {r u v : V G} {e : E G}
    (hNot : e ∉ G.path A r u) (hPath : G.path A r v = insert e (G.path A r u)) :
    G.pathParity A value r v = (G.pathParity A value r u ^^ value e) := by
  unfold pathParity
  rw [hPath,sum_insert hNot]
  let n := ∑ e ∈ G.path A r u, (if value e then 1 else 0 : ℕ)
  change decide (((if value e then 1 else 0)+n)%2 = 1) = (decide (n%2 = 1) ^^ value e)
  cases hv : value e with
  | false => simp
  | true =>
    have h : ((1+n)%2 = 1) ↔ ¬ (n%2 = 1) := by omega
    rw [ite_eq_left rfl,Bool.xor_true,← decide_not]
    exact decide_eq_decide.mpr h

end WeightedECSS.Graph
