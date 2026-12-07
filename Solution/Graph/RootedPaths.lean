module

public import Model
import Solution.Graph.Connectivity

/-! Describe paths and directed cut crossings using a rooted tree. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

def rootedShore (T : Edges G) (r : V G) (f : E G) : Shore G :=
  univ \ G.component (T.erase f) r

lemma mem_rootedShore {T : Edges G} {r v : V G} {f : E G} :
    v ∈ G.rootedShore T r f ↔ ¬ G.joined (T.erase f) r v := by
  simp [rootedShore, mem_component_iff]

lemma root_notMem_rootedShore (T : Edges G) (r : V G) (f : E G) : r ∉ G.rootedShore T r f :=
  fun hr => (mem_rootedShore G).mp hr (joined_refl G _ _)

lemma cut_rootedShore_of_joined {T : Edges G} (hT : G.forest T) {r : V G} {f : E G} (hf : f ∈ T)
    (hj : G.joined T r (G.ends f).1) :
    G.cut T (G.rootedShore T r f) = {f} := by
  rw [← insert_erase hf, joined_insert_iff] at hj
  have hside : G.joined (T.erase f) r (G.ends f).1 ∨ G.joined (T.erase f) r (G.ends f).2 := by
    rcases hj with h | ⟨h,_⟩ | ⟨h,_⟩
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h
  have hcross : ¬ ((G.ends f).1 ∈ G.rootedShore T r f ↔ (G.ends f).2 ∈ G.rootedShore T r f) := by
    simp only [mem_rootedShore, not_iff_not]
    intro he
    rcases hside with h | h
    · exact (hT f hf).2 (joined_trans G (joined_symm G h) (he.mp h))
    · exact (hT f hf).2 (joined_trans G (joined_symm G (he.mpr h)) h)
  have hnone : G.cut (T.erase f) (G.rootedShore T r f) = ∅ := by
    rw [cut_eq_empty_iff]
    intro e he
    simp only [mem_rootedShore, not_iff_not]
    have hj' := joined_of_mem G he
    exact ⟨fun h => joined_trans G h hj', fun h => joined_trans G h (joined_symm G hj')⟩
  calc
    _ = G.cut (insert f (T.erase f)) (G.rootedShore T r f) :=
      congrArg (fun A => G.cut A (G.rootedShore T r f)) (insert_erase hf).symm
    _ = _ := by rw [cut_insert, ite_eq_left hcross, hnone, insert_empty_eq]

lemma cut_rootedShore {T : Edges G} (hT : G.tree T) (r : V G) {f : E G} (hf : f ∈ T) :
    G.cut T (G.rootedShore T r f) = {f} :=
  cut_rootedShore_of_joined G hT.1 hf (hT.2 r (G.ends f).1)

lemma mem_path_iff_crosses {T : Edges G} (hT : G.tree T) (r u v : V G) (f : E G) :
    f ∈ G.path T u v ↔
      f ∈ T ∧ ¬ (u ∈ G.rootedShore T r f ↔ v ∈ G.rootedShore T r f) := by
  classical
  simp only [path, mem_filter, hT.2 u v, true_and]
  exact and_congr_right fun hf => not_congr
    (joined_erase_iff_of_singleton_cut G (cut_rootedShore G hT r hf) (hT.2 u v))

lemma rootedShore_nonempty {T : Edges G} (hT : G.tree T) (r : V G) {f : E G} (hf : f ∈ T) :
    (G.rootedShore T r f).Nonempty := by
  have hc := (mem_cut_iff G T _ f).mp (cut_rootedShore G hT r hf ▸ mem_singleton_self f)
  by_contra h
  rw [not_nonempty_iff_eq_empty.mp h] at hc
  simp at hc

end BoundedWeights.Graph
