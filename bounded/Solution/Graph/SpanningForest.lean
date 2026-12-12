module

public import Model
import Solution.Graph.Connectivity

/-! A forest extends to a spanning tree in any connected set of allowed edges. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

theorem forest_insert {A : Edges G} {e : E G} (hA : G.forest A)
    (he : ¬ G.joined A (G.ends e).1 (G.ends e).2) : G.forest (insert e A) := by
  classical
  have heA : e ∉ A := fun h => he (joined_of_mem G h)
  intro f hf
  refine ⟨hf, fun hj => ?_⟩
  by_cases hfe : f = e
  · subst f
    exact he (by simpa only [erase_insert heA] using hj)
  · have hfA := (mem_insert.mp hf).resolve_left hfe
    rw [erase_insert_of_ne (Ne.symm hfe), joined_insert_iff] at hj
    have lift {u v : V G} := joined_mono G (erase_subset f A) (u := u) (v := v)
    have hfjoins := joined_of_mem G hfA
    rcases hj with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact (hA f hfA).2 h
    · exact he (joined_trans G (joined_symm G (lift h₁))
        (joined_trans G hfjoins (joined_symm G (lift h₂))))
    · exact he (joined_trans G (lift h₂) (joined_trans G (joined_symm G hfjoins) (lift h₁)))

/-- Extend a forest so that it spans the components of the allowed edge set. -/
theorem exists_spanning_forest_extension {A S : Edges G} (hA : G.forest A) (hAS : A ⊆ S) :
    ∃ T, A ⊆ T ∧ T ⊆ S ∧ G.forest T ∧ ∀ u v, G.joined S u v → G.joined T u v := by
  classical
  let candidates := S.powerset.filter fun B => A ⊆ B ∧ G.forest B
  have hA' : A ∈ candidates := mem_filter.mpr ⟨mem_powerset.mpr hAS, Subset.rfl, hA⟩
  obtain ⟨T, hT, hmax⟩ := exists_max_image candidates Finset.card ⟨A, hA'⟩
  obtain ⟨hTS, hAT, hTforest⟩ := mem_filter.mp hT
  have hTS := mem_powerset.mp hTS
  have hEdges (e : E G) (he : e ∈ S) : G.joined T (G.ends e).1 (G.ends e).2 := by
    by_contra h
    have hen : e ∉ T := fun hm => h (joined_of_mem G hm)
    have hnew : insert e T ∈ candidates := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset he hTS), hAT.trans (subset_insert e T), forest_insert G hTforest h⟩
    have hcard := hmax (insert e T) hnew
    rw [card_insert_of_notMem hen] at hcard
    omega
  refine ⟨T, hAT, hTS, hTforest, fun u v huv => (joined_iff G _ _ _).mpr ?_⟩
  intro C hc
  have hcut : G.cut S C = ∅ := (cut_eq_empty_iff G S C).mpr fun e he =>
    (joined_iff G _ _ _).mp (hEdges e he) C hc
  exact (joined_iff G _ _ _).mp huv C hcut

/-- Extend an existing forest within a connected edge set, respecting all edge labels. -/
theorem exists_tree_extension {A S : Edges G} (hA : G.forest A) (hAS : A ⊆ S)
    (hS : ∀ u v, G.joined S u v) : ∃ T, A ⊆ T ∧ T ⊆ S ∧ G.tree T := by
  obtain ⟨T,hAT,hTS,hT,hspan⟩ := exists_spanning_forest_extension G hA hAS
  exact ⟨T,hAT,hTS,hT,fun u v => hspan u v (hS u v)⟩

end BoundedWeights.Graph
