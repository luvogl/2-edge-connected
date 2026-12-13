module

public import Solution.Paths.PieceStructure
import Solution.Graph.ComponentEdges
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! Identify a physical bank by the unordered pair of its two old components. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def bankEndpoint (F : Edges G) (e : E G) (side : Bool) : Shore G :=
  G.component F (G.arcEnds (e,side)).1

private theorem bankEndpoint_mem_components (F : Edges G) (e : E G) (side : Bool) :
    G.bankEndpoint F e side ∈ G.components F :=
  (G.mem_components_iff _ _).mpr ⟨_,rfl⟩

theorem bankEndpoint_ne {F : Edges G} {e : E G} (he : ¬ G.joined F (G.ends e).1 (G.ends e).2) :
    G.bankEndpoint F e false ≠ G.bankEndpoint F e true := by
  intro h
  exact he ((G.component_eq_iff _ _ _).mp h)

theorem bankEndpoint_cut_iff {F : Edges G} {e : E G} {D : Shore G}
    (hD : D ∈ G.components F) (he : ¬ G.joined F (G.ends e).1 (G.ends e).2) :
    e ∈ G.cut univ D ↔ D = G.bankEndpoint F e false ∨ D = G.bankEndpoint F e true := by
  have hc (v : V G) : v ∈ D ↔ D = G.component F v := by
    refine ⟨fun h => (G.component_eq_of_mem hD h).symm,fun h => ?_⟩
    rw [h,G.mem_component_iff]
    exact G.joined_refl _ _
  have hn := G.bankEndpoint_ne he
  simp only [G.mem_cut_iff,mem_univ,true_and,hc]
  change ¬ (D = G.bankEndpoint F e false ↔ D = G.bankEndpoint F e true) ↔ _
  constructor
  · intro h
    by_contra! hh
    exact h (iff_of_false hh.1 hh.2)
  · rintro (rfl | rfl) <;> simp [hn,Ne.symm hn]

theorem sameLocalBank_iff_endpoints {F : Edges G} {e f : E G}
    (he : ¬ G.joined F (G.ends e).1 (G.ends e).2)
    (hf : ¬ G.joined F (G.ends f).1 (G.ends f).2) :
    G.sameLocalBank F e f ↔
      (G.bankEndpoint F e false = G.bankEndpoint F f false ∧ G.bankEndpoint F e true = G.bankEndpoint F f true) ∨
      (G.bankEndpoint F e false = G.bankEndpoint F f true ∧ G.bankEndpoint F e true = G.bankEndpoint F f false) := by
  have hne := G.bankEndpoint_ne he
  have hPull (h : G.sameLocalBank F e f) (b : Bool) :
      G.bankEndpoint F e b = G.bankEndpoint F f false ∨ G.bankEndpoint F e b = G.bankEndpoint F f true := by
    have hc := G.bankEndpoint_mem_components F e b
    apply (G.bankEndpoint_cut_iff hc hf).mp
    apply (h _ hc).mp
    apply (G.bankEndpoint_cut_iff hc he).mpr
    cases b <;> simp
  constructor
  · intro h
    rcases hPull h false with h0 | h0 <;> rcases hPull h true with h1 | h1
    · exact (hne (h0.trans h1.symm)).elim
    · exact Or.inl ⟨h0,h1⟩
    · exact Or.inr ⟨h0,h1⟩
    · exact (hne (h0.trans h1.symm)).elim
  · rintro (⟨h0,h1⟩ | ⟨h0,h1⟩) D hD <;>
      rw [G.bankEndpoint_cut_iff hD he,G.bankEndpoint_cut_iff hD hf,h0,h1]
    exact or_comm

end WeightedECSS.Graph
