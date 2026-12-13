module

public import Model
public import Solution.Graph.RootedPaths
import Solution.Graph.Connectivity

/-! Directed tree pairs supply a covering shadow for each tree edge. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS.Graph

variable (G : Graph)

/-- A spanning tree edge has an entering arc across its rooted cut from outside the tree. -/
lemma packing_entering_offtree {r : V G} {D : Arcs G} (hD : G.packing r D)
    {T : Edges G} (hT : G.tree T) {f : E G} (hf : f ∈ T) :
    ∃ a ∈ D, a.1 ∉ T ∧ (G.arcEnds a).1 ∉ G.rootedShore T r f ∧
      (G.arcEnds a).2 ∈ G.rootedShore T r f := by
  obtain ⟨A,B,hA,hB,hdis,rfl⟩ := hD
  let S := G.rootedShore T r f
  have hS := rootedShore_nonempty G hT r hf
  have hr := root_notMem_rootedShore G T r f
  obtain ⟨a,ha,ha₁,ha₂⟩ := hA.2 S hS hr
  obtain ⟨b,hb,hb₁,hb₂⟩ := hB.2 S hS hr
  by_cases h₁ : a.1 ∈ T
  · by_cases h₂ : b.1 ∈ T
    · have hcross (d : Arc G) (h : d.1 ∈ T)
          (h₁ : (G.arcEnds d).1 ∉ S) (h₂ : (G.arcEnds d).2 ∈ S) : d.1 = f := by
        have hc : d.1 ∈ G.cut T S := by
          apply (mem_cut_iff G T S d.1).mpr
          refine ⟨h, ?_⟩
          obtain ⟨e,o⟩ := d
          cases o <;> simp [arcEnds] at h₁ h₂ ⊢
          · exact fun hh => h₁ (hh.mpr h₂)
          · exact fun hh => h₁ (hh.mp h₂)
        simpa only [S, cut_rootedShore G hT r hf, mem_singleton] using hc
      have ha' := hcross a h₁ ha₁ ha₂
      have hb' := hcross b h₂ hb₁ hb₂
      have hab : a = b := by
        obtain ⟨e,o⟩ := a
        obtain ⟨e',o'⟩ := b
        change e = f at ha'
        change e' = f at hb'
        subst e
        subst e'
        cases o <;> cases o'
        all_goals first | rfl | (simp [arcEnds] at ha₁ ha₂ hb₁ hb₂; contradiction)
      exact (disjoint_left.mp hdis ha (hab.symm ▸ hb)).elim
    · exact ⟨b,mem_union_right _ hb,h₂,hb₁,hb₂⟩
  · exact ⟨a,mem_union_left _ ha,h₁,ha₁,ha₂⟩

lemma packing_covering_arcs {r : V G} {D : Arcs G} (hD : G.packing r D)
    {T : Edges G} (hT : G.treeFor T) :
    ∀ f ∈ T, ∃ a ∈ D, a.1 ∈ G.links \ T ∧
      f ∈ G.path T r (G.arcEnds a).2 \ G.path T r (G.arcEnds a).1 := by
  intro f hf
  obtain ⟨a,ha,haT,ha₁,ha₂⟩ := packing_entering_offtree G hD hT.1 hf
  have hr := root_notMem_rootedShore G T r f
  have hlink : a.1 ∈ G.links \ T :=
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun h => haT (hT.2 h)⟩,haT⟩
  refine ⟨a,ha,hlink,mem_sdiff.mpr ⟨?_,?_⟩⟩
  · exact (mem_path_iff_crosses G hT.1 r r _ f).mpr ⟨hf, fun h => hr (h.mpr ha₂)⟩
  · exact fun h => ((mem_path_iff_crosses G hT.1 r r _ f).mp h).2 (iff_of_false hr ha₁)

end WeightedECSS.Graph
