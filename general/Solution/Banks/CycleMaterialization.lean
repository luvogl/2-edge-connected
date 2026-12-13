module

public import Solution.Banks.WalkMasks
public import Solution.Banks.PhysicalSeeds
import all Solution.Banks.PhysicalSeeds
public import Solution.Graph.ForestScan
import Solution.Graph.ForestPaths
import Mathlib.Tactic

/-! Materialize a long quotient cycle from its three banks and a forest return path. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Sym2
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def sharedBank (A : Edges G) (a b : V G) : Edges G :=
  G.cut A {a} ∩ G.cut A {b}

theorem mem_sharedBank {A : Edges G} {a b : V G} (hn : a ≠ b) (e : E G) :
    e ∈ G.sharedBank A a b ↔ e ∈ A ∧ G.unorderedEnds e = s(a,b) := by
  constructor
  · intro h
    obtain ⟨hl,hr⟩ := mem_inter.mp h
    obtain ⟨he,hL⟩ := (G.mem_cut_iff _ _ _).mp hl
    have hR := ((G.mem_cut_iff _ _ _).mp hr).2
    refine ⟨he,(G.simpleMask_ends_iff _ _ _).mpr ?_⟩
    simp only [mem_singleton] at hL hR
    by_cases h0 : (G.ends e).1 = a
    · have h1 : (G.ends e).1 ≠ b := h0 ▸ hn
      exact Or.inl ⟨h0,by tauto⟩
    · have h1 : (G.ends e).2 = a := by tauto
      have hh : (G.ends e).2 ≠ b := h1 ▸ hn
      exact Or.inr ⟨by tauto,h1⟩
  · rintro ⟨he,hEnds⟩
    rcases (G.simpleMask_ends_iff _ _ _).mp hEnds with ⟨h0,h1⟩ | ⟨h0,h1⟩ <;>
      simp [sharedBank,mem_inter,G.mem_cut_iff,he,h0,h1,hn,hn.symm]

@[expose] def cycleReturnForest (A : Edges G) (b c : V G) : Edges G :=
  G.forestScan (G.induceEdges A ({b,c} : Shore G)ᶜ) ∅

@[expose] def seedCycleMask (A : Edges G) (a b c d : V G) : Edges G :=
  ((G.sharedBank A a b ∪ G.sharedBank A b c) ∪ G.sharedBank A c d) ∪
    G.path (G.cycleReturnForest A b c) d a

theorem seed_cycle (A : Edges G) (hA : Set.InjOn G.unorderedEnds (A : Set (E G)))
    (hLoop : ∀ e ∈ A, (G.ends e).1 ≠ (G.ends e).2)
    {a b c d : V G} (h : G.bankSeed A a b c d) :
    ∃ p : (G.simpleMask A).Walk a a, p.IsCycle ∧ 4 ≤ p.length ∧ G.seedCycleMask A a b c d = G.walkLabels p := by
  obtain ⟨hab,hbc,hcd,had,hReturn⟩ := h
  let S : Shore G := ({b,c} : Shore G)ᶜ
  let B := G.induceEdges A S
  let F := G.cycleReturnForest A b c
  have hSpec := G.forestScan_spec B ∅ (by simp [forest])
  have hFB : F ⊆ B := by
    change G.forestScan B ∅ ⊆ B
    simpa only [empty_union] using hSpec.2.1
  have hFA := hFB.trans (filter_subset _ A)
  have hForest : G.forest F := hSpec.2.2.1
  have hJoined : G.joined F d a := G.joined_of_spans hSpec.2.2.2 hReturn
  obtain ⟨q⟩ := (G.simpleMask_joined F d a).mpr hJoined
  let q' := q.toPath
  have hLeB : G.simpleMask F ≤ G.simpleMask B := by
    rintro u v ⟨hn,e,he,hEnds⟩
    exact ⟨hn,e,hFB he,hEnds⟩
  have hLeA : G.simpleMask F ≤ G.simpleMask A := by
    rintro u v ⟨hn,e,he,hEnds⟩
    exact ⟨hn,e,hFA he,hEnds⟩
  have hd : d ∈ S := by
    have h := q.adj_snd (fun h => had h.eq.symm)
    exact ((G.induced_adjacency A S).mp (hLeB h)).2.1
  have hSup (v : V G) (hv : v ∈ q'.val.support) : v ∈ S :=
    G.induced_support A S (q'.val.mapLe hLeB) hd v
      (by simpa only [SimpleGraph.Walk.support_mapLe_eq_support])
  let p : (G.simpleMask A).Walk a a := .cons hab (.cons hbc (.cons hcd (q'.val.mapLe hLeA)))
  have hb : b ∉ q'.val.support := fun hb => (mem_compl.mp (hSup b hb)) (mem_insert_self _ _)
  have hc : c ∉ q'.val.support := fun hc => (mem_compl.mp (hSup c hc)) (mem_insert_of_mem (mem_singleton_self _))
  have hTail : p.tail.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    change (b :: c :: (q'.val.mapLe hLeA).support).Nodup
    simp [hb,hc,hbc.ne,q'.property.support_nodup]
  have hLong : 4 ≤ p.length := by
    have hh : ¬ q'.val.Nil := fun hp => had hp.eq.symm
    have hpos := SimpleGraph.Walk.not_nil_iff_lt_length.mp hh
    simp only [p,SimpleGraph.Walk.length_cons,SimpleGraph.Walk.length_mapLe]
    omega
  have hp := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨hTail,by omega⟩
  have hPath := (G.walkLabels_mapLe hFA hA q'.val hLeA).trans
    (G.walkLabels_eq_path hForest (hA.mono hFA) (fun e he => hLoop e (hFA he)) q'.property)
  refine ⟨p,hp,hLong,?_⟩
  rw [seedCycleMask,← hPath]
  ext e
  simp only [mem_union,G.mem_sharedBank hab.ne,G.mem_sharedBank hbc.ne,G.mem_sharedBank hcd.ne,walkLabels,mem_filter,
    p,SimpleGraph.Walk.edges_cons,List.mem_cons]
  tauto

theorem seed_cycle_sizes (A : Edges G) (hA : Set.InjOn G.unorderedEnds (A : Set (E G)))
    (hLoop : ∀ e ∈ A, (G.ends e).1 ≠ (G.ends e).2)
    {a b c d : V G} (h : G.bankSeed A a b c d) :
    let K := G.seedCycleMask A a b c d
    K ⊆ A ∧ K.card = (G.maskVertices K).card ∧ 4 ≤ K.card := by
  obtain ⟨p,hp,hLong,hEq⟩ := G.seed_cycle A hA hLoop h
  simp only [hEq,G.walk_labels_card hA hp.isTrail,G.cycle_label_vertices_card hp]
  exact ⟨filter_subset _ _,trivial,hLong⟩

end WeightedECSS.Graph
