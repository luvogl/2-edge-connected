module

public import Model
import Solution.Graph.Connectivity
import Solution.Graph.ForestPaths
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-! Reindex a nonempty shore while retaining the original edge-label space.
The masks used with this graph contain only edges internal to the shore. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def shoreVertex (C : Shore G) : Fin C.card ↪ V G := (C.orderEmbOfFin rfl).toEmbedding

@[expose] def shoreIndex (C : Shore G) (hn : 0 < C.card) (v : V G) : Fin C.card :=
  if h : v ∈ C then (C.orderIsoOfFin rfl).symm ⟨v,h⟩ else ⟨0,hn⟩

@[reducible, expose] def shoreGraph (C : Shore G) (hn : 0 < C.card) : Graph where
  n := C.card
  m := G.m
  ends f := (G.shoreIndex C hn (G.ends f).1,G.shoreIndex C hn (G.ends f).2)
  c := G.c
  nonneg := G.nonneg

theorem shoreVertex_mem (C : Shore G) (v : Fin C.card) : G.shoreVertex C v ∈ C := C.orderEmbOfFin_mem rfl v

theorem shoreIndex_val (C : Shore G) (hn : 0 < C.card) {v : V G} (hv : v ∈ C) :
    (G.shoreIndex C hn v).val = (C.sort).idxOf v := by
  rw [shoreIndex,dite_eq_left hv,orderIsoOfFin_symm_apply]

theorem shoreVertex_shoreIndex (C : Shore G) (hn : 0 < C.card) {v : V G} (hv : v ∈ C) :
    G.shoreVertex C (G.shoreIndex C hn v) = v := by
  rw [shoreIndex,dite_eq_left hv]
  exact congrArg Subtype.val ((C.orderIsoOfFin rfl).apply_symm_apply ⟨v,hv⟩)

theorem shoreIndex_shoreVertex (C : Shore G) (hn : 0 < C.card) (v : Fin C.card) :
    G.shoreIndex C hn (G.shoreVertex C v) = v :=
  (G.shoreVertex C).injective (G.shoreVertex_shoreIndex C hn (G.shoreVertex_mem C v))

@[expose] def liftShore (C : Shore G) (S : Finset (Fin C.card)) : Shore G := S.map (G.shoreVertex C)

@[expose] def projectShore (C S : Shore G) : Finset (Fin C.card) := univ.filter (fun v => G.shoreVertex C v ∈ S)

theorem mem_liftShore_iff (C : Shore G) (hn : 0 < C.card) {S : Finset (Fin C.card)} {v : V G}
    (hv : v ∈ C) : v ∈ G.liftShore C S ↔ G.shoreIndex C hn v ∈ S := by
  constructor
  · intro hm
    obtain ⟨u,hu,heq⟩ := mem_map.mp hm
    have h := congrArg (G.shoreIndex C hn) heq
    rw [G.shoreIndex_shoreVertex C hn u] at h
    exact h ▸ hu
  · intro h
    exact mem_map.mpr ⟨_,h,G.shoreVertex_shoreIndex C hn hv⟩

theorem liftShore_singleton (C : Shore G) (v : Fin C.card) : G.liftShore C {v} = {G.shoreVertex C v} := by
  simp [liftShore]

private theorem supports_ends {C : Shore G} {A : Edges G} (hA : A ⊆ G.internal univ C)
    {f : E G} (hf : f ∈ A) : (G.ends f).1 ∈ C ∧ (G.ends f).2 ∈ C := (mem_filter.mp (hA hf)).2

theorem shoreGraph_cut (C : Shore G) (hn : 0 < C.card) {A : Edges G} (hA : A ⊆ G.internal univ C)
    (S : Finset (Fin C.card)) : (G.shoreGraph C hn).cut A S = G.cut A (G.liftShore C S) := by
  ext f
  simp only [Graph.mem_cut_iff]
  change (f ∈ A ∧ ¬ (G.shoreIndex C hn (G.ends f).1 ∈ S ↔ G.shoreIndex C hn (G.ends f).2 ∈ S)) ↔
    f ∈ A ∧ ¬ ((G.ends f).1 ∈ G.liftShore C S ↔ (G.ends f).2 ∈ G.liftShore C S)
  by_cases hf : f ∈ A
  · obtain ⟨hu,hv⟩ := G.supports_ends hA hf
    simp only [hf,true_and,G.mem_liftShore_iff C hn hu,G.mem_liftShore_iff C hn hv]
  · simp only [hf,false_and]

theorem shoreGraph_project_cut (C : Shore G) (hn : 0 < C.card) {A : Edges G} (hA : A ⊆ G.internal univ C)
    (S : Shore G) : (G.shoreGraph C hn).cut A (G.projectShore C S) = G.cut A S := by
  ext f
  simp only [Graph.mem_cut_iff]
  change (f ∈ A ∧ ¬ (G.shoreIndex C hn (G.ends f).1 ∈ G.projectShore C S ↔
    G.shoreIndex C hn (G.ends f).2 ∈ G.projectShore C S)) ↔
    f ∈ A ∧ ¬ ((G.ends f).1 ∈ S ↔ (G.ends f).2 ∈ S)
  by_cases hf : f ∈ A
  · obtain ⟨hu,hv⟩ := G.supports_ends hA hf
    simp only [hf,true_and,projectShore,mem_filter,mem_univ,G.shoreVertex_shoreIndex C hn hu,G.shoreVertex_shoreIndex C hn hv]
  · simp only [hf,false_and]

theorem shoreGraph_joined (C : Shore G) (hn : 0 < C.card) {A : Edges G} (hA : A ⊆ G.internal univ C)
    {u v : V G} (hu : u ∈ C) (hv : v ∈ C) :
    (G.shoreGraph C hn).joined A (G.shoreIndex C hn u) (G.shoreIndex C hn v) ↔ G.joined A u v := by
  constructor
  · intro h S hsep
    rw [← G.shoreGraph_project_cut C hn hA S]
    apply h
    simpa only [Graph.separates, projectShore,mem_filter,mem_univ,true_and,
      G.shoreVertex_shoreIndex C hn hu,G.shoreVertex_shoreIndex C hn hv] using hsep
  · intro h S hsep
    rw [G.shoreGraph_cut C hn hA S]
    apply h
    simpa only [Graph.separates,G.mem_liftShore_iff C hn hu,G.mem_liftShore_iff C hn hv] using hsep

theorem shoreGraph_robust (C : Shore G) (hn : 0 < C.card) {A : Edges G} (hA : A ⊆ G.internal univ C)
    {u v : V G} (hu : u ∈ C) (hv : v ∈ C) :
    (G.shoreGraph C hn).robust A (G.shoreIndex C hn u) (G.shoreIndex C hn v) ↔ G.robust A u v := by
  constructor
  · intro h S hsep
    rw [← G.shoreGraph_project_cut C hn hA S]
    apply h
    simpa only [Graph.separates, projectShore,mem_filter,mem_univ,true_and,
      G.shoreVertex_shoreIndex C hn hu,G.shoreVertex_shoreIndex C hn hv] using hsep
  · intro h S hsep
    rw [G.shoreGraph_cut C hn hA S]
    apply h
    simpa only [Graph.separates,G.mem_liftShore_iff C hn hu,G.mem_liftShore_iff C hn hv] using hsep

theorem shoreGraph_path (C : Shore G) (hn : 0 < C.card) {A : Edges G} (hA : A ⊆ G.internal univ C)
    {u v : V G} (hu : u ∈ C) (hv : v ∈ C) :
    (G.shoreGraph C hn).path A (G.shoreIndex C hn u) (G.shoreIndex C hn v) = G.path A u v := by
  ext f
  simp only [path,mem_filter,G.shoreGraph_joined C hn hA hu hv,
    G.shoreGraph_joined C hn ((erase_subset f A).trans hA) hu hv]

theorem shoreGraph_forest (C : Shore G) (hn : 0 < C.card) {A : Edges G} (hA : A ⊆ G.internal univ C) :
    (G.shoreGraph C hn).forest A ↔ G.forest A := by
  constructor <;> intro h f hf
  · obtain ⟨hu,hv⟩ := G.supports_ends hA hf
    exact ⟨hf,fun hj => (h f hf).2 ((G.shoreGraph_joined C hn ((erase_subset f A).trans hA) hu hv).mpr hj)⟩
  · obtain ⟨hu,hv⟩ := G.supports_ends hA hf
    exact ⟨hf,fun hj => (h f hf).2 ((G.shoreGraph_joined C hn ((erase_subset f A).trans hA) hu hv).mp hj)⟩

theorem shoreGraph_degree (C : Shore G) (hn : 0 < C.card) {A : Edges G} (hA : A ⊆ G.internal univ C)
    {v : V G} (hv : v ∈ C) : (G.shoreGraph C hn).degree A (G.shoreIndex C hn v) = G.degree A v := by
  rw [degree,G.shoreGraph_cut C hn hA,G.liftShore_singleton,G.shoreVertex_shoreIndex C hn hv]
  rfl

theorem shoreGraph_paths (C : Shore G) (hn : 0 < C.card) {A : Edges G} (hA : A ⊆ G.internal univ C)
    (hp : G.paths A) : (G.shoreGraph C hn).paths A := by
  refine ⟨(G.shoreGraph_forest C hn hA).mpr hp.1,fun v => ?_⟩
  rw [← G.shoreIndex_shoreVertex C hn v,G.shoreGraph_degree C hn hA (G.shoreVertex_mem C v)]
  exact hp.2 _

theorem shoreGraph_tree (C : Shore G) (hn : 0 < C.card) {A : Edges G} (hA : A ⊆ G.internal univ C)
    (hf : G.forest A) (hj : ∀ u ∈ C, ∀ v ∈ C, G.joined A u v) : (G.shoreGraph C hn).tree A := by
  refine ⟨(G.shoreGraph_forest C hn hA).mpr hf,fun u v => ?_⟩
  let U := G.shoreVertex C u
  let V := G.shoreVertex C v
  have hu : U ∈ C := G.shoreVertex_mem C u
  have hv : V ∈ C := G.shoreVertex_mem C v
  have h := (G.shoreGraph_joined C hn hA hu hv).mpr (hj U hu V hv)
  simpa only [U,V, G.shoreIndex_shoreVertex C hn] using h

end WeightedECSS.Graph
