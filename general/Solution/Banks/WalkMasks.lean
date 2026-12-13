module

public import Solution.Banks.SimpleMasks
import Mathlib.Tactic

/-! Recover the physical labels and vertices of a path or cycle in a simple bank mask. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Sym2
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def walkLabels {A : Edges G} {u v : V G} (p : (G.simpleMask A).Walk u v) : Edges G :=
  A.filter fun e => G.unorderedEnds e ∈ p.edges

@[expose] def maskVertices (A : Edges G) : Shore G :=
  A.biUnion fun e => {(G.ends e).1,(G.ends e).2}

theorem walk_edge_has_label {A : Edges G} {u v : V G} (p : (G.simpleMask A).Walk u v)
    {f : Sym2 (V G)} (hf : f ∈ p.edges) : ∃ e ∈ A, G.unorderedEnds e = f := by
  induction p with
  | nil => simp at hf
  | cons h _ ih =>
    rw [SimpleGraph.Walk.edges_cons,List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact h.2
    · exact ih hf

theorem walk_labels_card {A : Edges G} (hA : Set.InjOn G.unorderedEnds (A : Set (E G)))
    {u v : V G} {p : (G.simpleMask A).Walk u v} (hp : p.IsTrail) :
    (G.walkLabels p).card = p.length := by
  have he : (G.walkLabels p).image G.unorderedEnds = p.edges.toFinset := by
    ext f
    simp only [mem_image,List.mem_toFinset,walkLabels,mem_filter]
    constructor
    · rintro ⟨e,⟨he,hp⟩,rfl⟩
      exact hp
    · intro hf
      obtain ⟨e,he,rfl⟩ := G.walk_edge_has_label p hf
      exact ⟨e,⟨he,hf⟩,rfl⟩
  have hInj : Set.InjOn G.unorderedEnds (G.walkLabels p : Set (E G)) :=
    hA.mono (filter_subset _ A)
  rw [← card_image_of_injOn hInj,he,List.toFinset_card_of_nodup hp.edges_nodup,p.length_edges]

private theorem walk_support_has_edge {A : Edges G} {u v : V G} (p : (G.simpleMask A).Walk u v)
    (hp : ¬ p.Nil) {x : V G} (hx : x ∈ p.support) : ∃ y, s(x,y) ∈ p.edges := by
  induction p with
  | nil => exact (hp SimpleGraph.Walk.Nil.nil).elim
  | @cons a b c h p ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b,List.mem_cons_self⟩
    · by_cases hN : p.Nil
      · cases hN
        obtain rfl := List.mem_singleton.mp hx
        exact ⟨a,Sym2.eq_swap ▸ List.mem_cons_self⟩
      · obtain ⟨y,hy⟩ := ih hN hx
        exact ⟨y,List.mem_cons_of_mem _ hy⟩

theorem walk_label_vertices {A : Edges G} {u v : V G} {p : (G.simpleMask A).Walk u v}
    (hp : ¬ p.Nil) :
    G.maskVertices (G.walkLabels p) = p.support.toFinset := by
  ext x
  rw [List.mem_toFinset]
  constructor
  · intro hx
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    have h := (mem_filter.mp he).2
    rcases mem_insert.mp hx with rfl | hx
    · exact p.fst_mem_support_of_mem_edges h
    · obtain rfl := mem_singleton.mp hx
      exact p.snd_mem_support_of_mem_edges h
  · intro hx
    obtain ⟨y,hy⟩ := G.walk_support_has_edge p hp hx
    obtain ⟨e,he,heEnds⟩ := G.walk_edge_has_label p hy
    refine mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,heEnds.symm ▸ hy⟩,?_⟩
    rcases (G.simpleMask_ends_iff _ _ _).mp heEnds with ⟨he0,_⟩ | ⟨_,he1⟩
    · exact he0 ▸ mem_insert_self _ _
    · exact he1 ▸ mem_insert_of_mem (mem_singleton_self _)

theorem cycle_label_vertices_card {A : Edges G} {v : V G} {p : (G.simpleMask A).Walk v v}
    (hp : p.IsCycle) : (G.maskVertices (G.walkLabels p)).card = p.length := by
  rw [G.walk_label_vertices hp.not_nil]
  have hSupport : p.support.toFinset = p.support.dropLast.toFinset := by
    ext x
    simp only [List.mem_toFinset]
    have hv : v ∈ p.support.dropLast := by
      rw [← SimpleGraph.Walk.support_dropLast hp.not_nil]
      exact p.dropLast.start_mem_support
    conv_lhs => rw [← p.dropLast_support_concat]
    simpa only [List.mem_append,List.mem_singleton] using or_iff_left_of_imp (fun h => h.symm ▸ hv)
  rw [hSupport,← SimpleGraph.Walk.support_dropLast hp.not_nil,List.toFinset_card_of_nodup hp.isPath_dropLast.support_nodup]
  rw [SimpleGraph.Walk.support_dropLast hp.not_nil,List.length_dropLast,p.length_support]
  omega

theorem walkLabels_mapLe {A B : Edges G} (hBA : B ⊆ A)
    (hA : Set.InjOn G.unorderedEnds (A : Set (E G))) {u v : V G} (p : (G.simpleMask B).Walk u v)
    (h : G.simpleMask B ≤ G.simpleMask A) : G.walkLabels (p.mapLe h) = G.walkLabels p := by
  ext e
  simp only [walkLabels,mem_filter,SimpleGraph.Walk.edges_mapLe_eq_edges]
  refine ⟨fun ⟨he,hp⟩ => ⟨?_,hp⟩,fun ⟨he,hp⟩ => ⟨hBA he,hp⟩⟩
  obtain ⟨f,hf,hEq⟩ := G.walk_edge_has_label p hp
  exact (hA (hBA hf) he hEq) ▸ hf

theorem walkLabels_eq_path {A : Edges G} (hForest : G.forest A)
    (hA : Set.InjOn G.unorderedEnds (A : Set (E G))) (hLoop : ∀ e ∈ A, (G.ends e).1 ≠ (G.ends e).2)
    {u v : V G} {p : (G.simpleMask A).Walk u v} (hp : p.IsPath) :
    G.walkLabels p = G.path A u v := by
  have hG := (G.simpleMask_acyclic A hA hLoop).mpr hForest
  have hJ := (G.simpleMask_joined A u v).mp p.reachable
  ext e
  simp only [walkLabels,path,mem_filter,hJ,true_and]
  by_cases he : e ∈ A
  · simp only [he,true_and]
    rw [← G.simpleMask_joined,G.simpleMask_erase A hA he]
    change G.unorderedEnds e ∈ p.edges ↔ ¬ ((G.simpleMask A).deleteEdges {s((G.ends e).1,(G.ends e).2)}).Reachable u v
    rw [SimpleGraph.reachable_deleteEdges_iff_exists_walk]
    constructor
    · rintro he ⟨q,hq⟩
      have hh := (hG.subsingleton_path u v).elim (⟨p,hp⟩ : (G.simpleMask A).Path u v) q.toPath
      have heq : p = q.toPath.val := congrArg Subtype.val hh
      exact hq (q.edges_toPath_subset_edges (heq ▸ he))
    · intro h
      by_contra hn
      exact h ⟨p,hn⟩
  · simp only [he,false_and]

end WeightedECSS.Graph
