module

public import Model
import Solution.Graph.AncestorPaths
import Solution.Graph.Connectivity
import Solution.Graph.ForestPaths
import Solution.Graph.PathComponents
import Solution.Graph.RootedSegments

/-! A tree path meets a root path in an interval above at most one endpoint. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

@[expose] def rootDepth (T : Edges G) (r u : V G) : ℕ := (G.path T r u).card

@[expose] def rootEdgeDepth (T : Edges G) (r : V G) (e : E G) : ℕ :=
  max (G.rootDepth T r (G.ends e).1) (G.rootDepth T r (G.ends e).2)

lemma root_subset_of_depth_le {T : Edges G} (hT : G.tree T) (r u v w : V G)
    (hu : G.path T r u ⊆ G.path T r w) (hv : G.path T r v ⊆ G.path T r w)
    (h : G.rootDepth T r u ≤ G.rootDepth T r v) : G.path T r u ⊆ G.path T r v := by
  rcases rooted_paths_comparable G hT r u v w hu hv with h' | h'
  · exact h'
  · exact (eq_of_subset_of_card_le h' h).ge

private lemma edge_rank_step {T : Edges G} (hT : G.tree T) (r v : V G) {e : E G}
    (he : e ∈ G.path T r v) :
    ∃ a b, G.path T r a ⊆ G.path T r v ∧ G.path T r b ⊆ G.path T r v ∧
      G.path T r b = insert e (G.path T r a) ∧ e ∉ G.path T r a ∧
      G.rootDepth T r a + 1 = G.rootEdgeDepth T r e ∧ G.rootDepth T r b = G.rootEdgeDepth T r e := by
  classical
  obtain ⟨h₁,h₂⟩ := (path_connected G hT.1 (hT.2 r v)).2 e he
  have h₁ := path_subset_of_joined G (path_subset G T r v) h₁
  have h₂ := path_subset_of_joined G (path_subset G T r v) h₂
  have hOrder (a b : V G) (hab : G.path T r b = insert e (G.path T r a)) (hnot : e ∉ G.path T r a) :
      G.rootDepth T r a + 1 = G.rootDepth T r b := by
    rw [rootDepth,rootDepth,hab,card_insert_of_notMem hnot]
  rcases edge_root_path_order G hT r (path_subset G T r v he) with ⟨hh,hn⟩ | ⟨hh,hn⟩
  · have hstep := hOrder _ _ hh hn
    have hle : G.rootDepth T r (G.ends e).2 ≤ G.rootDepth T r (G.ends e).1 := by omega
    exact ⟨_,_,h₂,h₁,hh,hn,by simpa only [rootEdgeDepth,max_eq_left hle] using hstep,
      (max_eq_left hle).symm⟩
  · have hstep := hOrder _ _ hh hn
    have hle : G.rootDepth T r (G.ends e).1 ≤ G.rootDepth T r (G.ends e).2 := by omega
    exact ⟨_,_,h₁,h₂,hh,hn,by simpa only [rootEdgeDepth,max_eq_right hle] using hstep,
      (max_eq_right hle).symm⟩

lemma root_edge_membership_of_depth {T : Edges G} (hT : G.tree T) (r u v : V G)
    (hu : G.path T r u ⊆ G.path T r v) {e : E G} (he : e ∈ G.path T r v) :
    e ∈ G.path T r u ↔ G.rootEdgeDepth T r e ≤ G.rootDepth T r u := by
  classical
  obtain ⟨a,b,ha,hb,hab,hnot,ha',hb'⟩ := edge_rank_step G hT r v he
  have hbE : e ∈ G.path T r b := hab ▸ mem_insert_self _ _
  refine ⟨fun h => ?_,fun h => (root_subset_of_depth_le G hT r b u v hb hu (hb'.trans_le h)) hbE⟩
  by_contra hn
  have hh : G.rootDepth T r u ≤ G.rootDepth T r a := by omega
  exact hnot (root_subset_of_depth_le G hT r u a v hu ha hh h)

lemma root_edge_depth_injective {T : Edges G} (hT : G.tree T) (r v : V G) :
    (↑(G.path T r v) : Set (E G)).InjOn (G.rootEdgeDepth T r) := by
  intro e he f hf heq
  obtain ⟨a,b,ha,hb,hab,_,ha',hb'⟩ := edge_rank_step G hT r v he
  have hbF := (root_edge_membership_of_depth G hT r b v hb hf).mpr (by rw [← heq,hb'])
  have haF : f ∉ G.path T r a := by
    rw [root_edge_membership_of_depth G hT r a v ha hf,← heq]
    omega
  rw [hab,mem_insert] at hbF
  exact (hbF.resolve_right haF).symm

lemma exists_last_root_edge {T : Edges G} (hT : G.tree T) (r a : V G) (hna : r ≠ a) :
    ∃ e ∈ G.path T r a, G.rootEdgeDepth T r e = G.rootDepth T r a := by
  have hdeg : 0 < G.degree (G.path T r a) a :=
    card_pos.mpr ((joined_symm G (path_connected G hT.1 (hT.2 r a)).1) {a}
      ⟨mem_singleton_self _,fun h => hna (mem_singleton.mp h)⟩)
  obtain ⟨e,he,hend⟩ := incident_of_positive_degree G hdeg
  refine ⟨e,he,le_antisymm ((root_edge_membership_of_depth G hT r a a Subset.rfl he).mp he) ?_⟩
  unfold rootEdgeDepth
  rcases hend with h | h
  · exact h ▸ le_max_left _ _
  · exact h ▸ le_max_right _ _

lemma root_interval_edges {T : Edges G} (hT : G.tree T) (r a b v : V G)
    (ha : G.path T r a ⊆ G.path T r b) (hb : G.path T r b ⊆ G.path T r v) {e : E G}
    (he : e ∈ G.path T r v) :
    e ∈ G.path T a b ↔ G.rootDepth T r a < G.rootEdgeDepth T r e ∧ G.rootEdgeDepth T r e ≤ G.rootDepth T r b := by
  rw [path_eq_sdiff_of_root_subset G hT r a b ha,mem_sdiff,root_edge_membership_of_depth G hT r b v hb he,
    root_edge_membership_of_depth G hT r a v (ha.trans hb) he,not_le, and_comm]

/-- A nonempty intersection fixes the link apex above the reference ray and gives its lower endpoint there. -/
lemma shadow_intersection_root_path {T : Edges G} (hT : G.tree T) (r u v apex b : V G)
    (ha : G.path T r apex = G.path T r u ∩ G.path T r v)
    (h : (G.path T u v ∩ G.path T r b).Nonempty) :
    ∃ z, G.path T r apex ⊆ G.path T r z ∧ G.path T r z ⊆ G.path T r b ∧
      G.path T u v ∩ G.path T r b = G.path T apex z := by
  obtain ⟨c,hc⟩ := common_root_path G hT r u b
  obtain ⟨d,hd⟩ := common_root_path G hT r v b
  have hcb : G.path T r c ⊆ G.path T r b := hc.symm ▸ inter_subset_right
  have hdb : G.path T r d ⊆ G.path T r b := hd.symm ▸ inter_subset_right
  have hcu : G.path T r c ⊆ G.path T r u := hc.symm ▸ inter_subset_left
  have hdv : G.path T r d ⊆ G.path T r v := hd.symm ▸ inter_subset_left
  have hau : G.path T r apex ⊆ G.path T r u := ha.symm ▸ inter_subset_left
  have hav : G.path T r apex ⊆ G.path T r v := ha.symm ▸ inter_subset_right
  have hform : G.path T u v ∩ G.path T r b =
      (G.path T r c ∪ G.path T r d) \ G.path T r apex := by
    rw [(path_lca_split G hT r u v apex ha).1,
      path_eq_sdiff_of_root_subset G hT r apex u hau,path_eq_sdiff_of_root_subset G hT r apex v hav,hc,hd]
    ext e
    simp only [mem_inter,mem_union,mem_sdiff]
    tauto
  have hdif (z w : V G) (hz : G.path T r z ⊆ G.path T r w)
      (ha₀ : G.path T r apex ⊆ G.path T r w)
      (hEq : G.path T u v ∩ G.path T r b = G.path T r z \ G.path T r apex) :
      G.path T r apex ⊆ G.path T r z := by
    obtain ⟨e,he⟩ := h
    obtain ⟨hez,hea⟩ := mem_sdiff.mp (hEq ▸ he)
    exact (rooted_paths_comparable G hT r apex z w ha₀ hz).resolve_right (fun h => hea (h hez))
  rcases rooted_paths_comparable G hT r c d b hcb hdb with hcd | hdc
  · have heq := hform.trans (congrArg (fun A : Edges G => A \ G.path T r apex) (union_eq_right.mpr hcd))
    have haz := hdif d v hdv hav heq
    exact ⟨d,haz,hdb,heq.trans (path_eq_sdiff_of_root_subset G hT r apex d haz).symm⟩
  · have heq := hform.trans (congrArg (fun A : Edges G => A \ G.path T r apex) (union_eq_left.mpr hdc))
    have haz := hdif c u hcu hau heq
    exact ⟨c,haz,hcb,heq.trans (path_eq_sdiff_of_root_subset G hT r apex c haz).symm⟩

end BoundedWeights.Graph
