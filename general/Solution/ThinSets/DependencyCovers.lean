module

public import Model
public import Solution.Graph.RootedIntervals
public import Solution.ThinSets.Cover
import Solution.Graph.ForestPaths
import Solution.Graph.RootedSegments
import Solution.ThinSets.DependencyOrder
import Solution.ThinSets.MinimalCovers

/-! The dependency arcs have increasing apex depth and at most one predecessor. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

open Graph

structure DependencyCovers (G : Graph) (T : Edges G) (r : V G) (U W : Finset (Edges G)) where
  apex : Edges G → V G
  top : Edges G → V G
  head : Edges G → V G
  threshold : Edges G → V G
  cover : Edges G → Finset (Edges G)
  privateEdge : Edges G → Edges G → E G
  apex_spec : ∀ P ∈ W, ∃ a b, P = G.path T a b ∧ G.path T r (apex P) = G.path T r a ∩ G.path T r b
  upward_path : ∀ u ∈ U, u = G.path T (top u) (head u) ∧ G.path T r (top u) ⊆ G.path T r (head u)
  cover_subset : ∀ u ∈ U, cover u ⊆ W
  cover_path : ∀ u ∈ U, u ⊆ (cover u).biUnion id
  cover_below_threshold : ∀ u ∈ U, ∀ P ∈ cover u, G.path T r (threshold u) ⊆ G.path T r (apex P)
  threshold_below_top : ∀ u ∈ U, G.path T r (threshold u) ⊆ G.path T r (top u)
  threshold_maximal : ∀ u ∈ U, ∀ z, G.path T r z ⊆ G.path T r (top u) →
    (∃ H ⊆ W, (∀ P ∈ H, G.path T r z ⊆ G.path T r (apex P)) ∧ u ⊆ H.biUnion id) →
    G.rootDepth T r z ≤ G.rootDepth T r (threshold u)
  private_spec : ∀ u ∈ U, ∀ P ∈ cover u, privateEdge u P ∈ u ∧ privateEdge u P ∈ P ∧
    ∀ Q ∈ cover u, Q ≠ P → privateEdge u P ∉ Q

variable (G : Graph)

theorem exists_dependency_covers {T : Edges G} (hT : G.tree T) {r : V G} {U W : Finset (Edges G)}
    (hU : G.reference T r U) (hW : ∀ P ∈ W, G.shadow T P) (hc : G.covers T W) :
    Nonempty (DependencyCovers G T r U W) := by
  classical
  obtain ⟨apex,hapex⟩ := exists_shadow_apices G hT r W hW
  have endpoints (u : Edges G) (hu : u ∈ U) :
      ∃ a b, u = G.path T a b ∧ G.path T r a ⊆ G.path T r b := by
    obtain ⟨a,b,he,hup⟩ := (hU.2.1 u hu).2
    exact ⟨a,b,he,(upward_path_split G hT r a b (he ▸ hup)).1⟩
  let top (u : Edges G) := if hu : u ∈ U then (endpoints u hu).choose else r
  let head (u : Edges G) := if hu : u ∈ U then (endpoints u hu).choose_spec.choose else r
  have hEnds (u : Edges G) (hu : u ∈ U) :
      u = G.path T (top u) (head u) ∧ G.path T r (top u) ⊆ G.path T r (head u) := by
    simpa only [top,head,dite_eq_left hu] using (endpoints u hu).choose_spec.choose_spec
  have huT (u : Edges G) (hu : u ∈ U) : u ⊆ T := by
    rw [(hEnds u hu).1]
    exact path_subset G T _ _
  have choices (u : Edges G) (hu : u ∈ U) :=
    exists_lowest_minimal_cover G (T := T) r (top u) W u ((huT u hu).trans hc) apex
  let threshold (u : Edges G) := if hu : u ∈ U then (choices u hu).choose else r
  let cover (u : Edges G) := if hu : u ∈ U then (choices u hu).choose_spec.choose else ∅
  have hcover (u : Edges G) (hu : u ∈ U) :
      G.path T r (threshold u) ⊆ G.path T r (top u) ∧ cover u ⊆ W ∧
        (∀ P ∈ cover u, G.path T r (threshold u) ⊆ G.path T r (apex P)) ∧ u ⊆ (cover u).biUnion id ∧
        (∀ z, G.path T r z ⊆ G.path T r (top u) →
          (∃ H ⊆ W, (∀ P ∈ H, G.path T r z ⊆ G.path T r (apex P)) ∧ u ⊆ H.biUnion id) →
          G.rootDepth T r z ≤ G.rootDepth T r (threshold u)) ∧
        ∀ P ∈ cover u, ∃ f ∈ u, f ∈ P ∧ ∀ Q ∈ cover u, Q ≠ P → f ∉ Q := by
    simpa only [threshold,cover,dite_eq_left hu,rootDepth] using (choices u hu).choose_spec.choose_spec
  obtain ⟨u,hu⟩ := hU.1
  obtain ⟨e,_⟩ := (hU.2.1 u hu).1.1
  let privateEdge (u P : Edges G) := if hu : u ∈ U then
    if hP : P ∈ cover u then ((hcover u hu).2.2.2.2.2 P hP).choose else e else e
  exact ⟨⟨apex,top,head,threshold,cover,privateEdge,hapex,hEnds,fun u hu => (hcover u hu).2.1,
    fun u hu => (hcover u hu).2.2.2.1,fun u hu => (hcover u hu).2.2.1,fun u hu => (hcover u hu).1,
    fun u hu => (hcover u hu).2.2.2.2.1, fun u hu P hP => by
      simpa only [privateEdge,dite_eq_left hu,dite_eq_left hP] using ((hcover u hu).2.2.2.2.2 P hP).choose_spec⟩⟩

namespace DependencyCovers

variable {G : Graph} {T : Edges G} {r : V G} {U W : Finset (Edges G)} (D : DependencyCovers G T r U W)

@[expose] def arc (u P Q : Edges G) :=
  u ∈ U ∧ P ∈ D.cover u ∧ Q ∈ D.cover u ∧ G.rootDepth T r (D.apex P) < G.rootDepth T r (D.apex Q) ∧
    ∀ S ∈ D.cover u, ¬ (G.rootDepth T r (D.apex P) < G.rootDepth T r (D.apex S) ∧
      G.rootDepth T r (D.apex S) < G.rootDepth T r (D.apex Q))

lemma privateEdge_on_root_path (hT : G.tree T) {u P : Edges G} (hu : u ∈ U) (hP : P ∈ D.cover u) :
    D.privateEdge u P ∈ G.path T r (D.head u) := by
  have h := (D.private_spec u hu P hP).1
  have heq := (D.upward_path u hu).1.trans
    (path_eq_sdiff_of_root_subset G hT r _ _ (D.upward_path u hu).2)
  exact (mem_sdiff.mp (Eq.mp (congrArg (fun S : Edges G => D.privateEdge u P ∈ S) heq) h)).1

lemma privateEdge_order (hT : G.tree T) {u P Q : Edges G}
    (hu : u ∈ U) (hP : P ∈ D.cover u) (hQ : Q ∈ D.cover u) (hn : P ≠ Q) :
    G.rootEdgeDepth T r (D.privateEdge u P) < G.rootEdgeDepth T r (D.privateEdge u Q) ↔
      G.rootDepth T r (D.apex P) < G.rootDepth T r (D.apex Q) := by
  obtain ⟨_,heP,heQ⟩ := D.private_spec u hu P hP
  obtain ⟨_,hfQ,hfP⟩ := D.private_spec u hu Q hQ
  have he := privateEdge_on_root_path D hT hu hP
  have hf := privateEdge_on_root_path D hT hu hQ
  have hapexP := D.apex_spec P (D.cover_subset u hu hP)
  have hapexQ := D.apex_spec Q (D.cover_subset u hu hQ)
  have hdiff : G.rootEdgeDepth T r (D.privateEdge u P) ≠ G.rootEdgeDepth T r (D.privateEdge u Q) :=
    fun h => heQ Q hQ (Ne.symm hn) ((root_edge_depth_injective G hT r (D.head u) he hf h).symm ▸ hfQ)
  refine ⟨fun h => (dependency_apex_order G hT r (D.head u) hapexP hapexQ heP
    (heQ Q hQ (Ne.symm hn)) he hfQ hf h).2.2.2,fun h => ?_⟩
  rcases lt_or_gt_of_ne hdiff with hp | hp
  · exact hp
  have hx := (dependency_apex_order G hT r (D.head u) hapexQ hapexP hfQ (hfP P hP hn) hf heP he hp).2.2.2
  exact (not_lt_of_gt h hx).elim

lemma apex_depth_injective (hT : G.tree T) {u : Edges G} (hu : u ∈ U) :
    (↑(D.cover u) : Set (Edges G)).InjOn (fun P => G.rootDepth T r (D.apex P)) := by
  intro P hP Q hQ he
  by_contra hn
  obtain ⟨_,_,heQ⟩ := D.private_spec u hu P hP
  have hfQ := (D.private_spec u hu Q hQ).2.1
  have he' := privateEdge_on_root_path D hT hu hP
  have hf' := privateEdge_on_root_path D hT hu hQ
  have hd : G.rootEdgeDepth T r (D.privateEdge u P) ≠ G.rootEdgeDepth T r (D.privateEdge u Q) :=
    fun h => heQ Q hQ (Ne.symm hn) ((root_edge_depth_injective G hT r (D.head u) he' hf' h).symm ▸ hfQ)
  rcases lt_or_gt_of_ne hd with h | h
  · exact (ne_of_lt ((privateEdge_order D hT hu hP hQ hn).mp h)) he
  · exact (ne_of_lt ((privateEdge_order D hT hu hQ hP (Ne.symm hn)).mp h)) he.symm

lemma arc_private_edge (hT : G.tree T) {u P Q : Edges G} (h : D.arc u P Q) :
    G.path T r (D.apex P) ⊆ G.path T r (D.apex Q) ∧ G.path T r (D.apex Q) ⊆ G.path T r (D.head u) ∧
      D.privateEdge u P ∈ G.path T (D.apex P) (D.apex Q) := by
  obtain ⟨hu,hP,hQ,hdepth,_⟩ := h
  have hn : P ≠ Q := fun h => (ne_of_lt hdepth) (congrArg (fun P => G.rootDepth T r (D.apex P)) h)
  have horder := (privateEdge_order D hT hu hP hQ hn).mpr hdepth
  obtain ⟨_,heP,heQ⟩ := D.private_spec u hu P hP
  have hfQ := (D.private_spec u hu Q hQ).2.1
  obtain ⟨hpq,hqr,hel,_⟩ := dependency_apex_order G hT r (D.head u)
    (D.apex_spec P (D.cover_subset u hu hP)) (D.apex_spec Q (D.cover_subset u hu hQ))
    heP (heQ Q hQ (Ne.symm hn)) (privateEdge_on_root_path D hT hu hP)
    hfQ (privateEdge_on_root_path D hT hu hQ) horder
  exact ⟨hpq,hqr,hel⟩

lemma arc_entering_edge (hT : G.tree T) {u P Q : Edges G} (h : D.arc u P Q) :
    ∀ f ∈ G.path T r (D.apex Q), G.rootEdgeDepth T r f = G.rootDepth T r (D.apex Q) → f ∈ u := by
  obtain ⟨hpq,hqr,hel⟩ := arc_private_edge D hT h
  obtain ⟨hu,hP,_,_,_⟩ := h
  have heU := (D.private_spec u hu P hP).1
  have hel' := ((root_interval_edges G hT r (D.apex P) (D.apex Q) (D.head u)
    hpq hqr (privateEdge_on_root_path D hT hu hP)).mp hel).2
  have heU' : D.privateEdge u P ∈ G.path T (D.top u) (D.head u) :=
    Eq.mp (congrArg (fun S : Edges G => D.privateEdge u P ∈ S) (D.upward_path u hu).1) heU
  rw [(D.upward_path u hu).1]
  exact dependency_arc_enters_up_link G hT r (D.top u) (D.head u) (D.apex Q)
    (D.upward_path u hu).2 hqr heU' hel'

theorem arc_unique_parent (hT : G.tree T) (hU : G.reference T r U) {u v P Q R : Edges G}
    (h : D.arc u P Q) (h' : D.arc v R Q) : u = v ∧ P = R := by
  have hne : r ≠ D.apex Q := by
    intro heq
    have hz : G.rootDepth T r (D.apex Q) = 0 := by rw [← heq]; simp [rootDepth,path_self G]
    exact (Nat.not_lt_zero _) (h.2.2.2.1.trans_eq hz)
  obtain ⟨e,he,hdepth⟩ := exists_last_root_edge G hT r (D.apex Q) hne
  have heu := arc_entering_edge D hT h e he hdepth
  have hev := arc_entering_edge D hT h' e he hdepth
  have huv : u = v := by
    by_contra hn
    exact disjoint_left.mp (hU.2.2 u h.1 v h'.1 hn) heu hev
  subst v
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy (G.rootDepth T r (D.apex P)) (G.rootDepth T r (D.apex R)) with hPR | hPR | hRP
  · exact (h.2.2.2.2 R h'.2.1 ⟨hPR,h'.2.2.2.1⟩).elim
  · exact apex_depth_injective D hT h.1 h.2.1 h'.2.1 hPR
  · exact (h'.2.2.2.2 P h.2.1 ⟨hRP,h.2.2.2.1⟩).elim

end DependencyCovers

end WeightedECSS
