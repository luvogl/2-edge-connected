module

public import Solution.Graph.RootedIntervals
public import Solution.Graph.ForestPaths
import Solution.Graph.AncestorPaths
import Solution.Graph.Connectivity

/-! Give each tree edge a parent and child endpoint, ordered by depth. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

@[expose] def rootEnds (T : Edges G) (r : V G) (e : E G) : V G × V G :=
  let (u,v) := G.ends e
  if G.rootDepth T r u < G.rootDepth T r v then (u,v) else (v,u)

lemma rootEnds_incident (T : Edges G) (r : V G) (e : E G) (v : V G) :
    G.incident v e ↔ (G.rootEnds T r e).1 = v ∨ (G.rootEnds T r e).2 = v := by
  unfold incident rootEnds
  dsimp only
  split
  · rfl
  · exact or_comm

lemma rootEnds_order {T : Edges G} (hT : G.tree T) (r : V G) {e : E G} (he : e ∈ T) :
    let a := (G.rootEnds T r e).1
    let b := (G.rootEnds T r e).2
    G.path T r b = insert e (G.path T r a) ∧ e ∉ G.path T r a ∧
      G.rootDepth T r a + 1 = G.rootDepth T r b ∧ G.rootEdgeDepth T r e = G.rootDepth T r b := by
  have hStep (a b : V G) (heq : G.path T r b = insert e (G.path T r a))
      (hn : e ∉ G.path T r a) : G.rootDepth T r a + 1 = G.rootDepth T r b := by
    rw [rootDepth,rootDepth,heq,card_insert_of_notMem hn]
  rcases edge_root_path_order G hT r he with ⟨h₁,hn⟩ | ⟨h₂,hn⟩
  · have h := hStep _ _ h₁ hn
    have ht : ¬ G.rootDepth T r (G.ends e).1 < G.rootDepth T r (G.ends e).2 := by omega
    have hmax := max_eq_left (show G.rootDepth T r (G.ends e).2 ≤ G.rootDepth T r (G.ends e).1 by omega)
    simpa only [rootEnds,ite_eq_right ht,rootEdgeDepth,hmax] using
      (show _ ∧ _ ∧ _ ∧ G.rootDepth T r (G.ends e).1 = G.rootDepth T r (G.ends e).1 from ⟨h₁,hn,h,rfl⟩)
  · have h := hStep _ _ h₂ hn
    have ht : G.rootDepth T r (G.ends e).1 < G.rootDepth T r (G.ends e).2 := by omega
    have hmax := max_eq_right (show G.rootDepth T r (G.ends e).1 ≤ G.rootDepth T r (G.ends e).2 by omega)
    simpa only [rootEnds,ite_eq_left ht,rootEdgeDepth,hmax] using
      (show _ ∧ _ ∧ _ ∧ G.rootDepth T r (G.ends e).2 = G.rootDepth T r (G.ends e).2 from ⟨h₂,hn,h,rfl⟩)

lemma rootEnds_child_ne_root {T : Edges G} (hT : G.tree T) (r : V G) {e : E G} (he : e ∈ T) :
    (G.rootEnds T r e).2 ≠ r := by
  have h := (G.rootEnds_order hT r he).2.2.1
  have hZero : G.rootDepth T r r = 0 := by
    simp [rootDepth,path,joined_refl]
  intro hr
  rw [hr,hZero] at h
  omega

lemma rootEnds_child_unique {T : Edges G} (hT : G.tree T) (r : V G) {e f : E G} (he : e ∈ T) (hf : f ∈ T)
    (h : (G.rootEnds T r e).2 = (G.rootEnds T r f).2) : e = f := by
  have hE := G.rootEnds_order hT r he
  have hF := G.rootEnds_order hT r hf
  have he' : e ∈ G.path T r (G.rootEnds T r e).2 := hE.1.symm ▸ mem_insert_self _ _
  have hf' : f ∈ G.path T r (G.rootEnds T r f).2 := hF.1.symm ▸ mem_insert_self _ _
  apply root_edge_depth_injective G hT r (G.rootEnds T r e).2 he' (h.symm ▸ hf')
  exact hE.2.2.2.trans ((congrArg (G.rootDepth T r) h).trans hF.2.2.2.symm)

lemma rootEnds_child_exists {T : Edges G} (hT : G.tree T) (r v : V G) (hv : r ≠ v) :
    ∃ e ∈ T, (G.rootEnds T r e).2 = v := by
  obtain ⟨e,he,hdepth⟩ := exists_last_root_edge G hT r v hv
  have ht := path_subset G T r v he
  refine ⟨e,ht,root_paths_injective G hT r ?_⟩
  have hDepth := (G.rootEnds_order hT r ht).2.2.2
  have hLe : G.path T r (G.rootEnds T r e).2 ⊆ G.path T r v := by
    obtain ⟨h₁,h₂⟩ := (path_connected G hT.1 (hT.2 r v)).2 e he
    have hu := path_subset_of_joined G (path_subset G T r v) h₁
    have hw := path_subset_of_joined G (path_subset G T r v) h₂
    unfold rootEnds
    dsimp only
    split
    · exact hw
    · exact hu
  exact eq_of_subset_of_card_le hLe ((hdepth.symm.trans hDepth).le)


end BoundedWeights.Graph
