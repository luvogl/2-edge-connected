module

public import Model
import Solution.Graph.Connectivity
import Solution.Graph.ForestPaths
import Solution.Graph.RootedPaths
import Solution.Graph.RootedSegments

/-! Ancestry and lowest common ancestors in the cut-defined tree model. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

lemma mem_path_iff_root_difference {T : Edges G} (hT : G.tree T) (r u v : V G) (f : E G) :
    f ∈ G.path T u v ↔ ¬ (f ∈ G.path T r u ↔ f ∈ G.path T r v) := by
  rw [mem_path_iff_crosses G hT r u v f, root_path_membership G hT r u f, root_path_membership G hT r v f]
  tauto

lemma root_paths_injective {T : Edges G} (hT : G.tree T) (r : V G) :
    Function.Injective (G.path T r) := by
  intro u v heq
  have h0 : G.path T u v = ∅ := eq_empty_iff_forall_notMem.mpr fun e he =>
    (mem_path_iff_root_difference G hT r u v e).mp he (heq ▸ Iff.rfl)
  have hj := (path_connected G hT.1 (hT.2 u v)).1
  rw [h0] at hj
  exact (mem_singleton.mp (((joined_iff G _ _ _).mp hj {u} (by simp [cut])).mp (mem_singleton_self u))).symm

lemma path_lca_split {T : Edges G} (hT : G.tree T) (r u v a : V G)
    (ha : G.path T r a = G.path T r u ∩ G.path T r v) :
    G.path T u v = G.path T a u ∪ G.path T a v ∧ Disjoint (G.path T a u) (G.path T a v) := by
  have hu : G.path T a u = G.path T r u \ G.path T r a :=
    path_eq_sdiff_of_root_subset G hT r a u (ha.symm ▸ inter_subset_left)
  have hv : G.path T a v = G.path T r v \ G.path T r a :=
    path_eq_sdiff_of_root_subset G hT r a v (ha.symm ▸ inter_subset_right)
  refine ⟨?_,?_⟩
  · ext e
    simp only [mem_path_iff_root_difference G hT r u v,hu,hv,ha,mem_union,mem_sdiff,mem_inter]
    tauto
  · rw [hu,hv,ha]
    exact disjoint_left.mpr fun _ he hf => (mem_sdiff.mp he).2 (mem_inter.mpr ⟨(mem_sdiff.mp he).1,(mem_sdiff.mp hf).1⟩)

lemma edge_root_path_order {T : Edges G} (hT : G.tree T) (r : V G) {e : E G} (he : e ∈ T) :
    (G.path T r (G.ends e).1 = insert e (G.path T r (G.ends e).2) ∧ e ∉ G.path T r (G.ends e).2) ∨
    (G.path T r (G.ends e).2 = insert e (G.path T r (G.ends e).1) ∧ e ∉ G.path T r (G.ends e).1) := by
  classical
  let A := G.path T r (G.ends e).1
  let B := G.path T r (G.ends e).2
  have h (f : E G) : f = e ↔ ¬ (f ∈ A ↔ f ∈ B) := by
    rw [← mem_singleton, ← path_of_edge G hT.1 he]
    exact mem_path_iff_root_difference G hT r _ _ f
  have hnom (f : E G) (hf : f ≠ e) : f ∈ A ↔ f ∈ B := by
    by_contra hn
    exact hf ((h f).mpr hn)
  have hxor := (h e).mp rfl
  by_cases heA : e ∈ A
  · have heB : e ∉ B := fun hb => hxor (iff_of_true heA hb)
    refine Or.inl ⟨?_,heB⟩
    ext f
    by_cases hf : f = e
    · subst f
      exact ⟨fun _ => mem_insert_self _ _,fun _ => heA⟩
    · simpa only [mem_insert,hf,false_or] using hnom f hf
  · have heB : e ∈ B := by by_contra hn; exact hxor (iff_of_false heA hn)
    refine Or.inr ⟨?_,heA⟩
    ext f
    by_cases hf : f = e
    · subst f
      exact ⟨fun _ => mem_insert_self _ _,fun _ => heB⟩
    · simpa only [mem_insert,hf,false_or] using (hnom f hf).symm

private lemma path_incidence_of_joined {P : Edges G} {u v w : V G}
    (hw : G.joined (G.path P u v) u w) :
    w = u ∨ w = v ∨ ∃ e ∈ G.path P u v, (G.ends e).1 = w ∨ (G.ends e).2 = w := by
  by_cases he : w = u
  · exact Or.inl he
  obtain ⟨e,hec⟩ := joined_symm G hw {w} ⟨mem_singleton_self _,fun h => he (mem_singleton.mp h).symm⟩
  obtain ⟨he,hn⟩ := (mem_cut_iff G _ _ _).mp hec
  refine Or.inr (Or.inr ⟨e,he,?_⟩)
  by_contra h
  push Not at h
  exact hn (by simp [h.1,h.2])

lemma onPath_iff_incident_or_endpoint {P : Edges G} (hP : G.forest P) {u v w : V G}
    (hj : G.joined P u v) :
    G.onPath P (G.path P u v) w ↔ (G.path P u v).Nonempty ∧
      (w = u ∨ w = v ∨ ∃ e ∈ G.path P u v, (G.ends e).1 = w ∨ (G.ends e).2 = w) :=
  ⟨fun hw => ⟨hw.1,path_incidence_of_joined G (onPath_joined G hP hj hw)⟩,fun h => ⟨h.1,u,v,rfl,h.2⟩⟩

private lemma edge_in_lca_leg {T : Edges G} (hT : G.tree T) (r a u : V G)
    (hau : G.path T r a ⊆ G.path T r u) {e : E G} (he : e ∈ G.path T a u) {w : V G}
    (hw : (G.ends e).1 = w ∨ (G.ends e).2 = w) :
    G.path T r a ⊆ G.path T r w ∧ G.path T r w ⊆ G.path T r u := by
  classical
  have hleg := path_eq_sdiff_of_root_subset G hT r a u hau
  have ⟨her,hea⟩ := mem_sdiff.mp (hleg ▸ he)
  have heT := path_subset G T a u he
  have hends := (path_connected G hT.1 (hT.2 r u)).2 e her
  have hsub₁ := path_subset_of_joined G (path_subset G T r u) hends.1
  have hsub₂ := path_subset_of_joined G (path_subset G T r u) hends.2
  have hsub {x y : V G} (hx : G.path T r x ⊆ G.path T r u) (hy : G.path T r y ⊆ G.path T r u)
      (hxy : G.path T r y = insert e (G.path T r x)) : G.path T r a ⊆ G.path T r x ∧ G.path T r a ⊆ G.path T r y := by
    have hmem : e ∈ G.path T r y := hxy ▸ mem_insert_self _ _
    have h₁ : G.path T r a ⊆ G.path T r y :=
      (rooted_paths_comparable G hT r a y u hau hy).resolve_right (fun h => hea (h hmem))
    have h₂ : G.path T r a ⊆ G.path T r x := by
      intro f hf
      have hm := h₁ hf
      rw [hxy,mem_insert] at hm
      exact hm.resolve_left (fun h => hea (h ▸ hf))
    exact ⟨h₂,h₁⟩
  have ha : G.path T r a ⊆ G.path T r (G.ends e).1 ∧ G.path T r a ⊆ G.path T r (G.ends e).2 := by
    rcases edge_root_path_order G hT r heT with ⟨h,_⟩ | ⟨h,_⟩
    · exact (hsub hsub₂ hsub₁ h).symm
    · exact hsub hsub₁ hsub₂ h
  rcases hw with h | h
  · exact h ▸ ⟨ha.1,hsub₁⟩
  · exact h ▸ ⟨ha.2,hsub₂⟩

/-- The vertices on a tree path are the descendants of its apex on either endpoint's root path. -/
theorem onPath_iff_lca_ancestor {T : Edges G} (hT : G.tree T) (r u v a w : V G)
    (h : (G.path T u v).Nonempty) (ha : G.path T r a = G.path T r u ∩ G.path T r v) :
    G.onPath T (G.path T u v) w ↔ G.path T r a ⊆ G.path T r w ∧
      (G.path T r w ⊆ G.path T r u ∨ G.path T r w ⊆ G.path T r v) := by
  have hau : G.path T r a ⊆ G.path T r u := ha.symm ▸ inter_subset_left
  have hav : G.path T r a ⊆ G.path T r v := ha.symm ▸ inter_subset_right
  have hsplit := (path_lca_split G hT r u v a ha).1
  refine ⟨?_,?_⟩
  · intro hw
    obtain ⟨_,hw⟩ := (onPath_iff_incident_or_endpoint G hT.1 (hT.2 u v)).mp hw
    rcases hw with rfl | rfl | ⟨e,he,hw⟩
    · exact ⟨hau,Or.inl Subset.rfl⟩
    · exact ⟨hav,Or.inr Subset.rfl⟩
    rw [hsplit,mem_union] at he
    rcases he with he | he
    · obtain ⟨h₁,h₂⟩ := edge_in_lca_leg G hT r a u hau he hw
      exact ⟨h₁,Or.inl h₂⟩
    · obtain ⟨h₁,h₂⟩ := edge_in_lca_leg G hT r a v hav he hw
      exact ⟨h₁,Or.inr h₂⟩
  · rintro ⟨haw,hw⟩
    have hleg (b : V G) (hab : G.path T r a ⊆ G.path T r b) (hwb : G.path T r w ⊆ G.path T r b)
        (hb : G.path T a b ⊆ G.path T u v) : G.path T a w ⊆ G.path T u v := by
      rw [path_eq_sdiff_of_root_subset G hT r a w haw]
      rw [path_eq_sdiff_of_root_subset G hT r a b hab] at hb
      exact (sdiff_subset_sdiff hwb Subset.rfl).trans hb
    have hsub : G.path T a w ⊆ G.path T u v := hw.elim
      (fun hp => hleg u hau hp (hsplit.symm ▸ subset_union_left))
      (fun hp => hleg v hav hp (hsplit.symm ▸ subset_union_right))
    have hjoin := joined_mono G hsub (path_connected G hT.1 (hT.2 a w)).1
    have hJua : G.joined (G.path T u v) u a :=
      joined_symm G (joined_mono G (hsplit.symm ▸ subset_union_left) (path_connected G hT.1 (hT.2 a u)).1)
    exact ⟨h,u,v,rfl,path_incidence_of_joined G (joined_trans G hJua hjoin)⟩

end BoundedWeights.Graph
