module

public import Model
public import Solution.Graph.RootedPaths
import Solution.Graph.Connectivity
import Solution.Graph.ForestPaths

/-! Root paths have a common initial segment and an upward suffix. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

lemma joined_erase_of_avoids_endpoints {A : Edges G} {e : E G} {u v : V G}
    (h : G.joined A u v) (h₁ : ¬ G.joined A u (G.ends e).1) (h₂ : ¬ G.joined A u (G.ends e).2) :
    G.joined (A.erase e) u v := by
  by_cases he : e ∈ A
  · rw [← insert_erase he, joined_insert_iff] at h
    rcases h with h | ⟨h,_⟩ | ⟨h,_⟩
    · exact h
    · exact (h₁ (joined_mono G (erase_subset e A) h)).elim
    · exact (h₂ (joined_mono G (erase_subset e A) h)).elim
  · rwa [erase_eq_of_notMem he]

private lemma joined_erase_iff_rootedShore {T : Edges G} (hT : G.tree T) (r : V G) {e : E G} (he : e ∈ T)
    (u v : V G) : G.joined (T.erase e) u v ↔ (u ∈ G.rootedShore T r e ↔ v ∈ G.rootedShore T r e) :=
  joined_erase_iff_of_singleton_cut G (cut_rootedShore G hT r he) (hT.2 u v)

lemma root_path_membership {T : Edges G} (hT : G.tree T) (r v : V G) (f : E G) :
    f ∈ G.path T r v ↔ f ∈ T ∧ v ∈ G.rootedShore T r f := by
  rw [mem_path_iff_crosses G hT r r v f]
  simp [root_notMem_rootedShore G T r f]

private lemma rootedShore_laminar {T : Edges G} (hT : G.tree T) (r : V G) {e f : E G}
    (he : e ∈ T) (hf : f ∈ T) :
    G.rootedShore T r e ⊆ G.rootedShore T r f ∨
      G.rootedShore T r f ⊆ G.rootedShore T r e ∨
      Disjoint (G.rootedShore T r e) (G.rootedShore T r f) := by
  classical
  by_cases hef : e = f
  · exact Or.inl (hef ▸ Subset.rfl)
  let S := G.rootedShore T r e
  let R := G.rootedShore T r f
  have hends : ((G.ends f).1 ∈ S ↔ (G.ends f).2 ∈ S) :=
    (joined_erase_iff_rootedShore G hT r he _ _).mp
      (joined_of_mem G (mem_erase.mpr ⟨Ne.symm hef,hf⟩))
  have hstay {u v : V G} (huv : u ∈ S ↔ v ∈ S)
      (h₁ : ¬ (u ∈ S ↔ (G.ends f).1 ∈ S)) (h₂ : ¬ (u ∈ S ↔ (G.ends f).2 ∈ S)) :
      u ∈ R ↔ v ∈ R := by
    have hj := joined_erase_iff_rootedShore G hT r he
    have h := joined_erase_of_avoids_endpoints G (e := f) ((hj u v).mpr huv)
      (fun h => h₁ ((hj _ _).mp h)) (fun h => h₂ ((hj _ _).mp h))
    exact (joined_erase_iff_rootedShore G hT r hf u v).mp
      (joined_mono G (fun q hq => (mem_erase.mpr ⟨(mem_erase.mp hq).1,
        (mem_erase.mp (mem_erase.mp hq).2).2⟩)) h)
  by_cases h₁ : (G.ends f).1 ∈ S
  · refine Or.inr (Or.inl fun v hv => ?_)
    by_contra hn
    have hr := root_notMem_rootedShore G T r e
    have hh := hstay (iff_of_false hr hn) (fun h => hr (h.mpr h₁)) (fun h => hr (h.mpr (hends.mp h₁)))
    exact root_notMem_rootedShore G T r f (hh.mpr hv)
  obtain ⟨u,hu⟩ := rootedShore_nonempty G hT r he
  have hs (v : V G) (hv : v ∈ S) : u ∈ R ↔ v ∈ R :=
    hstay (iff_of_true hu hv) (fun h => h₁ (h.mp hu)) (fun h => h₁ (hends.mpr (h.mp hu)))
  by_cases hur : u ∈ R
  · exact Or.inl fun v hv => (hs v hv).mp hur
  · exact Or.inr (Or.inr (disjoint_left.mpr fun v hv hv' => hur ((hs v hv).mpr hv')))

lemma rooted_paths_comparable {T : Edges G} (hT : G.tree T) (r a b v : V G)
    (ha : G.path T r a ⊆ G.path T r v) (hb : G.path T r b ⊆ G.path T r v) :
    G.path T r a ⊆ G.path T r b ∨ G.path T r b ⊆ G.path T r a := by
  by_contra hn
  simp only [not_or, not_subset] at hn
  obtain ⟨⟨e,hea,heb⟩,⟨f,hfb,hfa⟩⟩ := hn
  have ⟨he, hae⟩ := (root_path_membership G hT r a e).mp hea
  have ⟨hf, hbf⟩ := (root_path_membership G hT r b f).mp hfb
  rcases rootedShore_laminar G hT r he hf with h | h | h
  · exact hfa ((root_path_membership G hT r a f).mpr ⟨hf,h hae⟩)
  · exact heb ((root_path_membership G hT r b e).mpr ⟨he,h hbf⟩)
  · exact disjoint_left.mp h ((root_path_membership G hT r v e).mp (ha hea)).2
      ((root_path_membership G hT r v f).mp (hb hfb)).2

lemma common_root_path {T : Edges G} (hT : G.tree T) (r u v : V G) :
    ∃ w, G.path T r w = G.path T r u ∩ G.path T r v := by
  classical
  let A := G.path T r u ∩ G.path T r v
  let C := (univ : Shore G).filter (fun w => G.path T r w ⊆ A)
  have hr : r ∈ C := by
    have he : G.path T r r = ∅ := eq_empty_iff_forall_notMem.mpr fun e h =>
      (mem_filter.mp h).2.2 (joined_refl G _ _)
    simp [C,he]
  obtain ⟨w,hw,hmax⟩ := exists_max_image C (fun w => (G.path T r w).card) ⟨r,hr⟩
  have hwA := (mem_filter.mp hw).2
  refine ⟨w,Subset.antisymm hwA ?_⟩
  intro e he
  have ⟨heu,hev⟩ := mem_inter.mp he
  have heT := (path_subset G T r u) heu
  have hu := (path_connected G hT.1 (hT.2 r u)).2 e heu
  have hv := (path_connected G hT.1 (hT.2 r v)).2 e hev
  have hends : ¬ ((G.ends e).1 ∈ G.rootedShore T r e ↔ (G.ends e).2 ∈ G.rootedShore T r e) :=
    ((mem_cut_iff G T _ e).mp (cut_rootedShore G hT r heT ▸ mem_singleton_self e)).2
  obtain ⟨a, ha, hau, hav⟩ : ∃ a ∈ G.rootedShore T r e,
      G.joined (G.path T r u) r a ∧ G.joined (G.path T r v) r a := by
    by_cases h : (G.ends e).1 ∈ G.rootedShore T r e
    · exact ⟨_,h,hu.1,hv.1⟩
    · by_cases h₂ : (G.ends e).2 ∈ G.rootedShore T r e
      · exact ⟨_,h₂,hu.2,hv.2⟩
      · exact (hends (iff_of_false h h₂)).elim
  have haA : G.path T r a ⊆ A := subset_inter
    (path_subset_of_joined G (path_subset G T r u) hau)
    (path_subset_of_joined G (path_subset G T r v) hav)
  have hC : a ∈ C := mem_filter.mpr ⟨mem_univ _,haA⟩
  have hle := hmax a hC
  have hsub : G.path T r a ⊆ G.path T r w := by
    rcases rooted_paths_comparable G hT r a w u (haA.trans inter_subset_left) (hwA.trans inter_subset_left) with h | h
    · exact h
    · exact (eq_of_subset_of_card_le h hle).ge
  exact hsub ((root_path_membership G hT r a e).mpr ⟨heT,ha⟩)

/-- Removing the part shared with another root path leaves a path to the same head. -/
lemma upward_suffix {T : Edges G} (hT : G.tree T) (r u v : V G) :
    ∃ w, G.path T r v \ G.path T r u = G.path T w v ∧
      (G.path T r v \ G.path T r u) ⊆ G.path T u v := by
  obtain ⟨w,hw⟩ := common_root_path G hT r u v
  refine ⟨w,?_,?_⟩
  · ext e
    by_cases he : e ∈ T
    · have hh : e ∈ G.path T r w ↔ e ∈ G.path T r u ∩ G.path T r v := by rw [hw]
      simp only [mem_inter, root_path_membership G hT r, he, true_and] at hh
      simp only [mem_sdiff, root_path_membership G hT r, mem_path_iff_crosses G hT r w v, he, true_and]
      tauto
    · simp [mem_sdiff, mem_path_iff_crosses G hT r, he]
  · intro e h
    rw [mem_sdiff, root_path_membership G hT r v e, root_path_membership G hT r u e] at h
    exact (mem_path_iff_crosses G hT r u v e).mpr ⟨h.1.1, fun he => h.2 ⟨h.1.1,he.mpr h.1.2⟩⟩

lemma path_eq_sdiff_of_root_subset {T : Edges G} (hT : G.tree T) (r a b : V G)
    (hs : G.path T r a ⊆ G.path T r b) :
    G.path T a b = G.path T r b \ G.path T r a := by
  ext e
  by_cases he : e ∈ T
  · have hp : a ∈ G.rootedShore T r e → b ∈ G.rootedShore T r e := fun hh =>
      ((root_path_membership G hT r b e).mp (hs ((root_path_membership G hT r a e).mpr ⟨he,hh⟩))).2
    simp only [mem_sdiff, root_path_membership G hT r, mem_path_iff_crosses G hT r a b, he, true_and]
    tauto
  · simp [mem_sdiff, root_path_membership G hT r, mem_path_iff_crosses G hT r a b, he]

lemma upward_path_split {T : Edges G} (hT : G.tree T) (r a b : V G)
    (h : G.path T a b ⊆ G.path T r b) :
    G.path T r a ⊆ G.path T r b ∧ G.path T a b = G.path T r b \ G.path T r a := by
  have hs : G.path T r a ⊆ G.path T r b := by
    intro e he
    have ⟨heT,ha⟩ := (root_path_membership G hT r a e).mp he
    by_contra hn
    have hb : b ∉ G.rootedShore T r e := fun hh => hn ((root_path_membership G hT r b e).mpr ⟨heT,hh⟩)
    exact hn (h ((mem_path_iff_crosses G hT r a b e).mpr ⟨heT,fun hh => hb (hh.mp ha)⟩))
  exact ⟨hs,path_eq_sdiff_of_root_subset G hT r a b hs⟩

private lemma subtract_nested_upward {T : Edges G} (hT : G.tree T) (r a b c d : V G)
    (ha : G.path T a b = G.path T r b \ G.path T r a)
    (hc : G.path T c d = G.path T r d \ G.path T r c)
    (htop : G.path T r c ⊆ G.path T r a) (hac : G.path T r a ⊆ G.path T r d) :
    ∃ w, G.path T a b \ G.path T c d = G.path T w b := by
  obtain ⟨w,hw,_⟩ := upward_suffix G hT r d b
  refine ⟨w,?_⟩
  rw [← hw,ha,hc]
  ext e
  simp only [mem_sdiff]
  have ht : e ∈ G.path T r c → e ∈ G.path T r a := fun h => htop h
  have hh : e ∈ G.path T r a → e ∈ G.path T r d := fun h => hac h
  tauto

/-- One of two overlapping upward paths can be shortened so that their union is unchanged. -/
lemma trim_upward_overlap {T : Edges G} (hT : G.tree T) (r a b c d : V G)
    (hab : G.path T a b ⊆ G.path T r b) (hcd : G.path T c d ⊆ G.path T r d)
    (h : (G.path T a b ∩ G.path T c d).Nonempty) :
    (∃ w, G.path T a b \ G.path T c d = G.path T w b) ∨
      (∃ w, G.path T c d \ G.path T a b = G.path T w d) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨hea,hec⟩ := mem_inter.mp he
  obtain ⟨ha,ha'⟩ := upward_path_split G hT r a b hab
  obtain ⟨hc,hc'⟩ := upward_path_split G hT r c d hcd
  obtain ⟨p,hp⟩ := common_root_path G hT r b d
  have heP : e ∈ G.path T r p := hp.symm ▸ mem_inter.mpr ⟨hab hea,hcd hec⟩
  have hpB : G.path T r p ⊆ G.path T r b := hp.symm ▸ inter_subset_left
  have hpD : G.path T r p ⊆ G.path T r d := hp.symm ▸ inter_subset_right
  have haP : G.path T r a ⊆ G.path T r p := by
    refine (rooted_paths_comparable G hT r a p b ha hpB).resolve_right fun hh => ?_
    exact (mem_sdiff.mp (ha' ▸ hea)).2 (hh heP)
  have hcP : G.path T r c ⊆ G.path T r p := by
    refine (rooted_paths_comparable G hT r c p d hc hpD).resolve_right fun hh => ?_
    exact (mem_sdiff.mp (hc' ▸ hec)).2 (hh heP)
  rcases rooted_paths_comparable G hT r a c p haP hcP with ht | ht
  · exact Or.inr (subtract_nested_upward G hT r c d a b hc' ha' ht (hcP.trans hpB))
  · exact Or.inl (subtract_nested_upward G hT r a b c d ha' hc' ht (haP.trans hpD))

end BoundedWeights.Graph
