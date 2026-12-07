module

public import Model
import Solution.Graph.ComponentEdges
import Solution.Graph.Connectivity
import Solution.Graph.ForestPaths
import Solution.Graph.RootedSegments

/-! Compare root paths within one forest component. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph) {P : Edges G} {C : Shore G}

private lemma component_joined (hC : C ∈ G.components P) {u v : V G} (hu : u ∈ C) (hv : v ∈ C) :
    G.joined P u v :=
  joined_mono G (fun _ he => ((mem_componentEdges G).mp he).1) (joined_componentEdges_of_mem G hC hu hv)

private lemma root_mem (hC : C ∈ G.components P) {r u : V G} (hr : r ∈ C) (hu : u ∈ C)
    {e : E G} (he : e ∈ P) : e ∈ G.path P r u ↔ u ∈ G.rootedShore P r e := by
  simp only [Graph.path,mem_filter,he,true_and,component_joined G hC hr hu,mem_rootedShore]

private lemma component_path_subset (hC : C ∈ G.components P) {u v : V G} (hu : u ∈ C) (hv : v ∈ C) :
    G.path P u v ⊆ G.componentEdges P C :=
  path_subset_of_joined G (fun _ he => ((mem_componentEdges G).mp he).1)
    (joined_componentEdges_of_mem G hC hu hv)

private lemma erase_iff (hP : G.forest P) (hC : C ∈ G.components P) {r u v : V G}
    (hr : r ∈ C) (hu : u ∈ C) (hv : v ∈ C) {e : E G} (he : e ∈ G.componentEdges P C) :
    G.joined (P.erase e) u v ↔ (u ∈ G.rootedShore P r e ↔ v ∈ G.rootedShore P r e) := by
  obtain ⟨heP,heC⟩ := (mem_componentEdges G).mp he
  exact joined_erase_iff_of_singleton_cut G
    (cut_rootedShore_of_joined G hP heP (component_joined G hC hr heC)) (component_joined G hC hu hv)

lemma component_root_paths_comparable (hP : G.forest P) (hC : C ∈ G.components P)
    {r a b t : V G} (hr : r ∈ C) (ha : a ∈ C) (hb : b ∈ C) (ht : t ∈ C)
    (ha' : G.path P r a ⊆ G.path P r t) (hb' : G.path P r b ⊆ G.path P r t) :
    G.path P r a ⊆ G.path P r b ∨ G.path P r b ⊆ G.path P r a := by
  classical
  by_contra h
  simp only [not_or,not_subset] at h
  obtain ⟨⟨e,hea,heb⟩,⟨f,hfb,hfa⟩⟩ := h
  have heP := path_subset G P r a hea
  have hfP := path_subset G P r b hfb
  have heC := component_path_subset G hC hr ha hea
  have hfC := component_path_subset G hC hr hb hfb
  have hf₁ := ((mem_componentEdges G).mp hfC).2
  have hf₂ := (componentEnds G hC hfP).mp hf₁
  have hef : e ≠ f := fun he => hfa (he ▸ hea)
  let S := G.rootedShore P r e
  let R := G.rootedShore P r f
  have hEnd : (G.ends f).1 ∈ S ↔ (G.ends f).2 ∈ S :=
    (erase_iff G hP hC hr hf₁ hf₂ heC).mp (joined_of_mem G (mem_erase.mpr ⟨hef.symm,hfP⟩))
  have hstay {u v : V G} (hu : u ∈ C) (hv : v ∈ C) (huv : u ∈ S ↔ v ∈ S)
      (h₁ : ¬ (u ∈ S ↔ (G.ends f).1 ∈ S)) (h₂ : ¬ (u ∈ S ↔ (G.ends f).2 ∈ S)) :
      u ∈ R ↔ v ∈ R := by
    have h' := joined_erase_of_avoids_endpoints G (e := f) ((erase_iff G hP hC hr hu hv heC).mpr huv)
      (fun h => h₁ ((erase_iff G hP hC hr hu hf₁ heC).mp h)) (fun h => h₂ ((erase_iff G hP hC hr hu hf₂ heC).mp h))
    exact (erase_iff G hP hC hr hu hv hfC).mp (joined_mono G
      (fun _ hq => mem_erase.mpr ⟨(mem_erase.mp hq).1,(mem_erase.mp (mem_erase.mp hq).2).2⟩) h')
  by_cases h₁ : (G.ends f).1 ∈ S
  · have hrS : r ∉ S := root_notMem_rootedShore G P r e
    have hbS : b ∉ S := fun h => heb ((root_mem G hC hr hb heP).mpr h)
    have hEq := hstay hr hb (iff_of_false hrS hbS)
      (fun h => hrS (h.mpr h₁)) (fun h => hrS (h.mpr (hEnd.mp h₁)))
    exact root_notMem_rootedShore G P r f (hEq.mpr ((root_mem G hC hr hb hfP).mp hfb))
  · have haS := (root_mem G hC hr ha heP).mp hea
    have htS := (root_mem G hC hr ht heP).mp (ha' hea)
    have hEq := hstay ha ht (iff_of_true haS htS)
      (fun h => h₁ (h.mp haS)) (fun h => h₁ (hEnd.mpr (h.mp haS)))
    exact hfa ((root_mem G hC hr ha hfP).mpr (hEq.mpr ((root_mem G hC hr ht hfP).mp (hb' hfb))))

lemma component_path_eq_sdiff_of_root_subset (hP : G.forest P) (hC : C ∈ G.components P)
    {r a b : V G} (hr : r ∈ C) (ha : a ∈ C) (hb : b ∈ C) (hs : G.path P r a ⊆ G.path P r b) :
    G.path P a b = G.path P r b \ G.path P r a := by
  classical
  ext e
  by_cases he : e ∈ G.componentEdges P C
  · have heP := ((mem_componentEdges G).mp he).1
    have ha' := root_mem G hC hr ha heP
    have hb' := root_mem G hC hr hb heP
    have himp : a ∈ G.rootedShore P r e → b ∈ G.rootedShore P r e :=
      fun h => hb'.mp (hs (ha'.mpr h))
    rw [mem_sdiff,ha',hb']
    change e ∈ P.filter (fun f => G.joined P a b ∧ ¬ G.joined (P.erase f) a b) ↔ _
    simp only [mem_filter,heP,component_joined G hC ha hb,true_and,erase_iff G hP hC hr ha hb he]
    tauto
  · have h₁ : e ∉ G.path P a b := fun h => he (component_path_subset G hC ha hb h)
    have h₂ : e ∉ G.path P r b := fun h => he (component_path_subset G hC hr hb h)
    simp [h₁,h₂]

end BoundedWeights.Graph
