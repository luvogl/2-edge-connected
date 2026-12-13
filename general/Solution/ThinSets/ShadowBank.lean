module

public import Solution.ThinSets.CoverLabelConstruction
import Solution.Graph.Connectivity
import Solution.Graph.ForestPaths
import Solution.Graph.PathComponents
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Index all shadow paths by the first ordered pair of endpoints that represents them. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace WeightedECSS.Graph

variable (G : Graph)

abbrev ShadowIndex := Fin (G.n*G.n)

@[expose] def shadowPath (T : Edges G) (i : ShadowIndex G) : Edges G :=
  let p := finProdFinEquiv.symm i
  G.path T p.1 p.2

@[expose] def shadowActive (T : Edges G) (i : ShadowIndex G) : Prop :=
  G.shadow T (G.shadowPath T i) ∧ ∀ j : ShadowIndex G, j < i → G.shadowPath T j ≠ G.shadowPath T i

lemma shadowPath_exists {T P : Edges G} (h : G.shadow T P) : ∃ i : ShadowIndex G, G.shadowPath T i = P := by
  obtain ⟨u,v,he⟩ := h.2.1
  refine ⟨finProdFinEquiv (u,v),?_⟩
  simp only [shadowPath,Equiv.symm_apply_apply,he]

lemma shadowActive_exists {T P : Edges G} (h : G.shadow T P) :
    ∃ i : ShadowIndex G, G.shadowActive T i ∧ G.shadowPath T i = P := by
  let C := (univ : Finset (ShadowIndex G)).filter fun i => G.shadowPath T i = P
  obtain ⟨i,hi⟩ := G.shadowPath_exists h
  have hC : C.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let j := C.min' hC
  have hj : G.shadowPath T j = P := (mem_filter.mp (min'_mem C hC)).2
  refine ⟨j,⟨hj.symm ▸ h,?_⟩,hj⟩
  intro z hz he
  exact (not_le_of_gt hz) (min'_le C z (mem_filter.mpr ⟨mem_univ _,he.trans hj⟩))

lemma shadowActive_injective (T : Edges G) :
    Set.InjOn (G.shadowPath T) {i | G.shadowActive T i} := by
  intro i hi j hj h
  rcases lt_trichotomy i j with hlt | he | hgt
  · exact (hj.2 i hlt h).elim
  · exact he
  · exact (hi.2 j hgt h.symm).elim

lemma onPath_iff_incident {T P : Edges G} (hT : G.tree T) (hP : G.shadow T P) (v : V G) :
    G.onPath T P v ↔ ∃ e ∈ P, G.incident v e := by
  refine ⟨?_,fun ⟨e,he,hv⟩ => G.onPath_of_incident hP he hv⟩
  rintro ⟨hN,a,b,hEq,hv⟩
  have hab : a ≠ b := by
    intro he
    subst b
    obtain ⟨e,he⟩ := hN
    exact (mem_filter.mp (hEq ▸ he)).2.2 (joined_refl G _ _)
  have hJ := (path_connected G hT.1 (hT.2 a b)).1
  have hd (w z : V G) (hj : G.joined (G.path T a b) w z) (hne : w ≠ z) : 0 < G.degree (G.path T a b) w :=
    card_pos.mpr (hj {w} ⟨mem_singleton_self _,fun hz => hne (mem_singleton.mp hz).symm⟩)
  rcases hv with hv | hv | hv
  · subst v
    obtain ⟨e,he,hi⟩ := incident_of_positive_degree G (hd a b hJ hab)
    exact ⟨e,hEq.symm ▸ he,hi⟩
  · subst v
    obtain ⟨e,he,hi⟩ := incident_of_positive_degree G (hd b a (joined_symm G hJ) hab.symm)
    exact ⟨e,hEq.symm ▸ he,hi⟩
  · exact hv

end WeightedECSS.Graph
