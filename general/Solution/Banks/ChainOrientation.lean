module

public import Solution.Banks.PathOrientation
import Solution.Graph.ForestPaths
import Solution.Graph.PathComponents
import Mathlib.Tactic

/-! At an internal vertex, the incoming and outgoing connectors have opposite signs. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def connectorSideAt (e : E G) (v : V G) : Bool := decide ((G.ends e).2 = v)

private theorem cut_singleton_endpoint {A : Edges G} {e : E G} {v : V G}
    (h : e ∈ G.cut A {v}) : (G.ends e).1 = v ∨ (G.ends e).2 = v := by
  have hh := ((G.mem_cut_iff _ _ _).mp h).2
  simp only [mem_singleton] at hh
  tauto

private theorem oriented_endpoint {A : Edges G} (hA : G.paths A) {e : E G} {v : V G}
    (hv : (G.ends e).1 = v ∨ (G.ends e).2 = v) :
    G.edgeStart hA e = v ∨ G.edgeFinish hA e = v := by
  rcases G.edgeStart_finish_order hA e with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · rwa [hl,hr] at hv
  · rw [hl,hr] at hv
    exact hv.symm

private theorem oriented_side_start {A : Edges G} (hA : G.paths A) {e : E G} (he : e ∈ A) :
    G.connectorSideAt e (G.edgeStart hA e) = G.edgeFromSide hA e := by
  have hne := G.forest_ends_ne hA.1 he
  cases h : G.edgeFromSide hA e <;> simp [connectorSideAt,edgeStart,Graph.arcEnds,h,hne.symm]

private theorem oriented_side_finish {A : Edges G} (hA : G.paths A) {e : E G} (he : e ∈ A) :
    G.connectorSideAt e (G.edgeFinish hA e) = !G.edgeFromSide hA e := by
  have hne := G.forest_ends_ne hA.1 he
  cases h : G.edgeFromSide hA e <;> simp [connectorSideAt,edgeFinish,Graph.arcEnds,h,hne.symm]

private theorem edgeStart_ne_finish {A : Edges G} (hA : G.paths A) {e : E G} (he : e ∈ A) :
    G.edgeStart hA e ≠ G.edgeFinish hA e := by
  have hne := G.forest_ends_ne hA.1 he
  cases h : G.edgeFromSide hA e <;> simp [edgeStart,edgeFinish,Graph.arcEnds,h,hne,hne.symm]

private theorem prefix_contains_edge {A : Edges G} (hA : G.paths A) {e : E G} {v : V G}
    (hv : e ∈ G.cut A {v}) :
    e ∈ G.path A (G.pathRoot hA v) v ↔ G.edgeFinish hA e = v := by
  have he := (G.mem_cut_iff _ _ _).mp hv |>.1
  have hV := G.cut_singleton_endpoint hv
  obtain ⟨hNot,hStep⟩ := G.oriented_edge_path_step hA he
  rw [G.edgePathRoot_eq hA he hV] at hNot hStep
  rcases G.oriented_endpoint hA hV with hStart | hFinish
  · rw [hStart] at hNot
    have hh := G.edgeStart_ne_finish hA he
    exact iff_of_false hNot (fun h => hh (hStart.trans h.symm))
  · rw [hFinish] at hStep
    rw [hFinish,hStep]
    simp

private theorem two_cut_edges_count {A : Edges G} (hA : G.paths A) {e f : E G} {v : V G}
    (he : e ∈ G.cut A {v}) (hf : f ∈ G.cut A {v}) (hef : e ≠ f) :
    G.cut A {v} = {e,f} := by
  apply Eq.symm
  exact eq_of_subset_of_card_le (insert_subset he (singleton_subset_iff.mpr hf))
    ((hA.2 v).trans_eq (card_pair hef).symm)

theorem one_incoming_at_internal {A : Edges G} (hA : G.paths A) {e f : E G} {v : V G}
    (he : e ∈ G.cut A {v}) (hf : f ∈ G.cut A {v}) (hef : e ≠ f) :
    (G.edgeFinish hA e = v ∧ G.edgeStart hA f = v) ∨
      (G.edgeStart hA e = v ∧ G.edgeFinish hA f = v) := by
  let r := G.pathRoot hA v
  let P := G.path A r v
  have hPair := G.two_cut_edges_count hA he hf hef
  have hr : r ≠ v := by
    intro h
    have hh := G.pathRoot_degree hA v
    change G.degree A r ≤ 1 at hh
    rw [h,degree,hPair,card_pair hef] at hh
    omega
  have hJoin : G.joined P r v := (G.path_connected hA.1 (G.joined_symm
    ((G.mem_component_iff _ _ _).mp (G.pathRoot_mem hA v)))).1
  have hNon : (G.cut P {v}).Nonempty := (G.joined_symm hJoin) {v} ⟨mem_singleton_self _,fun h => hr (mem_singleton.mp h)⟩
  have hPathNon := hNon.mono (filter_subset _ _)
  have hDeg : G.degree P v = 1 := (G.path_endpoint_degree hA hPathNon).2
  have hSub : G.cut P {v} ⊆ G.cut A {v} := G.cut_mono (G.path_subset _ _ _) _
  have hMem (g : E G) (hg : g ∈ G.cut A {v}) : g ∈ P ↔ g ∈ G.cut P {v} :=
    ⟨fun h => (G.mem_cut_iff _ _ _).mpr ⟨h,((G.mem_cut_iff _ _ _).mp hg).2⟩,
      fun h => ((G.mem_cut_iff _ _ _).mp h).1⟩
  obtain ⟨g,hg⟩ := hNon
  have hgA := hSub hg
  rw [hPair] at hgA
  rcases mem_insert.mp hgA with rfl | hgA
  · have hin := (G.prefix_contains_edge hA he).mp ((hMem _ he).mpr hg)
    have hNo : f ∉ P := by
      intro h
      have hh := card_le_card (insert_subset hg (singleton_subset_iff.mpr ((hMem _ hf).mp h)))
      rw [card_pair hef] at hh
      change (G.cut P {v}).card = 1 at hDeg
      omega
    exact Or.inl ⟨hin,(G.oriented_endpoint hA (G.cut_singleton_endpoint hf)).resolve_right
      (fun hh => hNo ((G.prefix_contains_edge hA hf).mpr hh))⟩
  · obtain rfl := mem_singleton.mp hgA
    have hin := (G.prefix_contains_edge hA hf).mp ((hMem _ hf).mpr hg)
    have hNo : e ∉ P := by
      intro h
      have hh := card_le_card (insert_subset ((hMem _ he).mp h) (singleton_subset_iff.mpr hg))
      rw [card_pair hef] at hh
      change (G.cut P {v}).card = 1 at hDeg
      omega
    exact Or.inr ⟨(G.oriented_endpoint hA (G.cut_singleton_endpoint he)).resolve_right
      (fun hh => hNo ((G.prefix_contains_edge hA he).mpr hh)),hin⟩

theorem internal_connector_signs {A : Edges G} (hA : G.paths A) (sign : E G → Bool → Bool)
    {e f : E G} {v : V G} (he : e ∈ G.cut A {v}) (hf : f ∈ G.cut A {v}) (hef : e ≠ f) :
    (sign e (G.connectorSideAt e v) ^^ G.connectorChoice hA sign e) ≠
      (sign f (G.connectorSideAt f v) ^^ G.connectorChoice hA sign f) := by
  have he' := (G.mem_cut_iff _ _ _).mp he |>.1
  have hf' := (G.mem_cut_iff _ _ _).mp hf |>.1
  have hRootE := G.edgePathRoot_eq hA he' (G.cut_singleton_endpoint he)
  have hRootF := G.edgePathRoot_eq hA hf' (G.cut_singleton_endpoint hf)
  rcases G.one_incoming_at_internal hA he hf hef with ⟨hend,hstart⟩ | ⟨hstart,hend⟩
  · have hI := G.connector_choice_finish hA sign he'
    have hO := G.connector_choice_start hA sign f
    rw [← G.oriented_side_finish hA he',hend,hRootE] at hI
    rw [← G.oriented_side_start hA hf',hstart,hRootF] at hO
    rw [hI,hO]
    cases G.pathParity A (G.bankTransition sign) (G.pathRoot hA v) v <;> decide
  · have hO := G.connector_choice_start hA sign e
    have hI := G.connector_choice_finish hA sign hf'
    rw [← G.oriented_side_start hA he',hstart,hRootE] at hO
    rw [← G.oriented_side_finish hA hf',hend,hRootF] at hI
    rw [hO,hI]
    cases G.pathParity A (G.bankTransition sign) (G.pathRoot hA v) v <;> decide

end WeightedECSS.Graph
