module

public import Solution.ThinSets.CoverLabels

/-! Recover the same cover from the vertex bags and marked edges it induces. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

@[expose] def CoverLabels.ofCover (G : Graph) (T : Edges G) (C W : Finset (Edges G)) : CoverLabels G where
  bag v := C.filter fun P => G.onPath T P v
  mark e := decide (e ∈ W.biUnion id)

lemma CoverLabels.ofCover_mark {G : Graph} {T P : Edges G} {C U W : Finset (Edges G)} {r : V G}
    (hU : G.reference T r U) (hW : W ⊆ U) (hPU : P ∈ U) {e : E G} (he : e ∈ P) :
    (CoverLabels.ofCover G T C W).mark e = true ↔ P ∈ W := by
  simp only [CoverLabels.ofCover,decide_eq_true_eq,mem_biUnion,id_eq]
  refine ⟨?_,fun h => ⟨P,h,he⟩⟩
  rintro ⟨Q,hQ,heQ⟩
  have hEq : Q = P := by
    by_contra hn
    exact disjoint_left.mp (hU.2.2 Q (hW hQ) P hPU hn) heQ he
  exact hEq ▸ hQ

theorem CoverLabels.ofCover_valid {G : Graph} {T : Edges G} {C U W : Finset (Edges G)} {r : V G} {b : ℕ}
    (hU : G.reference T r U) (h : G.pricedCover T b U C W) :
    (CoverLabels.ofCover G T C W).valid T b U := by
  have hW : W ⊆ U := h.2.trans (drop_subset G U C)
  let A := CoverLabels.ofCover G T C W
  refine ⟨?_,?_,?_,?_⟩
  · intro v
    refine ⟨h.1.2 v,?_⟩
    intro P hP
    exact ⟨h.1.1 P (mem_filter.mp hP).1,(mem_filter.mp hP).2⟩
  · intro e _ P he
    constructor
    · intro hp
      have hP := (mem_filter.mp hp).1
      exact mem_filter.mpr ⟨hP,G.onPath_of_incident (h.1.1 P hP) he (Or.inr rfl)⟩
    · intro hp
      have hP := (mem_filter.mp hp).1
      exact mem_filter.mpr ⟨hP,G.onPath_of_incident (h.1.1 P hP) he (Or.inl rfl)⟩
  · intro P hP e he f hf _ _ _
    exact Bool.eq_iff_iff.mpr ((CoverLabels.ofCover_mark (C := C) hU hW hP he).trans
      (CoverLabels.ofCover_mark (C := C) hU hW hP hf).symm)
  · intro e _ he
    have hh : e ∈ W.biUnion id := of_decide_eq_true he
    obtain ⟨P,hP,heP⟩ := mem_biUnion.mp hh
    have hC : e ∈ C.biUnion id := (drop_spec G).mp (h.2 hP) |>.2 heP
    obtain ⟨Q,hQ,heQ⟩ := mem_biUnion.mp hC
    exact ⟨Q,mem_filter.mpr ⟨hQ,G.onPath_of_incident (h.1.1 Q hQ) heQ (Or.inl rfl)⟩,heQ⟩

theorem CoverLabels.ofCover_shadows {G : Graph} {T : Edges G} {C W : Finset (Edges G)} {b : ℕ}
    (h : G.thin T b C) : (CoverLabels.ofCover G T C W).shadows = C := by
  ext P
  constructor
  · intro hP
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hP
    exact (mem_filter.mp hv).1
  · intro hP
    have hShadow := h.1 P hP
    obtain ⟨e,he⟩ := hShadow.1
    let v := (G.ends e).1
    exact mem_biUnion.mpr ⟨v,mem_univ _,mem_filter.mpr ⟨hP,G.onPath_of_incident hShadow he (Or.inl rfl)⟩⟩

theorem CoverLabels.ofCover_backups {G : Graph} {T : Edges G} {C U W : Finset (Edges G)} {r : V G}
    (hU : G.reference T r U) (hW : W ⊆ U) : (CoverLabels.ofCover G T C W).backups U = W := by
  ext P
  constructor
  · intro hP
    obtain ⟨hPU,e,heP,hm⟩ := mem_filter.mp hP
    exact (CoverLabels.ofCover_mark hU hW hPU heP).mp hm
  · intro hP
    have hPU := hW hP
    obtain ⟨e,heP⟩ := (hU.2.1 P hPU).1.1
    exact mem_filter.mpr ⟨hPU,e,heP,(CoverLabels.ofCover_mark (C := C) hU hW hPU heP).mpr hP⟩

end BoundedWeights.Graph
