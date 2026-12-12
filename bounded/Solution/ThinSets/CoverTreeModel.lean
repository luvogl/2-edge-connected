module

public import Solution.ThinSets.BagStates
public import Solution.Graph.RootedTreeEdges
public import Solution.Optimization.TreeMarginals

/-! View the cover labels as legal states and compatible pairs on a rooted tree. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

lemma rootEnds_backup_agreement {T : Edges G} (hT : G.tree T) {r : V G} {U : Finset (Edges G)}
    (hU : G.reference T r U) {P : Edges G} (hP : P ∈ U) {e f : E G} (he : e ∈ P) (hf : f ∈ P)
    {v : V G} (hve : G.incident v e) (hvf : G.incident v f) :
    e = f ∨ (G.rootEnds T r e).2 = v ∨ (G.rootEnds T r f).2 = v := by
  obtain ⟨_,a,w,_,hSub⟩ := hU.2.1 P hP
  have het := path_subset G T r w (hSub he)
  have hft := path_subset G T r w (hSub hf)
  rcases (G.rootEnds_incident T r e v).mp hve with hl | hr
  · rcases (G.rootEnds_incident T r f v).mp hvf with hl' | hr'
    · refine Or.inl (root_edge_depth_injective G hT r w (hSub he) (hSub hf) ?_)
      rw [(G.rootEnds_order hT r het).2.2.2,(G.rootEnds_order hT r hft).2.2.2,
        ← (G.rootEnds_order hT r het).2.2.1,← (G.rootEnds_order hT r hft).2.2.1,hl,hl']
    · exact Or.inr (Or.inr hr')
  · exact Or.inr (Or.inl hr)


abbrev CoverState (G : Graph) (b : ℕ) := BagState (G.n*G.n) b

@[expose] def coverBag (T : Edges G) {b : ℕ} (s : CoverState G b) : Finset (Edges G) :=
  s.indices.image (G.shadowPath T)

@[expose] def stateAllowed (T : Edges G) (r : V G) (U : Finset (Edges G)) {b : ℕ}
    (v : V G) (s : CoverState G b) : Prop :=
  (∀ i ∈ s.indices, G.shadowActive T i ∧ G.onPath T (G.shadowPath T i) v) ∧
    (s.2 = true → ∃ e ∈ T, (G.rootEnds T r e).2 = v ∧
      (∃ P ∈ U, e ∈ P) ∧ ∃ i ∈ s.indices, e ∈ G.shadowPath T i)

@[expose] def stateCompatible (T : Edges G) (r : V G) (U : Finset (Edges G)) {b : ℕ}
    (e : E G) (a b' : CoverState G b) : Prop :=
  (a.indices.filter (fun i => e ∈ G.shadowPath T i)) = (b'.indices.filter (fun i => e ∈ G.shadowPath T i)) ∧
    (∀ f ∈ T, (G.rootEnds T r f).2 = (G.rootEnds T r e).1 →
      (∃ P ∈ U, e ∈ P ∧ f ∈ P) → a.2 = b'.2)

@[expose] def coverTree (T : Edges G) (hT : G.tree T) (r : V G) (U : Finset (Edges G)) (b : ℕ) :
    TreeConstraints (V G) T (CoverState G b) where
  parent e := (G.rootEnds T r e.val).1
  child e := (G.rootEnds T r e.val).2
  rank := G.rootDepth T r
  child_injective := fun e f he => Subtype.ext (G.rootEnds_child_unique hT r e.property f.property he)
  rank_increases e := by
    have h := (G.rootEnds_order hT r e.property).2.2.1
    omega
  allowed := G.stateAllowed T r U
  compatible e := G.stateCompatible T r U e.val

@[expose] def stateLabels (T : Edges G) (r : V G) {b : ℕ} (a : V G → CoverState G b) : CoverLabels G where
  bag v := G.coverBag T (a v)
  mark e := a (G.rootEnds T r e).2 |>.2

lemma stateLabels_shadow_agrees {T : Edges G} {r : V G} {U : Finset (Edges G)} {b : ℕ}
    {a : V G → CoverState G b} (hT : G.tree T) (h : (G.coverTree T hT r U b).assignment a)
    {e : E G} (he : e ∈ T) {P : Edges G} (hP : e ∈ P) :
    P ∈ (G.stateLabels T r a).bag (G.rootEnds T r e).1 ↔
      P ∈ (G.stateLabels T r a).bag (G.rootEnds T r e).2 := by
  let s := a (G.rootEnds T r e).1
  let t := a (G.rootEnds T r e).2
  have ha : G.stateCompatible T r U e s t := h.2 ⟨e,he⟩
  change P ∈ s.indices.image _ ↔ P ∈ t.indices.image _
  constructor
  · intro hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    have hSub : i ∈ t.indices.filter (fun i => e ∈ G.shadowPath T i) := ha.1 ▸ mem_filter.mpr ⟨hi,hP⟩
    exact mem_image.mpr ⟨i,(mem_filter.mp hSub).1,rfl⟩
  · intro hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    have hSub : i ∈ s.indices.filter (fun i => e ∈ G.shadowPath T i) := ha.1.symm ▸ mem_filter.mpr ⟨hi,hP⟩
    exact mem_image.mpr ⟨i,(mem_filter.mp hSub).1,rfl⟩

theorem stateLabels_valid {T : Edges G} {r : V G} {U : Finset (Edges G)} {b : ℕ}
    {a : V G → CoverState G b} (hT : G.tree T) (hU : G.reference T r U)
    (h : (G.coverTree T hT r U b).assignment a) : (G.stateLabels T r a).valid T b U := by
  let A := G.stateLabels T r a
  refine ⟨?_,?_,?_,?_⟩
  · intro v
    have ha : G.stateAllowed T r U v (a v) := h.1 v
    refine ⟨(card_image_le).trans (a v).card_indices,?_⟩
    intro P hP
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hP
    exact ⟨(ha.1 _ hi).1.1,(ha.1 _ hi).2⟩
  · intro e he P hP
    have ha := G.stateLabels_shadow_agrees hT h he hP
    by_cases hOrder : G.rootDepth T r (G.ends e).1 < G.rootDepth T r (G.ends e).2
    · simpa only [rootEnds,ite_eq_left hOrder] using ha
    · simpa only [rootEnds,ite_eq_right hOrder] using ha.symm
  · intro P hPU e he f hf v hve hvf
    have hSub : P ⊆ T := by
      obtain ⟨u,w,hEq⟩ := (hU.2.1 P hPU).1.2.1
      exact hEq.symm ▸ filter_subset _ _
    have het := hSub he
    have hft := hSub hf
    rcases G.rootEnds_backup_agreement hT hU hPU he hf hve hvf with rfl | hV | hV
    · rfl
    · rcases (G.rootEnds_incident T r f v).mp hvf with hOther | hOther
      · have hEq := hV.trans hOther.symm
        change (a (G.rootEnds T r e).2).2 = (a (G.rootEnds T r f).2).2
        rw [hEq]
        exact (h.2 ⟨f,hft⟩).2 e het hEq ⟨P,hPU,hf,he⟩
      · rw [G.rootEnds_child_unique hT r het hft (hV.trans hOther.symm)]
    · rcases (G.rootEnds_incident T r e v).mp hve with hOther | hOther
      · have hEq := hV.trans hOther.symm
        change (a (G.rootEnds T r e).2).2 = (a (G.rootEnds T r f).2).2
        rw [hEq]
        exact ((h.2 ⟨e,het⟩).2 f hft hEq ⟨P,hPU,he,hf⟩).symm
      · rw [G.rootEnds_child_unique hT r het hft (hOther.trans hV.symm)]
  · intro e he hm
    let v := (G.rootEnds T r e).2
    have ha : G.stateAllowed T r U v (a v) := h.1 v
    obtain ⟨f,hft,hv,_,i,hi,heP⟩ := ha.2 hm
    have hEq : f = e := G.rootEnds_child_unique hT r hft he hv
    subst f
    have hm : G.shadowPath T i ∈ A.bag v := mem_image.mpr ⟨i,hi,rfl⟩
    have hAgree := G.stateLabels_shadow_agrees hT h he heP
    refine ⟨G.shadowPath T i,?_,heP⟩
    by_cases hOrder : G.rootDepth T r (G.ends e).1 < G.rootDepth T r (G.ends e).2
    · simpa only [rootEnds,ite_eq_left hOrder] using hAgree.mpr hm
    · simpa only [v,rootEnds,ite_eq_right hOrder] using hm

end BoundedWeights.Graph
