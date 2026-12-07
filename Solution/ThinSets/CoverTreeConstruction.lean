module

public import Solution.ThinSets.CoverTreeModel

/-! Every priced cover is represented by a feasible state assignment. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

private lemma shadow_index_set {T : Edges G} (C : Finset (Edges G)) (hC : ∀ P ∈ C, G.shadow T P) :
    ∃ I : Finset (ShadowIndex G), I.card = C.card ∧ I.image (G.shadowPath T) = C ∧
      ∀ i ∈ I, G.shadowActive T i := by
  let I := (univ : Finset (ShadowIndex G)).filter fun i => G.shadowActive T i ∧ G.shadowPath T i ∈ C
  have hu (i : ShadowIndex G) (hi : i ∈ I) : G.shadowActive T i := (mem_filter.mp hi).2.1
  have hImage : I.image (G.shadowPath T) = C := by
    ext P
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2.2
    · intro h
      obtain ⟨i,hi,he⟩ := G.shadowActive_exists (hC P h)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi,he.symm ▸ h⟩,he⟩
  have hInj : (↑I : Set (ShadowIndex G)).InjOn (G.shadowPath T) := fun _ hI _ hJ h =>
    G.shadowActive_injective T (hu _ hI) (hu _ hJ) h
  exact ⟨I,(card_image_of_injOn hInj).symm.trans (congrArg card hImage),hImage,hu⟩

theorem coverTree_of_priced {T : Edges G} {r : V G} {U C W : Finset (Edges G)} {b : ℕ}
    (hT : G.tree T) (hU : G.reference T r U) (h : G.pricedCover T b U C W) :
    ∃ a : V G → CoverState G b, (G.coverTree T hT r U b).assignment a ∧
      (G.stateLabels T r a).shadows = C ∧ (G.stateLabels T r a).backups U = W := by
  let A := CoverLabels.ofCover G T C W
  have hA := CoverLabels.ofCover_valid hU h
  let flag (v : V G) : Bool := decide (∃ e ∈ T, (G.rootEnds T r e).2 = v ∧ A.mark e = true)
  have hFlag (e : E G) (he : e ∈ T) : flag (G.rootEnds T r e).2 = A.mark e := by
    apply Bool.eq_iff_iff.mpr
    simp only [flag,decide_eq_true_eq]
    constructor
    · rintro ⟨f,hf,hEq,hm⟩
      exact (G.rootEnds_child_unique hT r hf he hEq) ▸ hm
    · intro hm
      exact ⟨e,he,rfl,hm⟩
  have hB (v : V G) := G.shadow_index_set (A.bag v) (fun P hP => ((hA.atVertex v).2 P hP).1)
  choose I hCard hImage hActive using hB
  have hIB (v : V G) : (I v).card ≤ b := (hCard v).trans_le (hA.atVertex v).1
  choose a hIndices hFlags using fun v => BagState.exists_indices (I v) (hIB v) (flag v)
  have hBag (v : V G) : G.coverBag T (a v) = A.bag v := by
    rw [coverBag,hIndices,hImage]
  have hM (e : E G) (he : e ∈ T) : (a (G.rootEnds T r e).2).2 = A.mark e := (hFlags _).trans (hFlag e he)
  have hEdit : (G.stateLabels T r a).backups U = A.backups U := by
    ext P
    simp only [CoverLabels.backups,mem_filter]
    apply and_congr_right
    intro hP
    have hSub : P ⊆ T := by
      obtain ⟨v,w,hEq⟩ := (hU.2.1 P hP).1.2.1
      exact hEq.symm ▸ filter_subset _ _
    constructor
    · rintro ⟨e,he,hh⟩
      exact ⟨e,he,(hM e (hSub he)).symm.trans hh⟩
    · rintro ⟨e,he,hh⟩
      exact ⟨e,he,(hM e (hSub he)).trans hh⟩
  have hSh : (G.stateLabels T r a).shadows = A.shadows :=
    congrArg (fun f => univ.biUnion f) (funext hBag)
  refine ⟨a,⟨?_,?_⟩,hSh.trans (CoverLabels.ofCover_shadows h.1),
    hEdit.trans (CoverLabels.ofCover_backups hU (h.2.trans (drop_subset G U C)))⟩
  · intro v
    change G.stateAllowed T r U v (a v)
    refine ⟨?_,?_⟩
    · intro i hi
      have hi' := hIndices v ▸ hi
      refine ⟨hActive v i hi',?_⟩
      have hP : G.shadowPath T i ∈ A.bag v := by
        rw [← hImage v]
        exact mem_image_of_mem _ hi'
      exact (hA.atVertex v).2 _ hP |>.2
    · intro hv
      have hh : flag v = true := (hFlags v).symm.trans hv
      obtain ⟨e,he,hv',hm⟩ := of_decide_eq_true hh
      have hUnion : e ∈ W.biUnion id := of_decide_eq_true hm
      obtain ⟨P,hP,heP⟩ := mem_biUnion.mp hUnion
      have hPU := drop_subset G U C (h.2 hP)
      obtain ⟨Q,hQ,heQ⟩ := hA.covered e he hm
      have hQV : Q ∈ A.bag v := by
        rw [← hv']
        rcases (G.rootEnds_incident T r e (G.ends e).1).mp (Or.inl rfl) with hLeft | hRight
        · have hQ' : Q ∈ A.bag (G.ends e).2 := (hA.shadowAgreement e he Q heQ).mp hQ
          by_cases hOrder : G.rootDepth T r (G.ends e).1 < G.rootDepth T r (G.ends e).2
          · simpa only [rootEnds,ite_eq_left hOrder] using hQ'
          · simpa only [rootEnds,ite_eq_right hOrder] using hQ
        · exact hRight.symm ▸ hQ
      have hV : Q ∈ G.coverBag T (a v) := (hBag v).symm ▸ hQV
      obtain ⟨i,hi,hQ⟩ := mem_image.mp hV
      exact ⟨e,he,hv',⟨P,hPU,heP⟩,i,hi,hQ.symm ▸ heQ⟩
  · intro e
    let v := (G.rootEnds T r e.val).1
    let w := (G.rootEnds T r e.val).2
    change G.stateCompatible T r U e.val (a v) (a w)
    refine ⟨?_,?_⟩
    · ext i
      simp only [mem_filter]
      apply and_congr_left
      intro he
      have hBags : G.shadowPath T i ∈ A.bag v ↔ G.shadowPath T i ∈ A.bag w := by
        have ha := hA.shadowAgreement e.val e.property (G.shadowPath T i) he
        by_cases hOrder : G.rootDepth T r (G.ends e.val).1 < G.rootDepth T r (G.ends e.val).2
        · simpa only [v,w,rootEnds,ite_eq_left hOrder] using ha
        · simpa only [v,w,rootEnds,ite_eq_right hOrder] using ha.symm
      have hTransfer (u d : V G) (hh : G.shadowPath T i ∈ A.bag u → G.shadowPath T i ∈ A.bag d)
          (hi : i ∈ I u) : i ∈ I d := by
        have hP := hh ((hImage u) ▸ mem_image_of_mem (G.shadowPath T) hi)
        obtain ⟨j,hJ,hEq⟩ := mem_image.mp ((hImage d).symm ▸ hP)
        exact G.shadowActive_injective T (hActive d j hJ) (hActive u i hi) hEq ▸ hJ
      rw [hIndices,hIndices]
      exact ⟨hTransfer v w hBags.mp,hTransfer w v hBags.mpr⟩
    · intro f hf hchild hTogether
      obtain ⟨P,hPU,heP,hfP⟩ := hTogether
      change (a (G.rootEnds T r e.val).1).2 = (a (G.rootEnds T r e.val).2).2
      rw [← hchild,hM f hf,hM e.val e.property]
      exact Bool.eq_iff_iff.mpr ((CoverLabels.ofCover_mark hU (h.2.trans (drop_subset G U C)) hPU hfP).trans
        (CoverLabels.ofCover_mark hU (h.2.trans (drop_subset G U C)) hPU heP).symm)

end BoundedWeights.Graph
