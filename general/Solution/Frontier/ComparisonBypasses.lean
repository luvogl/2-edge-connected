module

public import Solution.Frontier.QuotientRounding
public import Solution.Frontier.ExpandedFrontier
import Mathlib.Tactic

/-! A joining comparison supplies a bypass at every deficient stop.
Use its vertex-deletion cuts for physical stops and its ordinary
two-edge cuts for subdivision stops. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.QuotientData
open Graph

variable (q : QuotientData) (g : Guide q.G)

private lemma physical_parts (r : Removal q.G (q.heavy g))
    (a : DeficientSplit (subdivided q.G (q.heavy g)) (subdividedPoint q.G (q.heavy g) (realPoint g))
      (extendedShore q.G (q.heavy g) q.C) r.expanded) :
    originalPart q.G (q.heavy g) a.left ∪ originalPart q.G (q.heavy g) a.right = q.C \ r.physical := by
  ext v
  rw [mem_union,mem_originalPart,mem_originalPart,← mem_union,a.covers,mem_sdiff,
    original_mem_extended q.G (q.heavy g) q.C v,r.original_mem,mem_sdiff]

private lemma physical_disjoint (r : Removal q.G (q.heavy g))
    (a : DeficientSplit (subdivided q.G (q.heavy g)) (subdividedPoint q.G (q.heavy g) (realPoint g))
      (extendedShore q.G (q.heavy g) q.C) r.expanded) :
    Disjoint (originalPart q.G (q.heavy g) a.left) (originalPart q.G (q.heavy g) a.right) := by
  apply disjoint_left.mpr
  intro v hv hw
  exact disjoint_left.mp a.disjoint ((mem_originalPart _ _ _ _).mp hv) ((mem_originalPart _ _ _ _).mp hw)

private lemma physical_nonempty (r : Removal q.G (q.heavy g))
    (a : DeficientSplit (subdivided q.G (q.heavy g)) (subdividedPoint q.G (q.heavy g) (realPoint g))
      (extendedShore q.G (q.heavy g) q.C) r.expanded) (hBox : q.G.boxed (realPoint g)) :
    (originalPart q.G (q.heavy g) a.left).Nonempty ∧ (originalPart q.G (q.heavy g) a.right).Nonempty := by
  have hn : ∀ e, 0 ≤ realPoint g e := fun e => (hBox.1 e).1
  have hJ (e : E q.G) (he : e ∈ q.heavy g) : (98 : ℝ)/100 ≤ realPoint g e := by
    have hQ : (98 : ℚ)/100 ≤ g e := (mem_filter.mp he).2
    have hR := (Rat.cast_le (K := ℝ)).mpr hQ
    push_cast at hR
    exact hR
  exact ⟨a.left_has_original hn hJ (r.surviving_endpoint (q.heavy_inside g)),
    a.right_has_original hn hJ (r.surviving_endpoint (q.heavy_inside g))⟩

private lemma member_separation (L R : Shore q.G) (hDis : Disjoint L R)
    {members : Finset (Shore q.G)} (hM : members ⊆ q.members)
    (hFamily : ∀ D ∈ members, D ⊆ L ∨ D ⊆ R)
    (hCover : members.biUnion id = L ∪ R) :
    let A := members.filter (· ⊆ L)
    A.biUnion id = L ∧ (members \ A).biUnion id = R := by
  let A := members.filter (· ⊆ L)
  have f : ∀ D ∈ members, ∀ v ∈ D, v ∈ L ↔ D ⊆ L := by
    intro D hD v hv
    refine ⟨?_,fun h => h hv⟩
    intro hL
    exact (hFamily D hD).resolve_right (fun h => disjoint_left.mp hDis hL (h hv))
  refine ⟨?_,?_⟩
  · ext v
    refine ⟨?_,?_⟩
    · intro h
      obtain ⟨D,hD,hv⟩ := mem_biUnion.mp h
      exact (mem_filter.mp hD).2 hv
    · intro h
      have h' : v ∈ members.biUnion id := hCover.symm ▸ mem_union_left _ h
      obtain ⟨D,hD,hv⟩ := mem_biUnion.mp h'
      exact mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨hD,(f D hD v hv).mp h⟩,hv⟩
  · ext v
    refine ⟨?_,?_⟩
    · intro h
      obtain ⟨D,hD,hv⟩ := mem_biUnion.mp h
      obtain ⟨hD,hn⟩ := mem_sdiff.mp hD
      exact ((hFamily D hD).resolve_left (fun h => hn (mem_filter.mpr ⟨hD,h⟩))) hv
    · intro h
      have h' : v ∈ members.biUnion id := hCover.symm ▸ mem_union_right _ h
      obtain ⟨D,hD,hv⟩ := mem_biUnion.mp h'
      exact mem_biUnion.mpr ⟨D,mem_sdiff.mpr ⟨hD,fun hA => disjoint_left.mp hDis ((mem_filter.mp hA).2 hv) h⟩,hv⟩

private lemma remaining_members_cover (v : q.Id) :
    (q.members.erase (q.member v)).biUnion id = q.C \ q.member v := by
  ext w
  refine ⟨?_,?_⟩
  · intro h
    obtain ⟨F,hF,hw⟩ := mem_biUnion.mp h
    have hf := mem_erase.mp hF
    exact mem_sdiff.mpr ⟨q.part.inside hf.2 hw,fun h => disjoint_left.mp
      (q.part.disjoint F hf.2 _ (q.member_mem v) hf.1) hw h⟩
  · intro h
    obtain ⟨F,hF,hw⟩ := q.part.owner (mem_sdiff.mp h).1
    exact mem_biUnion.mpr ⟨F,mem_erase.mpr ⟨fun hEq => (mem_sdiff.mp h).2 (hEq ▸ hw),hF⟩,hw⟩

private lemma proper_filter {L R : Shore q.G} {M : Finset (Shore q.G)}
    (hL : L.Nonempty) (hR : R.Nonempty)
    (h₁ : (M.filter (· ⊆ L)).biUnion id = L) (h₂ : (M \ M.filter (· ⊆ L)).biUnion id = R) :
    M.filter (· ⊆ L) ⊂ M ∧ (M.filter (· ⊆ L)).Nonempty := by
  refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩,?_⟩
  · intro h
    have hR' : R = ∅ := by rw [← h₂,h,sdiff_self]; rfl
    exact hR.ne_empty hR'
  · obtain ⟨v,hv⟩ := hL
    obtain ⟨F,hF,_⟩ := mem_biUnion.mp (h₁.symm ▸ hv)
    exact ⟨F,hF⟩

theorem comparison_supplies_cluster (B : Edges q.G) (hB : q.G.joinsFrontier q.C q.X q.members B)
    (hBox : q.G.boxed (realPoint g)) (v : q.Id) (hv : v ∈ q.terminalMask)
    (a : DeficientSplit (subdivided q.G (q.heavy g)) (subdividedPoint q.G (q.heavy g) (realPoint g))
      (extendedShore q.G (q.heavy g) q.C) (extendedShore q.G (q.heavy g) (q.member v)))
    (hSide : ∀ F ∈ q.members.erase (q.member v),
      extendedShore q.G (q.heavy g) F ⊆ a.left ∨ extendedShore q.G (q.heavy g) F ⊆ a.right) :
    q.supplied g B (.cluster (q.member v)) a := by
  let r : Removal q.G (q.heavy g) := .cluster (q.member v)
  let L := originalPart q.G (q.heavy g) a.left
  let R := originalPart q.G (q.heavy g) a.right
  let M := q.members.erase (q.member v)
  let A := M.filter (· ⊆ L)
  have hCover : L ∪ R = q.C \ q.member v := q.physical_parts g r a
  obtain ⟨hL,hR⟩ := q.physical_nonempty g r a hBox
  have hAlign (F : Shore q.G) (hF : F ∈ M) : F ⊆ L ∨ F ⊆ R := by
    rcases hSide F hF with h | h
    · exact Or.inl (fun w hw => (mem_originalPart _ _ _ _).mpr (h ((original_mem_extended _ _ _ _).mpr hw)))
    · exact Or.inr (fun w hw => (mem_originalPart _ _ _ _).mpr (h ((original_mem_extended _ _ _ _).mpr hw)))
  obtain ⟨hAL,hAR⟩ := q.member_separation L R (q.physical_disjoint g r a) (erase_subset _ _) hAlign
    ((q.remaining_members_cover v).trans hCover.symm)
  obtain ⟨hAP,hAN⟩ := proper_filter q hL hR hAL hAR
  have h := hB.2.2 (q.member v) (q.member_mem v) (mem_filter.mp hv).2 A hAP hAN
  change (q.G.cut (q.G.internal B (q.C \ q.member v)) (A.biUnion id)).Nonempty ∨
    (q.G.cut q.X (q.member v) = ∅ ∧ q.G.virtualCross q.X (A.biUnion id) = 1) at h
  change (B ∩ linksBetween q.G L R).Nonempty ∨ (q.G.cut q.X (q.member v) = ∅ ∧ q.G.virtualCross q.X L = 1)
  have hIncl : L ⊆ q.C \ q.member v := hCover ▸ subset_union_left
  have hComp : R = (q.C \ q.member v) \ L := by
    ext w
    rw [← hCover,mem_sdiff,mem_union]
    have hn (hl : w ∈ L) (hr : w ∈ R) := disjoint_left.mp (q.physical_disjoint g r a) hl hr
    tauto
  rwa [hAL,q.internal_cut_between hIncl hComp] at h

theorem comparison_supplies_subdivision (B : Edges q.G) (hB : q.G.joinsFrontier q.C q.X q.members B)
    (hBox : q.G.boxed (realPoint g)) (e : E q.G) (he : e ∈ q.heavy g)
    (a : DeficientSplit (subdivided q.G (q.heavy g)) (subdividedPoint q.G (q.heavy g) (realPoint g))
      (extendedShore q.G (q.heavy g) q.C) {middleVertex q.G (q.heavy g) e he})
    (hSide : ∀ F ∈ q.members,
      extendedShore q.G (q.heavy g) F ⊆ a.left ∨ extendedShore q.G (q.heavy g) F ⊆ a.right) :
    q.supplied g B (.subdivision e he) a := by
  let r : Removal q.G (q.heavy g) := .subdivision e he
  let L := originalPart q.G (q.heavy g) a.left
  let R := originalPart q.G (q.heavy g) a.right
  let A := q.members.filter (· ⊆ L)
  have hCover : L ∪ R = q.C := by simpa only [r,Removal.physical,sdiff_empty] using q.physical_parts g r a
  obtain ⟨hL,hR⟩ := q.physical_nonempty g r a hBox
  have hAlign (F : Shore q.G) (hF : F ∈ q.members) : F ⊆ L ∨ F ⊆ R := by
    rcases hSide F hF with h | h
    · exact Or.inl (fun w hw => (mem_originalPart _ _ _ _).mpr (h ((original_mem_extended _ _ _ _).mpr hw)))
    · exact Or.inr (fun w hw => (mem_originalPart _ _ _ _).mpr (h ((original_mem_extended _ _ _ _).mpr hw)))
  obtain ⟨hAL,hAR⟩ := q.member_separation L R (q.physical_disjoint g r a) Subset.rfl hAlign (q.part.covers.trans hCover.symm)
  obtain ⟨hAP,hAN⟩ := proper_filter q hL hR hAL hAR
  have h := hB.2.1 A hAP hAN
  rw [hAL] at h
  change (B ∩ (linksBetween q.G L R).erase e).Nonempty ∨
    (q.G.cut q.X ∅ = ∅ ∧ q.G.virtualCross q.X L = 1)
  by_cases hV : q.G.virtualCross q.X L = 1
  · exact Or.inr ⟨by simp [cut],hV⟩
  · apply Or.inl
    have hV0 : q.G.virtualCross q.X L = 0 := by
      have hV1 := virtualCross_le_one q.G q.X L
      omega
    have hTwo : 2 ≤ (q.G.cut B L).card := by omega
    have hCut : q.G.cut B L = B ∩ linksBetween q.G L R := by
      have hIncl : L ⊆ q.C := hCover ▸ subset_union_left
      have hComp : R = q.C \ L := by
        ext w
        rw [← hCover,mem_sdiff,mem_union]
        have hn (hl : w ∈ L) (hr : w ∈ R) := disjoint_left.mp (q.physical_disjoint g r a) hl hr
        tauto
      have hInt : q.G.internal B q.C = B := by
        ext j
        exact ⟨fun hj => (mem_filter.mp hj).1,fun hj => mem_filter.mpr ⟨hj,(mem_filter.mp (mem_filter.mp (hB.1 hj)).1).2⟩⟩
      rw [← hInt,q.internal_cut_between hIncl hComp,hInt]
    have hErase : ((q.G.cut B L).erase e).Nonempty := by
      by_cases he' : e ∈ q.G.cut B L
      · apply card_pos.mp
        rw [card_erase_of_mem he']
        omega
      · rw [erase_eq_of_notMem he']
        exact card_pos.mp (by omega)
    obtain ⟨j,hJ⟩ := hErase
    obtain ⟨hn,hj⟩ := mem_erase.mp hJ
    rw [hCut] at hj
    exact ⟨j,mem_inter.mpr ⟨(mem_inter.mp hj).1,mem_erase.mpr ⟨hn,(mem_inter.mp hj).2⟩⟩⟩

end WeightedECSS.Frontier.QuotientData
