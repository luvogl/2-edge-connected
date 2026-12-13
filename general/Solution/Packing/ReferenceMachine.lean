module

public import Solution.Packing.InitialReference
import Solution.Graph.ArcEncoding
import Solution.Graph.ForestPaths
import Solution.Graph.RootedSegments
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphRows
import Solution.Packing.InitialCover
import Solution.Packing.ReferencePaths
import Solution.ThinSets.FamilyEncoding

/-! Compute the initial reference using the entering-arc cover and overlap scan. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

open Graph

private def referenceSlots (G : Graph) : Fin (arcOrder G).length ≃ Arc G :=
  Equiv.ofBijective referenceArc ⟨fun _ _ h => (arcOrder_nodup G).get_inj_iff.mp h,
    List.get_surjective_iff.mpr (mem_arcOrder G)⟩

private lemma referenceSegment_upward (G : Graph) {T : Edges G} (hT : G.tree T)
    (r : V G) (D : Arcs G) (i : Fin (arcOrder G).length) :
    G.upward T r (referenceSegment G r D T i) := by
  classical
  let a := referenceArc i
  by_cases ha : a ∈ D ∧ a.1 ∉ T
  · have h := upward_suffix G hT r (G.arcEnds a).1 (G.arcEnds a).2
    obtain ⟨w,hw,_⟩ := h
    have he : referenceSegment G r D T i = G.path T r (G.arcEnds a).2 \ G.path T r (G.arcEnds a).1 :=
      ite_eq_left ha
    exact ⟨w,(G.arcEnds a).2,he.trans hw,he.symm ▸ sdiff_subset⟩
  · have he : referenceSegment G r D T i = ∅ := ite_eq_right ha
    exact ⟨r,r,he.trans (path_self G T r).symm,he.symm ▸ empty_subset _⟩

private lemma referenceSegment_cover (G : Graph) {T : Edges G} (hT : G.treeFor T)
    {r : V G} {D : Arcs G} (hD : G.packing r D) :
    T ⊆ univ.biUnion (referenceSegment G r D T) := by
  classical
  intro f hf
  obtain ⟨a,ha,hat,haf⟩ := packing_covering_arcs G hD hT f hf
  let i := (referenceSlots G).symm a
  have hi : referenceArc i = a := (referenceSlots G).apply_symm_apply a
  have hh : referenceArc i ∈ D ∧ (referenceArc i).1 ∉ T := hi.symm ▸ ⟨ha,(mem_sdiff.mp hat).2⟩
  have he : referenceSegment G r D T i = G.path T r (G.arcEnds a).2 \ G.path T r (G.arcEnds a).1 := by
    rw [referenceSegment,ite_eq_left hh,hi]
  exact mem_biUnion.mpr ⟨i,mem_univ _,he.symm ▸ haf⟩

private lemma referenceFamily_initial (G : Graph) (hn : 2 ≤ G.n) {r : V G}
    {D : Arcs G} {R T : Edges G} (hD : G.packing r D)
    (hT : G.treeFor T) (hsub : T ⊆ G.proj D ∪ R ∪ G.free) :
    let U := referenceSegment G r D T
    let W := (indexPairs (arcOrder G).length).foldl (trimStep T r) U
    G.InitialReference D R T r (coverFamily W) := by
  classical
  let A := (D).filter fun a => a.1 ∉ T
  let U := referenceSegment G r D T
  let W := (indexPairs (arcOrder G).length).foldl (trimStep T r) U
  obtain ⟨hSub,hUp,hCover,hDis⟩ := trimStep_cover T hT.1 r U
    (referenceSegment_upward G hT.1 r D) (referenceSegment_cover G hT hD)
  let V (a : Arc G) := W ((referenceSlots G).symm a)
  have heq (i : Fin (arcOrder G).length) : V (referenceArc i) = W i :=
    congrArg W ((referenceSlots G).symm_apply_apply i)
  have hActive {i : Fin (arcOrder G).length} (hi : (W i).Nonempty) : referenceArc i ∈ A := by
    by_contra h
    have hh : ¬(referenceArc i ∈ D ∧ (referenceArc i).1 ∉ T) :=
      fun hh => h (mem_filter.mpr hh)
    have hEmpty : U i = ∅ := ite_eq_right hh
    obtain ⟨e,he⟩ := hi
    exact Finset.notMem_empty e (hEmpty ▸ hSub i he)
  have hFam : coverFamily W = (A.filter fun a => (V a).Nonempty).image V := by
    ext P
    simp only [coverFamily,mem_filter,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨⟨i,rfl⟩,hi⟩
      exact ⟨referenceArc i,⟨hActive hi,heq i ▸ hi⟩,heq i⟩
    · rintro ⟨a,⟨_,ha⟩,rfl⟩
      exact ⟨⟨(referenceSlots G).symm a,rfl⟩,ha⟩
  change G.InitialReference D R T r (coverFamily W)
  rw [hFam]
  apply initial_of_arc_cover G hn hT hsub V
  · intro a ha
    let i := (referenceSlots G).symm a
    have hi : referenceArc i = a := (referenceSlots G).apply_symm_apply a
    have hh : referenceArc i ∈ D ∧ (referenceArc i).1 ∉ T :=
      hi.symm ▸ mem_filter.mp ha
    obtain ⟨_,_,hs⟩ := upward_suffix G hT.1 r (G.arcEnds a).1 (G.arcEnds a).2
    have hPath : U i = G.path T r (G.arcEnds a).2 \ G.path T r (G.arcEnds a).1 := by
      change referenceSegment G r D T i = _
      rw [referenceSegment,ite_eq_left hh,hi]
    have hRoute : U i ⊆ G.route T a.1 := hPath.symm ▸ path_arcEnds_eq_route G T a ▸ hs
    exact ⟨(hSub i).trans hRoute,hUp i⟩
  · intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (hCover he)
    exact mem_biUnion.mpr ⟨referenceArc i,hActive ⟨e,hi⟩,(heq i).symm ▸ hi⟩
  · intro a _ b _ hab
    exact hDis _ _ (fun h => hab ((referenceSlots G).symm.injective h))

noncomputable def Machine.initialReference : Machine :=
  let cover := Machine.initialCoverState.compose (Machine.trimCoverMasks.compose Machine.takeFramePayload)
  (Machine.edgeCount.pairOutput cover).compose Machine.encodeCoverFamily

theorem Machine.runs_initialReference (G : Graph) (r : V G) (D : Arcs G) (R T : Edges G)
    (hn : 2 ≤ G.n) (hD : G.packing r D) (hT : G.treeFor T) (hsub : T ⊆ G.proj D ∪ R ∪ G.free) :
    ∃ U, G.InitialReference D R T r U ∧
      Machine.initialReference.runs (graphWord G ++ natWord r.val ++ G.arcsWord D ++ setWord T) (familyWord U) := by
  let U := referenceSegment G r D T
  let W := (indexPairs (arcOrder G).length).foldl (trimStep T r) U
  refine ⟨coverFamily W,referenceFamily_initial G hn hD hT hsub,?_⟩
  have hWidth : Machine.edgeCount.runs (referenceInput G r D T) (List.replicate G.m true) := by
    simpa only [referenceInput,List.append_assoc] using
      Machine.runs_edgeCount G (natWord r.val ++ (G.arcsWord D ++ setWord T))
  have hCover := Machine.runs_compose _ _ _ _ _
    (Machine.runs_initialCoverState G r D T hT.1)
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_trimCoverMasks G T hT.1 r U)
      (Machine.runs_takeFramePayload (coverPathContext G T r) (coverMaskTable W)))
  obtain ⟨_,_,_,hDis⟩ := trimStep_cover T hT.1 r U (referenceSegment_upward G hT.1 r D)
    (referenceSegment_cover G hT hD)
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hWidth hCover)
    (Machine.runs_encodeCoverFamily W hDis)

end WeightedECSS
