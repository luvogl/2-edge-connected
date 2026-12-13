module

public import Solution.Frontier.QuotientCuts
public import Solution.Frontier.LiftedCutStructure
import Mathlib.Tactic

/-! Expand a physical frontier by keeping internal subdivision vertices
inside their member and adding singleton stops for the intermember labels. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

variable {G : Graph} {J : Edges G} {C : Shore G} {members : Finset (Shore G)}

lemma extended_injective : Function.Injective (extendedShore G J) := by
  intro F D h
  ext v
  rw [← original_mem_extended G J F v,← original_mem_extended G J D v,h]

lemma extended_nonempty {F : Shore G} (h : F.Nonempty) : (extendedShore G J F).Nonempty := by
  obtain ⟨v,hv⟩ := h
  exact ⟨originalVertex G J v,(original_mem_extended G J F v).mpr hv⟩

lemma extended_ssubset {F D : Shore G} (h : F ⊂ D) : extendedShore G J F ⊂ extendedShore G J D :=
  Finset.ssubset_iff_subset_ne.mpr ⟨extendedShore_mono G J h.le,extended_injective.ne h.ne⟩

lemma originalPart_extended (F : Shore G) : originalPart G J (extendedShore G J F) = F := by
  ext v
  rw [mem_originalPart,original_mem_extended]

lemma originalPart_middle (e : E G) (he : e ∈ J) : originalPart G J {middleVertex G J e he} = ∅ := by
  ext v
  rw [mem_originalPart,mem_singleton]
  exact iff_of_false (middleVertex_not_original G J e he v).symm (notMem_empty _)

lemma Partition.inter_iff_no_containing (p : Partition C members) {e : E G} (he : e ∈ G.internal univ C) :
    e ∈ G.interCluster C members ↔ ¬ ∃ F ∈ members, e ∈ G.internal univ F := by
  refine ⟨?_,?_⟩
  · intro hm h
    obtain ⟨F,hF,hEF⟩ := h
    obtain ⟨D,hD,hED⟩ := (mem_filter.mp hm).2
    have hEnds := (mem_filter.mp hEF).2
    by_cases hEq : F = D
    · subst D
      exact ((G.mem_cut_iff _ _ _).mp hED).2 (iff_of_true hEnds.1 hEnds.2)
    · have hDis := p.disjoint F hF D hD hEq
      exact ((G.mem_cut_iff _ _ _).mp hED).2 (iff_of_false
        (fun h => disjoint_left.mp hDis hEnds.1 h) (fun h => disjoint_left.mp hDis hEnds.2 h))
  · intro h
    obtain ⟨F,hF,hEF⟩ := p.owner (mem_filter.mp he).2.1
    have hn : (G.ends e).2 ∉ F := fun hf => h ⟨F,hF,mem_filter.mpr ⟨mem_univ _,hEF,hf⟩⟩
    exact mem_filter.mpr ⟨he,F,hF,(G.mem_cut_iff _ _ _).mpr ⟨mem_univ _,fun h => hn (h.mp hEF)⟩⟩

@[expose] def expandedMembers (G : Graph) (J : Edges G) (C : Shore G) (members : Finset (Shore G)) :
    Finset (Shore (subdivided G J)) :=
  members.image (extendedShore G J) ∪
    (J.attach.filter fun e => e.val ∈ G.interCluster C members).image fun e => {middleVertex G J e.val e.property}

lemma expanded_mem_iff {D : Shore (subdivided G J)} :
    D ∈ expandedMembers G J C members ↔
      (∃ F ∈ members, extendedShore G J F = D) ∨ ∃ e, ∃ he : e ∈ J, e ∈ G.interCluster C members ∧ {middleVertex G J e he} = D := by
  rw [expandedMembers,mem_union,mem_image,mem_image]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨e,he,rfl⟩
    exact ⟨e.val,e.property,(mem_filter.mp he).2,rfl⟩
  · rintro ⟨e,he,hI,rfl⟩
    exact ⟨⟨e,he⟩,mem_filter.mpr ⟨mem_attach _ _,hI⟩,rfl⟩

theorem expanded_partition (p : Partition C members) (hJ : J ⊆ G.internal univ C) :
    Partition (extendedShore G J C) (expandedMembers G J C members) := by
  refine ⟨?_,?_,?_⟩
  · ext v
    constructor
    · intro h
      obtain ⟨D,hD,hv⟩ := mem_biUnion.mp h
      rcases expanded_mem_iff.mp hD with ⟨F,hF,rfl⟩ | ⟨e,he,hI,rfl⟩
      · exact extendedShore_mono G J (p.inside hF) hv
      · obtain rfl := mem_singleton.mp hv
        exact (middle_mem_extended G J C e he).mpr (hJ he)
    · intro h
      rcases expanded_vertex_cases G J v with ⟨w,rfl⟩ | ⟨e,he,rfl⟩
      · obtain ⟨F,hF,hW⟩ := p.owner ((original_mem_extended G J C w).mp h)
        exact mem_biUnion.mpr ⟨extendedShore G J F,expanded_mem_iff.mpr (Or.inl ⟨F,hF,rfl⟩),
          (original_mem_extended G J F w).mpr hW⟩
      · by_cases hI : e ∈ G.interCluster C members
        · exact mem_biUnion.mpr ⟨_,expanded_mem_iff.mpr (Or.inr ⟨e,he,hI,rfl⟩),mem_singleton_self _⟩
        · have hF := not_not.mp (mt (p.inter_iff_no_containing (hJ he)).mpr hI)
          obtain ⟨F,hF,hInside⟩ := hF
          exact mem_biUnion.mpr ⟨extendedShore G J F,expanded_mem_iff.mpr (Or.inl ⟨F,hF,rfl⟩),
            (middle_mem_extended G J F e he).mpr hInside⟩
  · intro A hA B hB hn
    obtain hA | hA := expanded_mem_iff.mp hA
    obtain hB | hB := expanded_mem_iff.mp hB
    · obtain ⟨F,hF,rfl⟩ := hA
      obtain ⟨D,hD,rfl⟩ := hB
      exact extendedShore_disjoint G J (p.disjoint F hF D hD (fun h => hn (congrArg (extendedShore G J) h)))
    · obtain ⟨F,hF,rfl⟩ := hA
      obtain ⟨e,he,hI,rfl⟩ := hB
      apply disjoint_left.mpr
      intro v hv hw
      obtain rfl := mem_singleton.mp hw
      exact (p.inter_iff_no_containing (hJ he)).mp hI ⟨F,hF,(middle_mem_extended G J F e he).mp hv⟩
    · obtain ⟨e,he,hI,rfl⟩ := hA
      rcases expanded_mem_iff.mp hB with ⟨F,hF,rfl⟩ | ⟨f,hf,_,rfl⟩
      · apply disjoint_left.mpr
        intro v hv hw
        obtain rfl := mem_singleton.mp hv
        exact (p.inter_iff_no_containing (hJ he)).mp hI ⟨F,hF,(middle_mem_extended G J F e he).mp hw⟩
      · exact disjoint_singleton.mpr (fun h => hn (congrArg (fun v => ({v} : Shore (subdivided G J))) h))
  · intro D hD
    rcases expanded_mem_iff.mp hD with ⟨F,hF,rfl⟩ | ⟨e,he,_,rfl⟩
    · exact extended_nonempty (p.nonempty F hF)
    · exact singleton_nonempty _

lemma inter_iff_route_ne (q : QuotientData) (e : E q.G) :
    e ∈ q.inter ↔ e ∈ q.G.internal univ q.C ∧ q.route (q.G.ends e).1 ≠ q.route (q.G.ends e).2 := by
  refine ⟨?_,?_⟩
  · intro h
    have he := (mem_filter.mp h).1
    have hEnds := (mem_filter.mp he).2
    refine ⟨he,fun hEq => (q.part.inter_iff_no_containing he).mp h ?_⟩
    let j := q.route (q.G.ends e).1
    exact ⟨q.member j,q.member_mem j,mem_filter.mpr ⟨mem_univ _,q.route_mem _ hEnds.1,by dsimp only [j]; rw [hEq]; exact q.route_mem _ hEnds.2⟩⟩
  · rintro ⟨he,hNe⟩
    have hEnds := (mem_filter.mp he).2
    apply (q.part.inter_iff_no_containing he).mpr
    rintro ⟨F,hF,hInt⟩
    obtain ⟨j,rfl⟩ := q.member_exists F hF
    have h1 := (q.route_in hEnds.1 {j}).mp ((q.foldShore_route_single j).symm ▸ (mem_filter.mp hInt).2.1)
    have h2 := (q.route_in hEnds.2 {j}).mp ((q.foldShore_route_single j).symm ▸ (mem_filter.mp hInt).2.2)
    exact hNe ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm)

end WeightedECSS.Frontier
