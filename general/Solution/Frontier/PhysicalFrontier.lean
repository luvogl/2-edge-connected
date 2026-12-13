module

public import Solution.Frontier.ExpandedMass
public import Solution.Frontier.RemovalCuts
public import Solution.Graph.ClusterHierarchy
import Mathlib.Tactic

/-! Drop the subdivision stops from a successful expanded partition.
A subdivision singleton was selected exactly when its original label
joins different physical members. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

variable {G : Graph} {J : Edges G} {C : Shore G} {members : Finset (Shore G)}

@[expose] def subdivisionStops (G : Graph) (J U : Edges G) : Finset (Shore (subdivided G J)) :=
  (J.attach.filter fun e => e.val ∈ U).image fun e => {middleVertex G J e.val e.property}

lemma subdivision_stop_mem {U : Edges G} {e : E G} (he : e ∈ J) :
    ({middleVertex G J e he} : Shore (subdivided G J)) ∈ subdivisionStops G J U ↔ e ∈ U := by
  refine ⟨?_,fun h => mem_image.mpr ⟨⟨e,he⟩,mem_filter.mpr ⟨mem_attach _ _,h⟩,rfl⟩⟩
  intro h
  obtain ⟨f,hf,hEq⟩ := mem_image.mp h
  have heq : f.val = e := middleVertex_injective G J f.property he (singleton_injective hEq)
  exact heq ▸ (mem_filter.mp hf).2

lemma expand_members_eq :
    expandedMembers G J C members = members.image (extendedShore G J) ∪ subdivisionStops G J (G.interCluster C members) := rfl

theorem physical_partition {U : Edges G} (hJ : J ⊆ G.internal univ C)
    (h : Partition (extendedShore G J C) (members.image (extendedShore G J) ∪ subdivisionStops G J U))
    (hNon : ∀ F ∈ members, F.Nonempty) :
    Partition C members ∧ U ∩ J = G.interCluster C members ∩ J := by
  have hP : Partition C members := by
    refine ⟨?_,?_,hNon⟩
    · ext v
      refine ⟨?_,?_⟩
      · intro hv
        obtain ⟨F,hF,hvF⟩ := mem_biUnion.mp hv
        have hf : extendedShore G J F ∈ members.image (extendedShore G J) ∪ subdivisionStops G J U :=
          mem_union_left _ (mem_image_of_mem _ hF)
        exact (original_mem_extended G J C v).mp
          (h.inside hf ((original_mem_extended G J F v).mpr hvF))
      · intro hv
        obtain ⟨D,hD,hvD⟩ := h.owner ((original_mem_extended G J C v).mpr hv)
        rcases mem_union.mp hD with hD | hD
        · obtain ⟨F,hF,rfl⟩ := mem_image.mp hD
          exact mem_biUnion.mpr ⟨F,hF,(original_mem_extended _ _ _ _).mp hvD⟩
        · obtain ⟨e,hE,rfl⟩ := mem_image.mp hD
          exact ((middleVertex_not_original G J e.val e.property v).symm (mem_singleton.mp hvD)).elim
    · intro F hF D hD hn
      have hDis := h.disjoint _ (mem_union_left _ (mem_image_of_mem _ hF)) _ (mem_union_left _ (mem_image_of_mem _ hD))
        (extended_injective.ne hn)
      exact disjoint_left.mpr fun v h₁ h₂ =>
        disjoint_left.mp hDis ((original_mem_extended G J F v).mpr h₁) ((original_mem_extended G J D v).mpr h₂)
  refine ⟨hP,?_⟩
  ext e
  simp only [mem_inter]
  constructor
  · rintro ⟨he,hj⟩
    have hStop := mem_union_right (members.image (extendedShore G J)) ((subdivision_stop_mem hj).mpr he)
    refine ⟨(hP.inter_iff_no_containing (hJ hj)).mpr ?_,hj⟩
    rintro ⟨F,hF,hInside⟩
    have hF' := mem_union_left (subdivisionStops G J U) (mem_image_of_mem (extendedShore G J) hF)
    have hNe : extendedShore G J F ≠ {middleVertex G J e hj} := by
      intro hEq
      have hEmpty : F = ∅ := by
        rw [← originalPart_extended (J := J) F,hEq,originalPart_middle e hj]
      exact (hNon F hF).ne_empty hEmpty
    exact disjoint_left.mp (h.disjoint _ hF' _ hStop hNe) ((middle_mem_extended G J F e hj).mpr hInside)
      (mem_singleton_self _)
  · rintro ⟨he,hj⟩
    obtain ⟨D,hD,hMid⟩ := h.owner ((middle_mem_extended G J C e hj).mpr (hJ hj))
    rcases mem_union.mp hD with hD | hD
    · obtain ⟨F,hF,rfl⟩ := mem_image.mp hD
      exact ((hP.inter_iff_no_containing (hJ hj)).mp he ⟨F,hF,(middle_mem_extended G J F e hj).mp hMid⟩).elim
    · obtain ⟨f,hf,rfl⟩ := mem_image.mp hD
      have heq := middleVertex_injective G J hj f.property (mem_singleton.mp hMid)
      exact ⟨heq.symm ▸ (mem_filter.mp hf).2,hj⟩

lemma at_least_two_members (p : Partition C members) (hC : C.Nonempty)
    (hProper : ∀ F ∈ members, F ⊂ C) : 2 ≤ members.card := by
  by_contra! h
  have hN : members.Nonempty := by
    obtain ⟨v,hv⟩ := hC
    obtain ⟨F,hF,_⟩ := p.owner hv
    exact ⟨F,hF⟩
  have h1 : members.card = 1 := by have := card_pos.mpr hN; omega
  obtain ⟨F,hF⟩ := card_eq_one.mp h1
  have hSub := hProper F (hF.symm ▸ mem_singleton_self _)
  have he := p.covers
  rw [hF] at he
  simp only [singleton_biUnion,id_eq] at he
  exact hSub.ne he

theorem frontier_partition (d : Guide G) (X : Edges G) (table : List (State G))
    (h : G.frontier d C X table members) : Partition C members :=
  ⟨h.1,h.2.1,fun F hF => G.cluster_nonempty (h.2.2 F hF).2.1⟩

end WeightedECSS.Frontier
