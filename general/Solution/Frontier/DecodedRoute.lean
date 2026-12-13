module

public import Solution.Frontier.FrontierRoutes
import Mathlib.Tactic

/-! Decode the selected interval stops as a physical frontier and recover
the bypass set to use in its quotient purchase. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.FrontierRoutes
open Graph

variable (p : FrontierRoutes)

lemma selected_removal {D : Shore p.a.Expanded} (hD : D ∈ p.a.possible) :
    ∃ r : Removal p.a.G p.a.heavyLabels, r.expanded = D ∧ r.physical = originalPart p.a.G p.a.heavyLabels D := by
  rcases mem_union.mp hD with hD | hD
  · obtain ⟨F,hF,rfl⟩ := mem_image.mp hD
    exact ⟨.cluster F,rfl,(originalPart_extended F).symm⟩
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hD
    exact ⟨.subdivision e.val e.property,rfl,(originalPart_middle e.val e.property).symm⟩

lemma physical_card_le_expanded (F : Shore p.a.G) : F.card ≤ (extendedShore p.a.G p.a.heavyLabels F).card := by
  have h := card_le_card (subset_union_left : F.image (originalVertex p.a.G p.a.heavyLabels) ⊆ extendedShore p.a.G p.a.heavyLabels F)
  rwa [card_image_of_injective _ (originalVertex_injective _ _)] at h

@[expose] def selectedExpanded (U : Finset p.routes.Transition) : Finset (Shore p.a.Expanded) :=
  (p.routes.visited U).image p.ranks.shore

@[expose] def selectedPhysical (U : Finset p.routes.Transition) : Finset (Shore p.a.G) :=
  ((p.selectedExpanded U).image (originalPart p.a.G p.a.heavyLabels)).erase ∅

@[expose] def selectedMiddle (U : Finset p.routes.Transition) : Edges p.a.G :=
  (p.a.heavyLabels.attach.filter (fun e => {middleVertex p.a.G p.a.heavyLabels e.val e.property} ∈ p.selectedExpanded U)).image Subtype.val

@[expose] def selectedBypasses (U : Finset p.routes.Transition) : Edges p.a.G :=
  univ.filter (fun e => e.castSucc ∈ p.routes.installed U)

lemma member_selectedPhysical {U : Finset p.routes.Transition} {F : Shore p.a.G} :
    F ∈ p.selectedPhysical U ↔ F ≠ ∅ ∧ ∃ D ∈ p.selectedExpanded U, originalPart p.a.G p.a.heavyLabels D = F := by
  rw [selectedPhysical,mem_erase,mem_image]

lemma selected_middle_iff {U : Finset p.routes.Transition} {e : E p.a.G} (he : e ∈ p.a.heavyLabels) :
    e ∈ p.selectedMiddle U ↔ ({middleVertex p.a.G p.a.heavyLabels e he} : Shore p.a.Expanded) ∈ p.selectedExpanded U := by
  rw [selectedMiddle,mem_image]
  constructor
  · rintro ⟨j,hj,hEq⟩
    have hh := (mem_filter.mp hj).2
    have heq : j = ⟨e,he⟩ := Subtype.ext hEq
    rwa [heq] at hh
  · intro h
    exact ⟨⟨e,he⟩,mem_filter.mpr ⟨mem_attach _ _,h⟩,rfl⟩

lemma selected_physical_stops {U : Finset p.routes.Transition} (hU : p.selectedExpanded U ⊆ p.a.possible) :
    p.selectedPhysical U ⊆ p.a.physicalStops := by
  intro F hF
  obtain ⟨hn,D,hD,he⟩ := p.member_selectedPhysical.mp hF
  rcases mem_union.mp (hU hD) with h | h
  · obtain ⟨W,hW,rfl⟩ := mem_image.mp h
    rw [originalPart_extended] at he
    exact he ▸ hW
  · obtain ⟨e,_,rfl⟩ := mem_image.mp h
    rw [originalPart_middle] at he
    exact (hn he.symm).elim

lemma selected_expanded_eq {U : Finset p.routes.Transition} (hU : p.selectedExpanded U ⊆ p.a.possible) :
    p.selectedExpanded U =
      (p.selectedPhysical U).image (extendedShore p.a.G p.a.heavyLabels) ∪
        subdivisionStops p.a.G p.a.heavyLabels (p.selectedMiddle U) := by
  ext D
  refine ⟨?_,?_⟩
  · intro hD
    rcases mem_union.mp (hU hD) with h | h
    · obtain ⟨F,hF,rfl⟩ := mem_image.mp h
      have hN := p.a.G.cluster_nonempty (mem_filter.mp hF).1
      exact mem_union_left _ (mem_image_of_mem _ (p.member_selectedPhysical.mpr
        ⟨hN.ne_empty,_,hD,originalPart_extended F⟩))
    · obtain ⟨e,_,rfl⟩ := mem_image.mp h
      exact mem_union_right _ ((subdivision_stop_mem e.property).mpr ((p.selected_middle_iff e.property).mpr hD))
  · intro hD
    rcases mem_union.mp hD with h | h
    · obtain ⟨F,hF,rfl⟩ := mem_image.mp h
      obtain ⟨hn,D,hD,he⟩ := p.member_selectedPhysical.mp hF
      rcases mem_union.mp (hU hD) with h | h
      · obtain ⟨W,hW,rfl⟩ := mem_image.mp h
        rw [originalPart_extended] at he
        exact he ▸ hD
      · obtain ⟨e,_,rfl⟩ := mem_image.mp h
        rw [originalPart_middle] at he
        exact (hn he.symm).elim
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact (p.selected_middle_iff e.property).mp (mem_filter.mp he).2

structure RouteResult (p : FrontierRoutes) where
  mask : Finset p.routes.Transition
  noFallback : p.routes.fallback ∉ mask
  walk : ∃ l, p.routes.network.Walk mask p.routes.source p.routes.sink l ∧ l.toFinset = mask
  enabled : ∀ i ∈ mask, p.routes.network.enabled i = true

variable (R : p.RouteResult)

lemma selected_are_allowed : p.selectedExpanded R.mask ⊆ p.a.allowed p.guess := by
  obtain ⟨l,hW,hL,hOn,_⟩ := p.routes.successful_route R.noFallback R.walk R.enabled
  intro D hD
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hD
  rw [← hL] at hi
  exact of_decide_eq_true (hOn i (List.mem_toFinset.mp hi))

lemma selected_are_possible : p.selectedExpanded R.mask ⊆ p.a.possible :=
  (p.selected_are_allowed R).trans (filter_subset _ _)

lemma selected_partition : Partition p.a.expandedRoot (p.selectedExpanded R.mask) := by
  obtain ⟨l,hW,hL,_,_⟩ := p.routes.successful_route R.noFallback R.walk R.enabled
  unfold selectedExpanded
  rw [← hL]
  exact p.partition_of_walk hW

theorem decoded_partition : Partition p.a.C (p.selectedPhysical R.mask) ∧
    p.selectedMiddle R.mask ∩ p.a.heavyLabels = p.a.G.interCluster p.a.C (p.selectedPhysical R.mask) ∩ p.a.heavyLabels := by
  apply physical_partition p.a.heavy_inside ((p.selected_expanded_eq (p.selected_are_possible R)) ▸ p.selected_partition R)
  intro F hF
  exact nonempty_iff_ne_empty.mpr (p.member_selectedPhysical.mp hF).1

lemma decoded_frontier : p.a.G.frontier p.a.d p.a.C p.a.X p.a.table (p.selectedPhysical R.mask) := by
  have h := (p.decoded_partition R).1
  refine ⟨h.covers,h.disjoint,fun F hF => ?_⟩
  obtain ⟨hC,hP,hValid⟩ := mem_filter.mp (p.selected_physical_stops (p.selected_are_possible R) hF)
  exact ⟨hP,hC,hValid⟩

@[reducible, expose] def decoded : ChosenFrontier :=
  ⟨p.a,p.selectedPhysical R.mask,p.decoded_frontier R,p.selectedBypasses R.mask⟩

lemma decoded_expanded : p.selectedExpanded R.mask = (p.decoded R).expanded := by
  change p.selectedExpanded R.mask = expandedMembers p.a.G p.a.heavyLabels p.a.C (p.selectedPhysical R.mask)
  rw [p.selected_expanded_eq (p.selected_are_possible R),expand_members_eq]
  apply congrArg (fun S => (p.selectedPhysical R.mask).image (extendedShore p.a.G p.a.heavyLabels) ∪ S)
  ext D
  refine ⟨?_,?_⟩
  · intro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    have hI := p.decoded_partition R |>.2
    have hx : e.val ∈ p.selectedMiddle R.mask ∩ p.a.heavyLabels := mem_inter.mpr ⟨(mem_filter.mp he).2,e.property⟩
    exact (subdivision_stop_mem e.property).mpr (mem_inter.mp (hI ▸ hx)).1
  · intro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    have hI := p.decoded_partition R |>.2
    have hx : e.val ∈ p.a.G.interCluster p.a.C (p.selectedPhysical R.mask) ∩ p.a.heavyLabels :=
      mem_inter.mpr ⟨(mem_filter.mp he).2,e.property⟩
    exact (subdivision_stop_mem e.property).mpr (mem_inter.mp (hI.symm ▸ hx)).1

end WeightedECSS.Frontier.FrontierRoutes
