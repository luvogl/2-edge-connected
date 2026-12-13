module

public import Solution.Frontier.StopCatalogue
import Mathlib.Tactic

/-! Relate the catalogue flags to exposure, availability, and deletion
of members in the expanded hierarchy. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.FrontierInput
open Graph

variable (a : FrontierInput)

lemma within_exterior {F : Shore a.G} (hF : F ⊆ a.C) :
    a.G.cut (a.G.cut univ a.C) F = linksBetween a.G F (univ \ a.C) := by
  ext e
  simp only [Graph.mem_cut_iff,mem_univ,true_and,mem_linksBetween,mem_sdiff]
  have h₁ (h : (a.G.ends e).1 ∈ F) := hF h
  have h₂ (h : (a.G.ends e).2 ∈ F) := hF h
  tauto

lemma physical_exposed {F : Shore a.G} (hF : F ⊆ a.C) :
    (a.physicalCandidate F).exposed = true ↔ a.exposed (a.physicalCandidate F).shore := by
  unfold physicalCandidate ExtendJob.exposedBit exposed
  simp only [decide_eq_true_eq]
  unfold expandedRoot
  rw [exterior_unchanged a.heavyLabels (realPoint a.g) a.heavy_inside hF]
  rw [ExtendJob.exteriorAtoms,a.within_exterior hF]
  change ((8 : ℚ)/10 ≤ ∑ e ∈ linksBetween a.G F (univ \ a.C),a.g e) ↔
    ((8 : ℝ)/10 ≤ ∑ e ∈ linksBetween a.G F (univ \ a.C),(a.g e : ℝ))
  have hl := Rat.cast_le (K := ℝ) (p := 8/10)
    (q := ∑ e ∈ linksBetween a.G F (univ \ a.C),a.g e)
  push_cast at hl
  exact hl.symm

private lemma not_linked_middle {e : E a.G} (he : e ∈ a.heavyLabels) :
    linksBetween a.Expanded {middleVertex a.G a.heavyLabels e he} (univ \ a.expandedRoot) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  let j := a.G.bidirectedArc i
  have hE (f : E a.G) (hf : f ∈ a.heavyLabels) :
      originalVertex a.G a.heavyLabels (a.G.ends f).1 ∈ a.expandedRoot ∧
        originalVertex a.G a.heavyLabels (a.G.ends f).2 ∈ a.expandedRoot ∧
        middleVertex a.G a.heavyLabels f hf ∈ a.expandedRoot := by
    have h := (mem_filter.mp (a.heavy_inside hf)).2
    exact ⟨(original_mem_extended _ _ _ _).mpr h.1,(original_mem_extended _ _ _ _).mpr h.2,
      (middle_mem_extended _ _ _ _ _).mpr (a.heavy_inside hf)⟩
  have hLink := mem_linksBetween.mp hi
  change (((subdividedEnds a.G a.heavyLabels j).1 ∈ ({middleVertex a.G a.heavyLabels e he} : Shore a.Expanded)) ∧
      (subdividedEnds a.G a.heavyLabels j).2 ∈ (univ \ a.expandedRoot)) ∨
    ((subdividedEnds a.G a.heavyLabels j).2 ∈ ({middleVertex a.G a.heavyLabels e he} : Shore a.Expanded) ∧
      (subdividedEnds a.G a.heavyLabels j).1 ∈ (univ \ a.expandedRoot)) at hLink
  rcases j with ⟨f,b⟩
  by_cases hf : f ∈ a.heavyLabels
  · have hh := hE f hf
    cases b
    · rw [subdividedEnds_left f hf] at hLink
      exact hLink.elim (fun h => (mem_sdiff.mp h.2).2 hh.2.2) (fun h => (mem_sdiff.mp h.2).2 hh.1)
    · rw [subdividedEnds_right f hf] at hLink
      exact hLink.elim (fun h => (mem_sdiff.mp h.2).2 hh.2.1) (fun h => (mem_sdiff.mp h.2).2 hh.2.2)
  · have hh (v : V a.G) : originalVertex a.G a.heavyLabels v ∉ ({middleVertex a.G a.heavyLabels e he} : Shore a.Expanded) := by
      exact fun h => (middleVertex_not_original a.G a.heavyLabels e he v).symm (mem_singleton.mp h)
    cases hEnds : a.G.ends f with
    | mk v w =>
      have h : a.G.ends (f,b).1 = (v,w) := hEnds
      cases b <;> simp only [subdividedEnds,h,dite_eq_right hf,Bool.false_eq_true,ite_true,ite_false,hh,false_and,false_or] at hLink

theorem artificial_unexposed {e : E a.G} (he : e ∈ a.heavyLabels) :
    ¬ a.exposed (a.artificialCandidate e).shore := by
  rw [artificialCandidate,dite_eq_left he]
  change ¬ (8 : ℝ)/10 ≤ a.Expanded.mass a.capacity
    (linksBetween a.Expanded {middleVertex a.G a.heavyLabels e he} (univ \ a.expandedRoot))
  rw [a.not_linked_middle he]
  norm_num [mass]

lemma physical_in_catalogue {F : Shore a.G} (hF : F ∈ a.G.clusters a.d) :
    a.physicalCandidate F ∈ a.catalogue := by
  rw [catalogue]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨F,(a.G.mem_hierarchyRows a.d F).mpr hF,rfl⟩)

lemma artificial_in_catalogue (e : E a.G) : a.artificialCandidate e ∈ a.catalogue := by
  rw [catalogue]
  exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨e,rfl⟩)

theorem possible_from_catalogue {D : Shore a.Expanded} :
    D ∈ a.possible ↔ ∃ x ∈ a.catalogue, x.allowed = true ∧ x.shore = D := by
  constructor
  · intro hm
    rcases mem_union.mp hm with hm | hm
    · obtain ⟨F,hF,rfl⟩ := mem_image.mp hm
      obtain ⟨hc,hs,hStop⟩ := mem_filter.mp hF
      exact ⟨a.physicalCandidate F,a.physical_in_catalogue hc,decide_eq_true ⟨hs,hStop⟩,rfl⟩
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hm
      refine ⟨a.artificialCandidate e.val,a.artificial_in_catalogue e.val,?_,?_⟩ <;>
        simp only [artificialCandidate,dite_eq_left e.property]
  · rintro ⟨x,hx,hx',rfl⟩
    rw [catalogue,List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hx
      have hStop : F ⊂ a.C ∧ (F.card = 1 ∨ ∃ s ∈ a.table, a.G.canStop a.C a.X F s) := of_decide_eq_true hx'
      exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨(a.G.mem_hierarchyRows a.d F).mp hF,hStop⟩))
    · obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hx
      by_cases he : e ∈ a.heavyLabels
      · rw [artificialCandidate,dite_eq_left he]
        exact mem_union_right _ ((subdivision_stop_mem he).mpr (mem_univ _))
      · simp [artificialCandidate,he] at hx'

end WeightedECSS.Frontier.FrontierInput
