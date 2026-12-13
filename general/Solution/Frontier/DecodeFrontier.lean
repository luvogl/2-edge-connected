module

public import Solution.Frontier.BypassSelection
public import Solution.Frontier.SegmentRouteSoundness
import Mathlib.Tactic

/-! A selected bypass is intermember, and a bypass chosen for the detected
partition also serves any equivalent deficient cut. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.ChosenFrontier
open Graph

variable (f : ChosenFrontier)

abbrev expanded := expandedMembers f.aG f.a.heavyLabels f.a.C f.members

lemma bypass_in_quotient (r : Removal f.aG f.a.heavyLabels) (b : f.a.RemovalCut r)
    (hD : r.expanded ∈ f.expanded) (e : E f.aG) (he : e ∈ f.a.bypasses r b) :
    e ∈ f.quotient.inter := by
  let L := f.a.physicalLeft r b
  let R := f.a.physicalRight r b
  have hCover := f.a.covers_physical r b
  have hC : L ∪ R ⊆ f.a.C := hCover.symm ▸ sdiff_subset
  have hSide (v w : V f.aG) (hv : v ∈ L) (hw : w ∈ R) (F : Shore f.aG) (hF : F ∈ f.members) :
      ¬ (v ∈ F ∧ w ∈ F) := by
    rintro ⟨hVF,hWF⟩
    let EF := extendedShore f.aG f.a.heavyLabels F
    have hF' : EF ∈ f.expanded := expanded_mem_iff.mpr (Or.inl ⟨F,hF,rfl⟩)
    have hV' := (mem_originalPart f.aG f.a.heavyLabels b.left v).mp hv
    have hW' := (mem_originalPart f.aG f.a.heavyLabels b.right w).mp hw
    have hVE : originalVertex f.aG f.a.heavyLabels v ∈ EF :=
      (original_mem_extended f.aG f.a.heavyLabels F v).mpr hVF
    have hWE : originalVertex f.aG f.a.heavyLabels w ∈ EF :=
      (original_mem_extended f.aG f.a.heavyLabels F w).mpr hWF
    have hNe : EF ≠ r.expanded := fun h =>
      disjoint_left.mp b.left_disjoint_deleted hV' (h ▸ hVE)
    rcases f.no_straddle hD b hF' hNe with hL | hR
    · exact disjoint_left.mp b.disjoint (hL hWE) hW'
    · exact disjoint_left.mp b.disjoint hV' (hR hVE)
  have he' : e ∈ linksBetween f.aG L R := (mem_sdiff.mp he).1
  rcases mem_linksBetween.mp he' with ⟨hL,hR⟩ | ⟨hL,hR⟩
  · have hInt : e ∈ f.a.G.internal univ f.a.C :=
      mem_filter.mpr ⟨mem_univ _,hC (mem_union_left _ hL),hC (mem_union_right _ hR)⟩
    apply (f.partition.inter_iff_no_containing hInt).mpr
    rintro ⟨F,hF,h⟩
    exact hSide _ _ hL hR F hF (mem_filter.mp h).2
  · have hInt : e ∈ f.a.G.internal univ f.a.C :=
      mem_filter.mpr ⟨mem_univ _,hC (mem_union_right _ hR),hC (mem_union_left _ hL)⟩
    apply (f.partition.inter_iff_no_containing hInt).mpr
    rintro ⟨F,hF,h⟩
    exact hSide _ _ hL hR F hF ⟨(mem_filter.mp h).2.2,(mem_filter.mp h).2.1⟩

lemma all_deficiencies_supplied (r : Removal f.aG f.a.heavyLabels)
    (hD : r.expanded ∈ f.expanded) (hBor : borderMass f.a.Expanded f.a.capacity r.expanded ≤ 201/100)
    (hFC : r.physical ⊆ f.a.C)
    (hFind : ∀ b : f.a.RemovalCut r, (f.a.detects r.expanded).reply = some b →
      (f.boughtBypasses ∩ f.a.bypasses r b).Nonempty ∨ f.a.usesVirtual r b)
    (b : f.a.RemovalCut r) :
    f.quotient.supplied f.a.g f.boughtBypasses r b := by
  obtain ⟨b',hb'⟩ := (f.a.detects r.expanded).reply_available ⟨b⟩
  have hh := hFind b' hb'
  have hSub : r.expanded ⊆ f.a.expandedRoot := f.a.possible_inside (f.all_expanded_possible hD)
  have hSame := b.unique_pair (b := b') hSub f.a.expanded_nonneg f.a.expanded_lower f.a.expanded_border hBor
  have hEdges := f.a.bypasses_same r b hSame
  have hVirt := f.a.virtual_same r b hFC hSame
  exact (f.provided_iff _ r b).mpr (hh.elim (fun h => Or.inl (hEdges.symm ▸ h)) (fun h => Or.inr (hVirt.mpr h)))

theorem finish_detected
    (hBuy : ∀ e ∈ f.boughtBypasses, ∃ (r : Removal f.aG f.a.heavyLabels) (b : f.a.RemovalCut r),
      r.expanded ∈ f.expanded ∧ e ∈ f.a.bypasses r b)
    (hCheck : ∀ (r : Removal f.aG f.a.heavyLabels), r.expanded ∈ f.expanded →
      ((∃ v ∈ f.quotient.terminalMask, r = .cluster (f.quotient.member v)) ∨
        (∃ e, ∃ h : e ∈ f.a.heavyLabels, e ∈ f.quotient.inter ∧ r = .subdivision e h)) →
      ∀ b : f.a.RemovalCut r, (f.a.detects r.expanded).reply = some b →
        (f.boughtBypasses ∩ f.a.bypasses r b).Nonempty ∨ f.a.usesVirtual r b) :
    ∃ B, MachineSelective.runs f.request (setWord B) ∧
      f.a.G.statePurchase f.a.C f.a.X (f.physicalPurchase B) ∧
      f.a.G.cost f.a.d (f.physicalPurchase B) ≤ f.budget := by
  apply f.finish
  · intro e he
    obtain ⟨r,b,hD,h⟩ := hBuy e he
    exact f.bypass_in_quotient r b hD e h
  · intro e he hI b
    change e ∈ f.a.heavyLabels at he
    let r : Removal f.aG f.a.heavyLabels := .subdivision e he
    have hD : r.expanded ∈ f.expanded := expanded_mem_iff.mpr (Or.inr ⟨e,he,hI,rfl⟩)
    have hCap : borderMass f.a.Expanded f.a.capacity r.expanded ≤ 201/100 :=
      f.a.artificial_border ((subdivision_stop_mem he).mpr (mem_univ _))
    exact f.all_deficiencies_supplied r hD hCap (empty_subset _)
      (hCheck r hD (Or.inr ⟨e,he,hI,rfl⟩)) b
  · intro v hv b
    let r : Removal f.aG f.a.heavyLabels := .cluster (f.quotient.member v)
    have hD : r.expanded ∈ f.expanded := expanded_mem_iff.mpr (Or.inl ⟨_,f.quotient.member_mem v,rfl⟩)
    have hF := f.physical_possible (f.quotient.member_mem v)
    have hBor : borderMass f.a.Expanded f.a.capacity r.expanded ≤ 201/100 := by
      change borderMass f.a.Expanded f.a.capacity (extendedShore _ _ _) ≤ _
      rw [extended_border]
      exact f.a.physical_border hF (ne_of_gt (mem_filter.mp hv).2)
    exact f.all_deficiencies_supplied r hD hBor (f.partition.inside (f.quotient.member_mem v))
      (hCheck r hD (Or.inl ⟨v,hv,rfl⟩)) b

end WeightedECSS.Frontier.ChosenFrontier
