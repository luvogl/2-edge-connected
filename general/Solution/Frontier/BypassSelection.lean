module

public import Solution.Frontier.BypassShore
public import Solution.Frontier.FinishFrontier
import Mathlib.Tactic

/-! Transfer bypass witnesses between the selected deficient partition and
any other description of its two shores. The comparison test and the
rounding test then use the same physical label set. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

namespace FrontierInput

variable (a : FrontierInput) (r : Removal a.G a.heavyLabels) (b : a.RemovalCut r)

lemma remaining_iff (S : Edges a.G) (e : E a.G) :
    e ∈ r.remaining S ↔ e ∈ S ∧ r.skipped ≠ some e := by
  cases r
  · simp [Removal.remaining,Removal.skipped]
  · simp only [Removal.remaining,Removal.skipped,mem_erase,ne_eq,Option.some.injEq]
    tauto

lemma bypass_mem_iff (e : E a.G) :
    e ∈ a.bypasses r b ↔ e ∈ r.remaining (linksBetween a.G (a.physicalLeft r b) (a.physicalRight r b)) := by
  rw [bypasses,mem_sdiff,a.remaining_iff r]
  apply and_congr_right
  intro he
  refine ⟨?_,fun h => r.bypass_light a.heavy_inside (fun e => (a.boxed.1 e).1) a.heavy_mass b e h he⟩
  intro hJ hSome
  cases r with
  | cluster F => contradiction
  | subdivision f hf =>
    exact hJ ((Option.some.inj hSome) ▸ hf)


lemma bypasses_same {b' : a.RemovalCut r}
    (h : (b.left = b'.left ∧ b.right = b'.right) ∨ (b.left = b'.right ∧ b.right = b'.left)) :
    a.bypasses r b = a.bypasses r b' := by
  rcases h with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · simp only [bypasses,physicalLeft,physicalRight,hl,hr]
  · simp only [bypasses,physicalLeft,physicalRight,hl,hr]
    rw [linksBetween_comm]

lemma virtual_same {b' : a.RemovalCut r} (hFC : r.physical ⊆ a.C)
    (h : (b.left = b'.left ∧ b.right = b'.right) ∨ (b.left = b'.right ∧ b.right = b'.left)) :
    a.usesVirtual r b ↔ a.usesVirtual r b' := by
  rcases h with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · simp only [usesVirtual,physicalLeft,hl]
  · have h' : a.usesVirtual r b ↔ a.usesVirtual r b'.swap := by
      simp only [usesVirtual,physicalLeft,hl,DeficientSplit.swap]
    exact h'.trans (a.usesVirtual_swap r b' hFC)

end FrontierInput

namespace ChosenFrontier

variable (f : ChosenFrontier)

lemma physical_possible {F : Shore f.aG} (hF : F ∈ f.members) :
    F ∈ f.a.physicalStops := by
  obtain ⟨hP,hC,hCan⟩ := f.front.2.2 F hF
  exact mem_filter.mpr ⟨hC,hP,hCan⟩

lemma all_expanded_possible :
    expandedMembers f.aG f.a.heavyLabels f.a.C f.members ⊆ f.a.possible := by
  intro F hF
  rcases expanded_mem_iff.mp hF with ⟨V,hV,rfl⟩ | ⟨e,he,hI,rfl⟩
  · exact mem_union_left _ (mem_image_of_mem _ (f.physical_possible hV))
  · exact mem_union_right _ ((subdivision_stop_mem he).mpr (mem_univ _))

lemma no_straddle {D : Shore f.a.Expanded}
    (hD : D ∈ expandedMembers f.aG f.a.heavyLabels f.a.C f.members)
    (b : DeficientSplit f.a.Expanded f.a.capacity f.a.expandedRoot D)
    {F : Shore f.a.Expanded} (hF : F ∈ expandedMembers f.aG f.a.heavyLabels f.a.C f.members) (hNe : F ≠ D) :
    F ⊆ b.left ∨ F ⊆ b.right := by
  have P := expanded_partition f.partition f.a.heavy_inside
  have hInside := P.inside hF
  have hDis := P.disjoint F hF D hD hNe
  have hBor : F.card = 1 ∨ borderMass f.a.Expanded f.a.capacity F ≤ 201/100 := by
    by_cases h : F.card = 1
    · exact Or.inl h
    · exact Or.inr (f.a.possible_border (f.all_expanded_possible hF) h)
  exact b.no_straddle hInside hDis f.a.expanded_lower hBor f.a.expanded_nonneg

lemma provided_iff (I : Edges f.aG) (r : Removal f.aG f.a.heavyLabels) (b : f.a.RemovalCut r) :
    f.quotient.supplied f.a.g I r b ↔ (I ∩ f.a.bypasses r b).Nonempty ∨ f.a.usesVirtual r b := by
  change (I ∩ r.remaining (linksBetween f.aG (f.a.physicalLeft r b) (f.a.physicalRight r b))).Nonempty ∨
    f.a.usesVirtual r b ↔ _
  have h : r.remaining (linksBetween f.aG (f.a.physicalLeft r b) (f.a.physicalRight r b)) = f.a.bypasses r b := by
    ext e
    exact (f.a.bypass_mem_iff r b e).symm
  rw [h]

theorem comparison_bypasses_cluster (B : Edges f.aG) (hB : f.a.G.joinsFrontier f.a.C f.a.X f.members B)
    (v : f.quotient.Id) (hv : v ∈ f.quotient.terminalMask)
    (b : f.a.RemovalCut (.cluster (f.quotient.member v))) :
    (B ∩ f.a.bypasses _ b).Nonempty ∨ f.a.usesVirtual _ b := by
  let D := f.quotient.member v
  apply (f.provided_iff B _ b).mp
  apply f.quotient.comparison_supplies_cluster f.a.g B hB f.a.boxed v hv b
  intro F hF
  have hD' : extendedShore f.aG f.a.heavyLabels D ∈ expandedMembers f.aG f.a.heavyLabels f.a.C f.members :=
    expanded_mem_iff.mpr (Or.inl ⟨D,f.quotient.member_mem v,rfl⟩)
  have hF' : extendedShore f.aG f.a.heavyLabels F ∈ expandedMembers f.aG f.a.heavyLabels f.a.C f.members :=
    expanded_mem_iff.mpr (Or.inl ⟨F,(mem_erase.mp hF).2,rfl⟩)
  exact f.no_straddle hD' b hF' (extended_injective.ne (mem_erase.mp hF).1)

theorem comparison_bypasses_subdivision (B : Edges f.aG) (hB : f.a.G.joinsFrontier f.a.C f.a.X f.members B)
    (e : E f.aG) (he : e ∈ f.a.heavyLabels) (hI : e ∈ f.quotient.inter)
    (b : f.a.RemovalCut (.subdivision e he)) :
    (B ∩ f.a.bypasses _ b).Nonempty ∨ f.a.usesVirtual _ b := by
  apply (f.provided_iff B _ b).mp
  apply f.quotient.comparison_supplies_subdivision f.a.g B hB f.a.boxed e he b
  intro F hF
  have hD' : ({middleVertex f.aG f.a.heavyLabels e he} : Shore f.a.Expanded) ∈
      expandedMembers f.aG f.a.heavyLabels f.a.C f.members := expanded_mem_iff.mpr (Or.inr ⟨e,he,hI,rfl⟩)
  have hF' : extendedShore f.aG f.a.heavyLabels F ∈ expandedMembers f.aG f.a.heavyLabels f.a.C f.members :=
    expanded_mem_iff.mpr (Or.inl ⟨F,hF,rfl⟩)
  refine f.no_straddle hD' b hF' ?_
  intro h
  have hPart := originalPart_extended (G := f.a.G) (J := f.a.heavyLabels) F
  change extendedShore f.a.G f.a.heavyLabels F = {middleVertex f.a.G f.a.heavyLabels e he} at h
  rw [h,originalPart_middle e he] at hPart
  have hEmpty : F = ∅ := hPart.symm
  exact (f.partition.nonempty F hF).ne_empty hEmpty

end ChosenFrontier
end WeightedECSS.Frontier
