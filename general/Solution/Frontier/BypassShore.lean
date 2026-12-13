module

public import Solution.Frontier.ComparisonBypasses
public import Solution.Frontier.ExpandedHierarchy
import Mathlib.Tactic

/-! A deficient partition can be supplied by a light physical label or
by the state's virtual edge. These tests are symmetric in its shores. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.FrontierInput
open Graph

variable (a : FrontierInput)
variable (r : Removal a.G a.heavyLabels)

abbrev RemovalCut := DeficientSplit a.Expanded a.capacity a.expandedRoot r.expanded

variable (b : a.RemovalCut r)

@[expose] def physicalLeft : Shore a.G := originalPart a.G a.heavyLabels b.left

@[expose] def physicalRight : Shore a.G := originalPart a.G a.heavyLabels b.right

@[expose] def bypasses : Edges a.G :=
  (linksBetween a.G (a.physicalLeft r b) (a.physicalRight r b)) \ a.heavyLabels

@[expose] def usesVirtual : Prop :=
  a.G.cut a.X r.physical = ∅ ∧ a.G.virtualCross a.X (a.physicalLeft r b) = 1

lemma covers_physical : a.physicalLeft r b ∪ a.physicalRight r b = a.C \ r.physical := by
  ext v
  rw [physicalLeft,physicalRight,mem_union,mem_originalPart,mem_originalPart,← mem_union,b.covers,
    expandedRoot,mem_sdiff,original_mem_extended a.G a.heavyLabels a.C v,r.original_mem,mem_sdiff]

lemma physical_disjoint : Disjoint (a.physicalLeft r b) (a.physicalRight r b) :=
  disjoint_left.mpr fun v h h' =>
    disjoint_left.mp b.disjoint ((mem_originalPart a.G a.heavyLabels b.left v).mp h)
      ((mem_originalPart a.G a.heavyLabels b.right v).mp h')

lemma bypasses_swap : a.bypasses r b.swap = a.bypasses r b := by
  unfold bypasses physicalLeft physicalRight
  rw [show b.swap.left = b.right from rfl,show b.swap.right = b.left from rfl,linksBetween_comm]

lemma usesVirtual_swap (hFC : r.physical ⊆ a.C) : a.usesVirtual r b.swap ↔ a.usesVirtual r b := by
  unfold usesVirtual physicalLeft
  change (a.G.cut a.X r.physical = ∅ ∧ a.G.virtualCross a.X (a.physicalRight r b) = 1) ↔ _
  refine and_congr_right (fun hAvoid => ?_)
  let L := a.physicalLeft r b
  let R := a.physicalRight r b
  have hCover := a.covers_physical r b
  have hDis := a.physical_disjoint r b
  have hLC : L ⊆ a.C := (show L ⊆ a.C \ r.physical from hCover ▸ subset_union_left).trans sdiff_subset
  have hRC : R ⊆ a.C := (show R ⊆ a.C \ r.physical from hCover ▸ subset_union_right).trans sdiff_subset
  cases hExit : a.canonicalExits with
  | empty hX => simp [hX,virtualCross_empty]
  | pair e f hn hX he hf =>
    have hMember (j : E a.G) (hj : j ∈ a.X) (hc : j ∈ a.G.cut univ a.C) :
        insideEnd a.G a.C j ∈ L ↔ insideEnd a.G a.C j ∉ R := by
      have hInside := (exit_ends hc).1
      have hF : insideEnd a.G a.C j ∉ r.physical := by
        intro h
        have hh := (exit_cross_iff hFC hc).mpr h
        have hh' := (a.G.mem_cut_iff _ _ _).mpr ⟨hj,((a.G.mem_cut_iff _ _ _).mp hh).2⟩
        exact notMem_empty _ (hAvoid ▸ hh')
      have hUnion : insideEnd a.G a.C j ∈ L ∪ R := hCover.symm ▸ mem_sdiff.mpr ⟨hInside,hF⟩
      exact ⟨fun h => disjoint_left.mp hDis h,fun hn => (mem_union.mp hUnion).resolve_right hn⟩
    have hL := hMember e (hX.symm ▸ mem_insert_self _ _) he
    have hR := hMember f (hX.symm ▸ mem_insert_of_mem (mem_singleton_self _)) hf
    change a.G.virtualCross a.X R = 1 ↔ a.G.virtualCross a.X L = 1
    rw [hX,virtualCross_pair hn he hf hLC,virtualCross_pair hn he hf hRC]
    by_cases h₁ : insideEnd a.G a.C e ∈ R <;> by_cases h₂ : insideEnd a.G a.C f ∈ R
    · simp [h₁,h₂,show insideEnd a.G a.C e ∉ L from fun h => (hL.mp h) h₁,
        show insideEnd a.G a.C f ∉ L from fun h => (hR.mp h) h₂]
    · simp [h₁,h₂,show insideEnd a.G a.C e ∉ L from fun h => (hL.mp h) h₁,hR.mpr h₂]
    · simp [h₁,h₂,hL.mpr h₁,show insideEnd a.G a.C f ∉ L from fun h => (hR.mp h) h₂]
    · simp [h₁,h₂,hL.mpr h₁,hR.mpr h₂]

end WeightedECSS.Frontier.FrontierInput
