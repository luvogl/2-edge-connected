module

public import Solution.Frontier.LiftedCutStructure
import Mathlib.Tactic

/-! Lift a partition after deleting a physical member or a subdivision
vertex. The two types of deletion share the same color assignment. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

inductive Removal (G : Graph) (J : Edges G)
  | cluster (F : Shore G)
  | subdivision (e : E G) (mem : e ∈ J)

namespace Removal

variable {G : Graph} {J : Edges G} (r : Removal G J)

@[expose] def physical : Shore G :=
  match r with
  | cluster F => F
  | subdivision _ _ => ∅

@[expose] def expanded : Shore (subdivided G J) :=
  match r with
  | cluster F => extendedShore G J F
  | subdivision e he => {middleVertex G J e he}

@[expose] def skipped : Option (E G) :=
  match r with
  | cluster _ => none
  | subdivision e _ => some e

@[expose] def remaining (B : Edges G) : Edges G :=
  match r with
  | cluster _ => B
  | subdivision e _ => B.erase e

@[simp] lemma original_mem (v : V G) :
    originalVertex G J v ∈ r.expanded ↔ v ∈ r.physical := by
  cases r
  · exact original_mem_extended G J _ _
  · simp [expanded,physical,Ne.symm (middleVertex_not_original G J _ _ _)]

lemma middle_survives {C : Shore G} (hJ : J ⊆ G.internal univ C) (e : E G) (he : e ∈ J) :
    middleVertex G J e he ∈ extendedShore G J C \ r.expanded ↔
      r.skipped ≠ some e ∧ ((G.ends e).1 ∈ C \ r.physical ∨ (G.ends e).2 ∈ C \ r.physical) := by
  have hC := (mem_filter.mp (hJ he)).2
  rw [mem_sdiff,middle_mem_extended]
  cases r with
  | cluster F =>
    rw [expanded,middle_mem_extended]
    simp only [skipped,physical,mem_sdiff,hC.1,hC.2,true_and,ne_eq,reduceCtorEq,not_false_eq_true,
      internal,mem_filter,mem_univ]
    tauto
  | subdivision f hf =>
    have hEq : middleVertex G J e he = middleVertex G J f hf ↔ e = f := by
      refine ⟨middleVertex_injective G J he hf,?_⟩
      rintro rfl
      rfl
    simp [expanded,skipped,physical,hJ he,hC.1,hC.2,hEq,eq_comm]

variable {C S T : Shore G} (hJ : J ⊆ G.internal univ C)
variable (hCover : S ∪ T = C \ r.physical) (hDis : Disjoint S T)

@[expose] def lifted (S T : Shore G) : V (subdivided G J) → Side :=
  subdividedSide G J (physicalSide G S T) r.skipped

lemma orig_left : originalPart G J (coloredShore (subdivided G J) (r.lifted S T) .left) = S := by
  ext v
  rw [mem_originalPart,mem_coloredShore,lifted,subdividedSide_original,← mem_coloredShore,physicalSide_left]

include hDis in
lemma orig_right : originalPart G J (coloredShore (subdivided G J) (r.lifted S T) .right) = T := by
  ext v
  rw [mem_originalPart,mem_coloredShore,lifted,subdividedSide_original,← mem_coloredShore,physicalSide_right G S T hDis]

include hCover in
private lemma physical_not_omitted (v : V G) :
    physicalSide G S T v ≠ Side.omitted ↔ v ∈ C \ r.physical := by
  rw [← hCover,mem_union]
  by_cases hS : v ∈ S <;> by_cases hT : v ∈ T <;> simp [physicalSide,hS,hT]

include hJ hCover

lemma lifted_not_omitted (v : V (subdivided G J)) :
    r.lifted S T v ≠ Side.omitted ↔ v ∈ extendedShore G J C \ r.expanded := by
  rcases expanded_vertex_cases G J v with ⟨a,rfl⟩ | ⟨e,he,rfl⟩
  · rw [lifted,subdividedSide_original,mem_sdiff,original_mem_extended,r.original_mem]
    simpa only [mem_sdiff] using r.physical_not_omitted hCover a
  · rw [lifted,subdividedSide_middle G J _ _ he,r.middle_survives hJ e he]
    by_cases h : r.skipped = some e
    · simp [h]
    · rw [ite_eq_right h,and_iff_right h,← r.physical_not_omitted hCover (G.ends e).1,
        ← r.physical_not_omitted hCover (G.ends e).2]
      by_cases hA : physicalSide G S T (G.ends e).1 = Side.omitted <;> simp [hA]

lemma lifted_covers :
    coloredShore (subdivided G J) (r.lifted S T) .left ∪ coloredShore (subdivided G J) (r.lifted S T) .right =
      extendedShore G J C \ r.expanded := by
  ext v
  rw [mem_union,mem_coloredShore,mem_coloredShore,← r.lifted_not_omitted hJ hCover v]
  cases r.lifted S T v <;> simp

omit hJ hCover in
include hDis in
lemma lifted_mass (u : Point G) :
    crossingMass (subdivided G J) (subdividedPoint G J u) (coloredShore (subdivided G J) (r.lifted S T) .left)
      (coloredShore (subdivided G J) (r.lifted S T) .right) = G.mass u (r.remaining (linksBetween G S T)) := by
  cases r with
  | cluster F => exact no_physical_mass_shift G J u S T hDis
  | subdivision e he => exact mass_shift_except_label G J u S T hDis e he

include hDis in
@[reducible, expose] def liftDeficient (u : Point G) (hS : S.Nonempty) (hT : T.Nonempty)
    (hMass : G.mass u (r.remaining (linksBetween G S T)) < 1/100) :
    DeficientSplit (subdivided G J) (subdividedPoint G J u) (extendedShore G J C) r.expanded := by
  let L := coloredShore (subdivided G J) (r.lifted S T) .left
  let R := coloredShore (subdivided G J) (r.lifted S T) .right
  refine ⟨L,R,?_,?_,?_,r.lifted_covers hJ hCover,?_⟩
  · obtain ⟨v,hv⟩ := hS
    exact ⟨originalVertex G J v,(mem_originalPart G J L v).mp ((r.orig_left (S := S) (T := T)).symm ▸ hv)⟩
  · obtain ⟨v,hv⟩ := hT
    exact ⟨originalVertex G J v,(mem_originalPart G J R v).mp ((r.orig_right hDis).symm ▸ hv)⟩
  · apply disjoint_left.mpr
    intro v hv hw
    exact Side.noConfusion ((mem_coloredShore (subdivided G J) _ _ _).mp hv |>.symm.trans ((mem_coloredShore (subdivided G J) _ _ _).mp hw))
  · exact (r.lifted_mass hDis u).trans_lt hMass

omit hCover

theorem surviving_endpoint (e : E G) (he : e ∈ J) (h : middleVertex G J e he ∈ extendedShore G J C \ r.expanded) :
    originalVertex G J (G.ends e).1 ∈ extendedShore G J C \ r.expanded ∨
      originalVertex G J (G.ends e).2 ∈ extendedShore G J C \ r.expanded := by
  have h' := (r.middle_survives hJ e he).mp h
  have hEq (v : V G) : originalVertex G J v ∈ extendedShore G J C \ r.expanded ↔ v ∈ C \ r.physical := by
    rw [mem_sdiff,original_mem_extended G J C v,r.original_mem,mem_sdiff]
  rw [hEq,hEq]
  exact h'.2

theorem bypass_light {u : Point G} (hu : ∀ e, 0 ≤ u e) (hBig : ∀ e ∈ J, (98 : ℝ)/100 ≤ u e)
    (a : DeficientSplit (subdivided G J) (subdividedPoint G J u) (extendedShore G J C) r.expanded)
    (e : E G) (hSkip : r.skipped ≠ some e)
    (hBypass : e ∈ linksBetween G (originalPart G J a.left) (originalPart G J a.right)) :
    e ∉ J := by
  intro he
  have hex : middleVertex G J e he ∈ extendedShore G J C \ r.expanded := by
    refine (r.middle_survives hJ e he).mpr ⟨hSkip,?_⟩
    have hL {v : V G} (hv : v ∈ originalPart G J a.left) : v ∈ C \ r.physical := by
      have hh := a.left_subset ((mem_originalPart _ _ _ _).mp hv)
      exact mem_sdiff.mpr ⟨(original_mem_extended G J C v).mp (mem_sdiff.mp hh).1,fun hv' =>
        (mem_sdiff.mp hh).2 ((r.original_mem v).mpr hv')⟩
    have hR {v : V G} (hv : v ∈ originalPart G J a.right) : v ∈ C \ r.physical := by
      have hh := a.right_subset ((mem_originalPart _ _ _ _).mp hv)
      exact mem_sdiff.mpr ⟨(original_mem_extended G J C v).mp (mem_sdiff.mp hh).1,fun hv' =>
        (mem_sdiff.mp hh).2 ((r.original_mem v).mpr hv')⟩
    exact (mem_linksBetween.mp hBypass).elim (fun h => Or.inl (hL h.1)) (fun h => Or.inr (hL h.1))
  exact a.bypass_excludes_subdivision hu hBig e he hex hBypass

end Removal
end WeightedECSS.Frontier
