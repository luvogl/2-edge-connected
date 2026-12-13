module

public import Solution.Frontier.QuotientMass
import Mathlib.Tactic

/-! Express a quotient cut after deletion as a cut between the surviving
physical vertices, with the virtual label carrying zero guide mass. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.QuotientData
open Graph

variable (q : QuotientData) (d : Guide q.G) (I : Edges q.G) (hd : ∀ e, 0 ≤ d e)

lemma delete_as_physical_or_virtual (H : Finset q.Label) (v : q.Id) (S : Finset q.Id) :
    deleteCut (q.graph d I hd) H v S =
      (q.G.cut (q.G.internal (q.bought H) (q.C \ q.member v)) (q.foldShore S)).image q.physical ∪
        if q.virtual ∈ deleteCut (q.graph d I hd) H v S then {q.virtual} else ∅ := by
  ext i
  refine Fin.addCases ?_ ?_ i
  · intro e
    change q.physical e ∈ deleteCut (q.graph d I hd) H v S ↔ q.physical e ∈ _
    rw [q.physical_delete d I hd H v S e,mem_union,mem_image]
    simp only [q.phys_inj.eq_iff,exists_eq_right]
    split <;> simp [q.phys_ne_virt e]
  · intro j
    have hj : j.natAdd q.G.m = q.virtual := by rw [show j = (0 : Fin 1) from Subsingleton.elim _ _]; rfl
    rw [hj,mem_union]
    have hNot : q.virtual ∉ (q.G.cut (q.G.internal (q.bought H) (q.C \ q.member v)) (q.foldShore S)).image q.physical := by
      rintro h
      obtain ⟨e,_,hEq⟩ := mem_image.mp h
      exact q.phys_ne_virt e hEq
    by_cases h : q.virtual ∈ deleteCut (q.graph d I hd) H v S <;> simp [hNot,h]

lemma mass_delete (g : Guide q.G) (H : Finset q.Label) (v : q.Id) (S : Finset q.Id) :
    (∑ e ∈ deleteCut (q.graph d I hd) H v S,q.guide g e) =
      ∑ e ∈ q.G.cut (q.G.internal (q.bought H) (q.C \ q.member v)) (q.foldShore S),g e := by
  rw [q.delete_as_physical_or_virtual d I hd H v S]
  have hDis : Disjoint ((q.G.cut (q.G.internal (q.bought H) (q.C \ q.member v)) (q.foldShore S)).image q.physical)
      (if q.virtual ∈ deleteCut (q.graph d I hd) H v S then {q.virtual} else ∅) := by
    split
    · apply disjoint_left.mpr
      intro i hi hv
      obtain ⟨e,_,rfl⟩ := mem_image.mp hi
      exact q.phys_ne_virt e (mem_singleton.mp hv)
    · exact disjoint_empty_right _
  rw [sum_union hDis,sum_image q.phys_inj.injOn]
  have hZero : (∑ i ∈ (if q.virtual ∈ deleteCut (q.graph d I hd) H v S then {q.virtual} else ∅),q.guide g i) = 0 := by
    split <;> simp [q.guide_virtual]
  rw [hZero,add_zero]
  apply sum_congr rfl
  intro e he
  have hInt := ((q.G.mem_cut_iff _ _ _).mp he).1
  have hi := (q.bought_label (mem_filter.mp hInt).1).1
  rw [q.guide_physical,ite_eq_left hi]

lemma foldShore_after (v : q.Id) (S : Finset q.Id) (hv : v ∉ S) :
    q.foldShore ((univ.erase v) \ S) = (q.C \ q.member v) \ q.foldShore S := by
  ext w
  by_cases hw : w ∈ q.C
  · have hOne := q.route_in hw ({v} : Finset q.Id)
    rw [q.foldShore_route_single v,mem_singleton] at hOne
    rw [q.route_in hw]
    simp only [mem_sdiff,mem_erase,mem_univ,true_and,q.route_in hw,hw,hOne,and_true]
  · have hL : w ∉ q.foldShore ((univ.erase v) \ S) := fun h => hw (q.foldShore_subset _ h)
    simp [hL,hw]

lemma foldShore_subset_after (v : q.Id) (S : Finset q.Id) (hv : v ∉ S) :
    q.foldShore S ⊆ q.C \ q.member v := by
  intro w hw
  have hC := q.foldShore_subset S hw
  have hOne := q.route_in hC ({v} : Finset q.Id)
  rw [q.foldShore_route_single v,mem_singleton] at hOne
  refine mem_sdiff.mpr ⟨hC,fun h => hv ?_⟩
  have hm := (q.route_in hC S).mp hw
  rwa [hOne.mp h] at hm

lemma physical_delete_between (v : q.Id) (S : Finset q.Id) (hv : v ∉ S) :
    q.G.cut (q.G.internal q.inter (q.C \ q.member v)) (q.foldShore S) =
      linksBetween q.G (q.foldShore S) (q.foldShore ((univ.erase v) \ S)) := by
  have hS := q.foldShore_subset_after v S hv
  rw [q.internal_cut_between hS (q.foldShore_after v S hv)]
  exact inter_eq_right.mpr (q.between_is_inter S ((univ.erase v) \ S) disjoint_sdiff)

lemma virtual_delete_of_cross (H : Finset q.Label) (v : q.Id) (S : Finset q.Id) (hV : q.virtual ∈ H)
    (hAvoid : q.G.cut q.X (q.member v) = ∅) (hCross : q.G.virtualCross q.X (q.foldShore S) = 1) :
    q.virtual ∈ deleteCut (q.graph d I hd) H v S := by
  have hC := q.virtual_crossing (d := d) (I := I) (hd := hd) S
  rw [hCross] at hC
  have hv : q.virtual ∈ (q.graph d I hd).cut univ S := by
    by_contra hn
    simp [hn] at hC
  have hCross' := ((q.graph d I hd).mem_cut_iff _ _ _).mp hv |>.2
  rw [mem_deleteCut_iff]
  refine ⟨hV,?_,?_,hCross'⟩
  all_goals
    cases hChoice : q.exits with
    | pair e f hne hXF he hf =>
      have hEnds : (q.graph d I hd).ends q.virtual = (q.route (insideEnd q.G q.C e),q.route (insideEnd q.G q.C f)) := by
        change q.ends q.virtual = _
        rw [ends,virtual,show Fin.last q.G.m = (0 : Fin 1).natAdd q.G.m from rfl,Fin.addCases_right,virtEnds,hChoice]
      rw [hEnds]
      have hAway (g : E q.G) (hg : g ∈ q.X) (hg' : g ∈ q.G.cut univ q.C) : q.route (insideEnd q.G q.C g) ≠ v := by
        intro hEq
        have hIn := q.route_mem (insideEnd q.G q.C g) (exit_ends hg').1
        rw [hEq] at hIn
        have hCut := (exit_cross_iff (q.part.inside (q.member_mem v)) hg').mpr hIn
        have hXin := (q.G.mem_cut_iff _ _ _).mpr ⟨hg,((q.G.mem_cut_iff _ _ _).mp hCut).2⟩
        exact notMem_empty g (hAvoid ▸ hXin)
      first
      | exact hAway e (hXF.symm ▸ (mem_insert_self _ _ : e ∈ ({e,f} : Edges q.G))) he
      | exact hAway f (hXF.symm ▸ mem_insert_of_mem (mem_singleton_self _)) hf
    | empty hEmpty => simp [hEmpty,virtualCross,cut] at hCross

end WeightedECSS.Frontier.QuotientData
