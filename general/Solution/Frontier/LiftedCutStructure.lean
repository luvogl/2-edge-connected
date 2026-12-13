module

public import Solution.Frontier.SubdivisionCuts
import Mathlib.Tactic

/-! A deficient cut after removing a frontier member has physical vertices
on both shores. Subdivision labels surviving the removal cannot bypass it. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

variable {G : Graph} {J : Edges G} {u : Point G}

lemma subdividedEnds_left (e : E G) (he : e ∈ J) :
    subdividedEnds G J (e,false) = (originalVertex G J (G.ends e).1,middleVertex G J e he) := by
  cases hEnds : G.ends e with
  | mk v w =>
    have h : G.ends (e,false).1 = (v,w) := hEnds
    simp only [subdividedEnds,h,dite_eq_left he,Bool.false_eq_true,ite_false]

lemma subdividedEnds_right (e : E G) (he : e ∈ J) :
    subdividedEnds G J (e,true) = (middleVertex G J e he,originalVertex G J (G.ends e).2) := by
  cases hEnds : G.ends e with
  | mk v w =>
    have h : G.ends (e,true).1 = (v,w) := hEnds
    simp only [subdividedEnds,h,dite_eq_left he,ite_true]

lemma subdividedPoint_left (e : E G) :
    subdividedPoint G J u (G.bidirectedArc.symm (e,false)) = u e := by
  unfold subdividedPoint
  rw [Equiv.apply_symm_apply]
  simp

lemma subdividedPoint_right (e : E G) (he : e ∈ J) :
    subdividedPoint G J u (G.bidirectedArc.symm (e,true)) = u e := by
  unfold subdividedPoint
  rw [Equiv.apply_symm_apply]
  simp [he]

lemma subdivided_link_left (e : E G) (he : e ∈ J) {A B : Shore (subdivided G J)}
    (h : (originalVertex G J (G.ends e).1 ∈ A ∧ middleVertex G J e he ∈ B) ∨
      (middleVertex G J e he ∈ A ∧ originalVertex G J (G.ends e).1 ∈ B)) :
    G.bidirectedArc.symm (e,false) ∈ linksBetween (subdivided G J) A B := by
  rw [mem_linksBetween]
  have hEnds : (subdivided G J).ends (G.bidirectedArc.symm (e,false)) =
      (originalVertex G J (G.ends e).1,middleVertex G J e he) := by
    change subdividedEnds G J (G.bidirectedArc (G.bidirectedArc.symm (e,false))) = _
    rw [Equiv.apply_symm_apply]
    exact subdividedEnds_left e he
  rwa [hEnds]

lemma subdivided_link_right (e : E G) (he : e ∈ J) {A B : Shore (subdivided G J)}
    (h : (middleVertex G J e he ∈ A ∧ originalVertex G J (G.ends e).2 ∈ B) ∨
      (originalVertex G J (G.ends e).2 ∈ A ∧ middleVertex G J e he ∈ B)) :
    G.bidirectedArc.symm (e,true) ∈ linksBetween (subdivided G J) A B := by
  rw [mem_linksBetween]
  have hEnds : (subdivided G J).ends (G.bidirectedArc.symm (e,true)) =
      (middleVertex G J e he,originalVertex G J (G.ends e).2) := by
    change subdividedEnds G J (G.bidirectedArc (G.bidirectedArc.symm (e,true))) = _
    rw [Equiv.apply_symm_apply]
    exact subdividedEnds_right e he
  rwa [hEnds]

namespace DeficientSplit

variable {C F : Shore (subdivided G J)} (a : DeficientSplit (subdivided G J) (subdividedPoint G J u) C F)
variable (hu : ∀ e, 0 ≤ u e) (hJ : ∀ e ∈ J, (98 : ℝ)/100 ≤ u e)

include a hu hJ

private lemma too_heavy (e : E G) (he : e ∈ J) (b : Bool)
    (h : G.bidirectedArc.symm (e,b) ∈ linksBetween (subdivided G J) a.left a.right) : False := by
  have hLo := single_le_sum (f := subdividedPoint G J u)
    (s := linksBetween (subdivided G J) a.left a.right) (fun i _ => by
      change 0 ≤ (if (G.bidirectedArc i).1 ∈ J ∨ (G.bidirectedArc i).2 = false then u (G.bidirectedArc i).1 else 0)
      split <;> first | exact hu _ | exact le_rfl) h
  have hW : subdividedPoint G J u (G.bidirectedArc.symm (e,b)) = u e := by
    cases b
    · exact subdividedPoint_left e
    · exact subdividedPoint_right e he
  rw [hW] at hLo
  change u e ≤ crossingMass (subdivided G J) (subdividedPoint G J u) a.left a.right at hLo
  linarith only [hLo,hJ e he,a.thin]

theorem left_has_original
    (survivor : ∀ e, ∀ he : e ∈ J, middleVertex G J e he ∈ C \ F →
      originalVertex G J (G.ends e).1 ∈ C \ F ∨ originalVertex G J (G.ends e).2 ∈ C \ F) :
    (originalPart G J a.left).Nonempty := by
  by_contra hn
  obtain ⟨x,hx⟩ := a.left_nonempty
  have hMiss (v : V G) : originalVertex G J v ∉ a.left := fun hv =>
    hn ⟨v,(mem_originalPart G J a.left v).mpr hv⟩
  rcases expanded_vertex_cases G J x with ⟨v,rfl⟩ | ⟨e,he,rfl⟩
  · exact hMiss v hx
  · have hRight {y : V (subdivided G J)} (hy : y ∈ C \ F) (hy' : y ∉ a.left) : y ∈ a.right := by
      have hm : y ∈ a.left ∪ a.right := a.covers.symm ▸ hy
      exact (mem_union.mp hm).resolve_left hy'
    rcases survivor e he (a.left_subset hx) with h | h
    · exact a.too_heavy hu hJ e he false (subdivided_link_left e he (Or.inr ⟨hx,hRight h (hMiss _)⟩))
    · exact a.too_heavy hu hJ e he true (subdivided_link_right e he (Or.inl ⟨hx,hRight h (hMiss _)⟩))

theorem right_has_original
    (survivor : ∀ e, ∀ he : e ∈ J, middleVertex G J e he ∈ C \ F →
      originalVertex G J (G.ends e).1 ∈ C \ F ∨ originalVertex G J (G.ends e).2 ∈ C \ F) :
    (originalPart G J a.right).Nonempty :=
  a.swap.left_has_original hu hJ survivor

private lemma bypass_excludes_subdivision_forward (e : E G) (he : e ∈ J)
    (hMiddle : middleVertex G J e he ∈ C \ F)
    (hL : (G.ends e).1 ∈ originalPart G J a.left) (hR : (G.ends e).2 ∈ originalPart G J a.right) : False := by
  have hm : middleVertex G J e he ∈ a.left ∪ a.right := a.covers.symm ▸ hMiddle
  rcases mem_union.mp hm with h | h
  · exact a.too_heavy hu hJ e he true (subdivided_link_right e he (Or.inl ⟨h,(mem_originalPart _ _ _ _).mp hR⟩))
  · exact a.too_heavy hu hJ e he false (subdivided_link_left e he (Or.inl ⟨(mem_originalPart _ _ _ _).mp hL,h⟩))

theorem bypass_excludes_subdivision (e : E G) (he : e ∈ J)
    (hMiddle : middleVertex G J e he ∈ C \ F)
    (hBypass : e ∈ linksBetween G (originalPart G J a.left) (originalPart G J a.right)) : False := by
  rcases mem_linksBetween.mp hBypass with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact a.bypass_excludes_subdivision_forward hu hJ e he hMiddle h₁ h₂
  · exact a.swap.bypass_excludes_subdivision_forward hu hJ e he hMiddle h₂ h₁

end DeficientSplit
end WeightedECSS.Frontier
