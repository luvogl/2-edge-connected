module

public import Solution.Frontier.ExpandedFrontier
import Mathlib.Tactic

/-! Assign half the total fractional crossing charge to each of the two
physical stops incident to an intermember label. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

variable (q : QuotientData)

lemma cut_members_of_label (e : E q.G) (he : e ∈ q.G.internal univ q.C) :
    q.members.filter (fun F => e ∈ q.G.cut univ F) =
      if e ∈ q.inter then {q.member (q.route (q.G.ends e).1),q.member (q.route (q.G.ends e).2)} else ∅ := by
  let j := q.route (q.G.ends e).1
  let k := q.route (q.G.ends e).2
  have hEnds := (mem_filter.mp he).2
  have hJ := q.route_mem _ hEnds.1
  have hK := q.route_mem _ hEnds.2
  have hOwner {F : Shore q.G} (hF : F ∈ q.members) (v : V q.G) (hv : v ∈ q.C) :
      v ∈ F ↔ F = q.member (q.route v) := by
    refine ⟨?_,fun h => h.symm ▸ q.route_mem v hv⟩
    intro h
    by_contra hn
    exact disjoint_left.mp (q.part.disjoint F hF _ (q.member_mem _) hn) h (q.route_mem v hv)
  by_cases hI : e ∈ q.inter
  · have hNe := (inter_iff_route_ne q e).mp hI |>.2
    have hMemNe : q.member j ≠ q.member k := q.member_injective.ne hNe
    rw [ite_eq_left hI]
    ext F
    simp only [mem_filter,Graph.mem_cut_iff,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hF,hCut⟩
      by_cases hj : F = q.member j
      · exact Or.inl hj
      · have hk := (hOwner hF _ hEnds.1).not.mpr hj
        have hK' : (q.G.ends e).2 ∈ F := by
          by_contra hn
          exact hCut (iff_of_false hk hn)
        exact Or.inr ((hOwner hF _ hEnds.2).mp hK')
    · intro h
      rcases h with rfl | rfl
      · exact ⟨q.member_mem _,fun h => hMemNe ((hOwner (q.member_mem _) _ hEnds.2).mp (h.mp hJ))⟩
      · exact ⟨q.member_mem _,fun h => hMemNe.symm ((hOwner (q.member_mem _) _ hEnds.1).mp (h.mpr hK))⟩
  · rw [ite_eq_right hI]
    apply eq_empty_iff_forall_notMem.mpr
    intro F hF
    exact hI (mem_filter.mpr ⟨he,F,(mem_filter.mp hF).1,(mem_filter.mp hF).2⟩)

theorem sum_boundaries (w : E q.G → ℚ) :
    (∑ F ∈ q.members, ∑ e ∈ q.G.cut (q.G.internal univ q.C) F, w e) =
      2 * ∑ e ∈ q.inter,w e := by
  let B := q.G.internal univ q.C
  have hCut (F : Shore q.G) : q.G.cut B F = B.filter (fun e => e ∈ q.G.cut univ F) := by
    ext e
    simp only [mem_filter,q.G.mem_cut_iff,mem_univ,true_and]
  change (∑ F ∈ q.members, ∑ e ∈ q.G.cut B F, w e) = _
  simp_rw [hCut,sum_filter]
  rw [sum_comm]
  have hOuter : q.inter = B.filter (fun e => e ∈ q.inter) := by
    ext e
    simp only [mem_filter]
    exact ⟨fun h => ⟨(mem_filter.mp h).1,h⟩,And.right⟩
  conv_rhs => rw [hOuter,sum_filter,mul_sum]
  apply sum_congr rfl
  intro e he
  rw [← sum_filter,cut_members_of_label q e he]
  by_cases h : e ∈ q.inter
  · have hNe := (inter_iff_route_ne q e).mp h |>.2
    rw [ite_eq_left h,ite_eq_left h,sum_pair (q.member_injective.ne hNe),two_mul]
  · simp [h]

end WeightedECSS.Frontier
