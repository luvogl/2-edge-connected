module

public import Solution.Ascending.LargeFresh
import Solution.Parameters
import Mathlib.Tactic

/-! The numerical contribution of a fresh certificate separates into the
selected long labels and at most two eligible child cuts. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

theorem fresh_cost {t : Trace G} {i : ℕ} {C S : Shore G} (hc : a.large i C) {P : Penalty G}
    (hP : a.freshPenalty t i C S P) (hx : ∀ e, 0 ≤ a.x e) :
    (∀ v ∈ P.cuts, G.proper v) ∧ G.evalPenalty P a.x ≤ 4*(rho : ℝ) +
      G.mass a.x (a.longLabels i C (t.connectors i C) (a.fresh t i C S)) := by
  let long := a.longLabels i C (t.connectors i C) (a.fresh t i C S)
  have hcount : 2 ≤ (a.kids i C).card := (by decide : 2 ≤ 3).trans (a.large_kids_card hc)
  have hreal : (0 : ℝ) ≤ rho := by exact_mod_cast rho_pos.le
  have hbound {v : Shore G} (hv : v ∈ a.kids i C) (hgood : a.eligibleChild i v) :
      G.mass a.x (G.cut univ v) - 2 ≤ 2*(rho : ℝ) := by
    rw [G.mass_cut_eq_halfSlack a.x (a.kid_proper i C hcount v hv).2]
    linarith only [hgood.1]
  unfold freshPenalty at hP
  dsimp only at hP
  split at hP
  · split at hP
    · subst P
      refine ⟨by simp,?_⟩
      rw [evalPenalty_sorted]
      simp only [List.map_nil,List.sum_nil,add_zero]
      linarith only [hreal]
    · obtain ⟨v,hv,w,hw,_,_,hvgood,hwgood,_,_,rfl⟩ := hP
      constructor
      · intro U hU
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hU
        rcases hU with (rfl | rfl)
        · exact a.kid_proper i C hcount _ hv
        · exact a.kid_proper i C hcount _ hw
      · rw [evalPenalty_sorted]
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
        linarith only [hbound hv hvgood,hbound hw hwgood]
  · obtain ⟨v,hv,hgood,_,_,hproper,_,_,rfl⟩ := hP
    refine ⟨fun U hU => (List.mem_singleton.mp hU).symm ▸ hproper,?_⟩
    rw [evalPenalty_sorted]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    have hm : G.mass a.x (G.away long v) ≤ G.mass a.x long :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun e _ _ => hx e)
    change G.mass a.x (G.away long v) + (G.mass a.x (G.cut univ v) - 2) ≤ 4*(rho : ℝ) + G.mass a.x long
    linarith only [hm,hbound hv hgood,hreal]

end WeightedECSS.Graph.Climb
