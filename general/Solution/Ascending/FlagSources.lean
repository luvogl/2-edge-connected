module

public import Solution.Ascending.ResetHistory
import Solution.Terminal.ReplayChoices
import Solution.Graph.CutSums
import Mathlib.Tactic

/-! A flag in the current entry records a previous saving whose first receiver has not yet been reached. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

theorem flag_source {t : Trace G} {i : ℕ} (h : a.history t i) {v : Shore G} (hv : v ∈ t.flags i) :
    ∃ j < i, ∃ C, a.large j C ∧ C ∈ t.saving j ∧ C ⊆ v ∧
      ∀ k, j < k → k < i → ∀ D, ¬ a.receives C k D := by
  induction i generalizing v with
  | zero => rw [h.2.2.1] at hv; exact (notMem_empty v hv).elim
  | succ i ih =>
    have hp := a.history_prefix h (Nat.le_succ i)
    have hb := h.2.2.2 i (Nat.lt_succ_self _)
    rw [hb.2.2.2.2.2.2.2.1] at hv
    obtain ⟨hV,hCases⟩ := mem_filter.mp hv
    rcases hCases with hSave | ⟨u,hu,hFlag,hNo⟩
    · exact ⟨i,Nat.lt_succ_self _,v,(hb.2.2.2.1 v hSave).1,hSave,Subset.rfl,fun _ hj hk => (by omega : False).elim⟩
    · obtain ⟨j,hj,C,hC,hSave,hCu,hNoPast⟩ := ih hp hFlag
      refine ⟨j,hj.trans (Nat.lt_succ_self _),C,hC,hSave,hCu.trans (mem_filter.mp hu).2,?_⟩
      intro k hjk hki D hD
      by_cases hk : k < i
      · exact hNoPast k hjk hk D hD
      · have hk' : k = i := by omega
        subst k
        obtain ⟨hD,w,hw,hCw,he⟩ := hD
        obtain ⟨z,hz⟩ := G.components_nonempty _ hC.1
        have hu' := hCu hz
        have hw' := hCw hz
        have heq : u = w := a.part_eq_of_common_vertex (mem_filter.mp hu).1 (mem_filter.mp hw).1 hu' hw'
        have hDeq : D = v := a.part_eq_of_common_vertex hD.1 hV ((mem_filter.mp hw).2 hw') ((mem_filter.mp hu).2 hu')
        exact hNo.elim (fun h => h (hDeq ▸ hD)) (fun h => h (heq.symm ▸ he))

theorem permitted_from_plan {t : Trace G} {i : ℕ} (hPlan : a.plan t) (h : a.history t i) (hi : i < a.p.count) :
    a.permitted i (t.flags i) (t.saving i) := by
  intro C hC
  have hL := hPlan.2.1 i hi C hC
  refine ⟨hL,?_⟩
  intro v hv hE hvF
  obtain ⟨j,hj,D,hD,hDs,hSub,hNo⟩ := a.flag_source h hvF
  have hReceive : a.firstReceiver j D i C := ⟨hj,⟨hL,v,hv,hSub,hE⟩,hNo⟩
  exact (hPlan.2.2.1 j (hj.trans hi) D hD i hi C hReceive).mp hDs hC

end WeightedECSS.Graph.Climb
