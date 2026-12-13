module

public import Solution.Frontier.SegmentRouteSoundness
import Mathlib.Tactic

/-! The selected transition mask pays for every visited stop and every
distinct bypass that was installed along the route. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.SegmentRoutes

variable (a : SegmentRoutes)

private lemma sumDistinct_le {E : Type} [DecidableEq E] (l : List E) (w : E → ℚ) (hw : ∀ e, 0 ≤ w e) :
    (∑ e ∈ l.toFinset,w e) ≤ (l.map w).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases h : j ∈ l.toFinset
    · rw [insert_eq_of_mem h]
      exact ih.trans (le_add_of_nonneg_left (hw j))
    · rw [sum_insert h]
      exact add_le_add (le_refl _) ih

private lemma sumJobs_le (U : Finset a.Transition) :
    (∑ j ∈ a.chosenJobs U, a.stepCharge j) ≤ ∑ j ∈ U, a.network.spend j := by
  have hInj : Function.Injective (fun j : a.Job => a.code (.inl j)) :=
    a.code.injective.comp Sum.inl_injective
  let V := (a.chosenJobs U).image (fun j => a.code (.inl j))
  have hV : V ⊆ U := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hj).2
  have hRows : (∑ j ∈ V,a.network.spend j) = ∑ j ∈ a.chosenJobs U,a.stepCharge j := by
    rw [sum_image hInj.injOn]
    apply sum_congr rfl
    intro i _
    change a.rawPrice (a.code.symm (a.code (.inl i))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  rw [← hRows]
  exact sum_le_sum_of_subset_of_nonneg hV fun j _ _ => a.network.nonneg j

private lemma sum_changes (l : List a.Job) :
    (∑ j ∈ l.toFinset, a.increment j.2.1 j.2.2) = 2500 * (a.changes l |>.map a.label).sum
      ∨ ¬ l.Nodup := by
  by_cases hn : l.Nodup
  · apply Or.inl
    rw [List.sum_toFinset _ hn]
    induction l with
    | nil => simp [changes]
    | cons j l ih =>
      have hRest := (List.nodup_cons.mp hn).2
      rw [List.map_cons,List.sum_cons,ih hRest]
      unfold changes
      by_cases h : j.2.1 = j.2.2
      · simp [h,increment]
      · simp [h,increment,mul_add]
  · exact Or.inr hn

theorem selected_charges {U : Finset a.Transition} (hNo : a.fallback ∉ U)
    (hWalk : ∃ l, a.network.Walk U a.source a.sink l ∧ l.toFinset = U)
    (hEnabled : ∀ i ∈ U, a.network.enabled i = true) :
    (∑ i ∈ a.visited U,a.base i) + 2500 * (∑ e ∈ a.installed U,a.label e) ≤
      ∑ i ∈ U,a.network.spend i := by
  obtain ⟨L,hL,hU⟩ := hWalk
  rcases a.decode_walk hL hEnabled hNo with ⟨p,e,hn,h⟩ | ⟨_,e,h⟩
  · exact (a.node_ne_sink _ _ hn.symm).elim
  · let J := L.filterMap a.jobOf
    have hStops := (h.segments a).nodup
    have hN : J.Nodup := hStops.of_map _
    have hJ : J.toFinset = a.chosenJobs U := a.jobs_eq hU
    have hInject : Set.InjOn (Prod.fst : a.Job → a.StopId) (↑(a.chosenJobs U) : Set a.Job) := by
      intro i hi j hj he
      rw [← hJ] at hi hj
      exact List.inj_on_of_nodup_map hStops (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj) he
    have hBase : (∑ i ∈ a.visited U,a.base i) = ∑ i ∈ a.chosenJobs U,a.base i.1 := by
      rw [visited,sum_image hInject]
    have hInstall : (a.changes J).toFinset = a.installed U := a.changes_eq hU
    have hChange := (a.sum_changes J).resolve_right (not_not_intro hN)
    have hBound := a.sumJobs_le U
    simp only [stepCharge,sum_add_distrib] at hBound
    rw [← hBase,← hJ,hChange] at hBound
    rw [← hInstall]
    exact (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
      (sumDistinct_le _ _ a.label_nonneg) (by norm_num))).trans hBound

end WeightedECSS.Frontier.SegmentRoutes
