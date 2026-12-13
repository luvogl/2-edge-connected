module

public import Solution.Ascending.ResetSmall
public import Solution.Ascending.FreshCost
public import Solution.Ascending.FlagReplay
import Solution.Ascending.EligibleShift
import Solution.Terminal.ResetRows
import Solution.Terminal.WireBounds
import Solution.Parameters
import Mathlib.Tactic

/-! Rebuild a surviving cut at its latest deferred crossing. A flag that
stopped uses the eligible shift at the merger that received it. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph Graph.Climb

/-- After a reset, every surviving exposed shore has a recorded certificate
with the initial penalty budget for its component. -/
theorem reset_certificates (G : Graph) (a : Climb G) (ha : a.valid)
    (t : Trace G) (i : ℕ) (hi : i < a.p.count) (h : a.history t i)
    (hr : Climb.resetAt t i) (hp : a.resetRule t i) :
    a.invariant i (t.entry i) 0 (t.flags i) (a.entryPenalty t i) := by
  intro U hU S hExp hCross
  obtain ⟨f,hfe,hcut⟩ := hExp
  have hfU : f ∈ G.internal (t.entry i) U := by
    obtain ⟨e,he⟩ := hCross
    have he' := G.cut_mono (filter_subset _ _) S he
    exact (mem_singleton.mp (hcut ▸ he')) ▸ ((G.mem_cut_iff _ _ _).mp he).1
  let deferred (j : ℕ) (C : Shore G) := C ∈ a.parts (j+1) ∧ (G.cut (a.external j C \ t.entry i) S).Nonempty
  let err : ℝ := if U ∈ t.flags i then (tinyT : ℝ) else 0
  have hpre := a.history_entry_prefixOK ha h hp
  have hn : (0 : ℝ) ≤ rho := by exact_mod_cast rho_pos.le
  have ht : (0 : ℝ) ≤ tinyT := by exact_mod_cast tinyT_pos.le
  have he : 0 ≤ err := by unfold err; split <;> positivity
  have hdone {P : Penalty G} (hP : a.resetPenalty t i S P)
      (hcutP : ∀ v ∈ P.cuts, G.proper v) (hle : G.evalPenalty P a.x ≤ 4*(rho : ℝ)+err)
      (hzero : i = 0 → P = ⟨[],[]⟩) :
      ∃ Q, a.entryPenalty t i S Q ∧ a.cert i (t.entry i) S (penaltyBound 0 (U ∈ t.flags i) - rho) Q := by
    refine ⟨P,?_,Climb.cert_of_generated G ha hcutP ?_ (a.reset_generated ha h hp hpre hcut hP)⟩
    · cases i with
      | zero => exact hzero rfl
      | succ i =>
        rw [entryPenalty,ite_eq_left hr]
        exact hP
    · have hbudget : penaltyBound 0 (U ∈ t.flags i) - (rho : ℝ) = 4*(rho : ℝ)+err := by
        by_cases hflag : U ∈ t.flags i
        · simp only [penaltyBound,pow_zero,one_mul,err,ite_eq_left hflag]
          ring
        · simp only [penaltyBound,pow_zero,one_mul,err,ite_eq_right hflag,add_zero]
          ring
      rwa [hbudget]
  have hshift_bound {v : Shore G} (hv : G.proper v) (hslack : G.halfSlack a.x v ≤ rho) :
      G.evalPenalty ⟨[],[v]⟩ a.x ≤ 4*(rho : ℝ)+err := by
    simp only [evalPenalty,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,zero_add,add_zero]
    rw [G.mass_cut_eq_halfSlack a.x hv.2]
    linarith only [hslack,hn,he]
  by_cases hd : ∃ j < i, ∃ C, deferred j C
  · let J := (range i).filter (fun j => ∃ C, deferred j C)
    have hJ : J.Nonempty := by
      obtain ⟨j,hji,C,hC⟩ := hd
      exact ⟨j,mem_filter.mpr ⟨mem_range.mpr hji,⟨C,hC⟩⟩⟩
    let j := J.max' hJ
    have hjJ : j ∈ J := max'_mem _ _
    have hji := mem_range.mp (mem_filter.mp hjJ).1
    obtain ⟨C,hC,hD⟩ := (mem_filter.mp hjJ).2
    have hlast (k : ℕ) (hjk : j < k) (hki : k < i) (D : Shore G) : ¬ deferred k D := by
      intro hD
      exact (not_lt_of_ge (le_max' J k (mem_filter.mpr ⟨mem_range.mpr hki,⟨D,hD⟩⟩))) hjk
    have hzero {P : Penalty G} (h : i = 0) : P = ⟨[],[]⟩ := by omega
    have hwrap {P : Penalty G} (hP : if ¬ a.large j C then shifted S C ∅ P
        else if C ∈ t.saving j ∧ (a.longLabels j C (t.connectors j C) (a.fresh t j C S)).Nonempty ∧
          ¬ (∃ A ∈ t.flags i, C ⊆ A) then
          ∃ k < i, ∃ D, a.firstReceiver j C k D ∧ ∃ v ∈ a.kids k D,
            C ⊆ v ∧ a.eligibleChild k v ∧ shifted S v ∅ P
        else a.freshPenalty t j C S P) : a.resetPenalty t i S P := by
      unfold resetPenalty
      dsimp only
      split
      · exact ⟨j,hji,C,⟨hC,hD⟩,hlast,hP⟩
      · rename_i hnot
        exact (hnot hd).elim
    by_cases hc : a.large j C
    · have hlarge : ¬ ¬ a.large j C := fun h => h hc
      let long := a.longLabels j C (t.connectors j C) (a.fresh t j C S)
      by_cases hstop : C ∈ t.saving j ∧ long.Nonempty ∧ ¬ (∃ A ∈ t.flags i, C ⊆ A)
      · obtain ⟨k,hki,D,hReceiver⟩ := a.flag_first_receiver ha h hji hC hstop.1 hstop.2.2
        obtain ⟨hDbig,v,hv,hCv,hgood⟩ := hReceiver.2.1
        have hjk : j+1 ≤ k := hReceiver.1
        have hk := h.2.2.2 k hki
        have hs := hk.2.2.2.2
        have hK := (a.replay_bought_subset (a.history_prefix h hki.le) hjk).trans (a.reset_bought_subset hk.1)
        have hf := a.deferred_source_has_crossing h hp hji hC hD hcut
        obtain ⟨hfB,hfL,hfR⟩ := mem_filter.mp hf
        have hfV : f ∈ G.internal (t.entry k) v := mem_filter.mpr ⟨hK hfB,hCv hfL,hCv hfR⟩
        have hfK : f ∈ t.bought (k+1) := hs.1 (hK hfB)
        obtain ⟨hfe',hcut'⟩ := a.replay_earlier_exposed ha h hp (Nat.succ_le_iff.mpr hki) hfe hcut hfK
        have hF : a.fresh t k D S = ∅ := by
          rw [a.fresh_survives h hp hki hcut hfK]
          by_contra hn
          exact hlast k hReceiver.1 hki D ⟨hDbig.1,nonempty_iff_ne_empty.mpr hn⟩
        obtain ⟨hl,hu⟩ := a.eligible_shift_shores ha (hki.trans hi) h.1 hk.2.1 hk.2.2.1
          hs hDbig hv hgood hcut' hfe' hfV hF
        have hproper := a.kid_proper k D ((by decide : 2 ≤ 3).trans (a.large_kids_card hDbig)) v hv
        let P : Penalty G := ⟨[],[v]⟩
        have hP : a.resetPenalty t i S P := by
          apply hwrap
          rw [ite_eq_right hlarge,ite_eq_left hstop]
          exact ⟨k,hki,D,hReceiver,v,hv,hCv,hgood,hproper,hl,hu,by simp [P,away]⟩
        exact hdone hP (fun w hw => (List.mem_singleton.mp hw).symm ▸ hproper) (hshift_bound hproper hgood.1) hzero
      · have hj := h.2.2.2 j hji
        have hf := a.deferred_source_has_crossing h hp hji hC hD hcut
        have hfB := (mem_filter.mp hf).1
        obtain ⟨hfe',hcut'⟩ := a.replay_earlier_exposed ha h hp (Nat.succ_le_iff.mpr hji) hfe hcut hfB
        have hF : (a.fresh t j C S).Nonempty := (a.fresh_survives h hp hji hcut hfB).symm ▸ hD
        obtain ⟨P,hP,hcert⟩ := a.large_fresh ha hj.2.1 hj.2.2.2.2 hc ⟨f,hfe',hcut'⟩ hF
        have hP' : a.resetPenalty t i S P := by
          apply hwrap
          rw [ite_eq_right hlarge,ite_eq_right hstop]
          exact hP
        apply hdone hP' hcert.1 _ hzero
        by_cases hsave : C ∈ t.saving j
        · by_cases hlong : long.Nonempty
          · have hcover : ∃ A ∈ t.flags i, C ⊆ A := by
              by_contra hn
              exact hstop ⟨hsave,hlong,hn⟩
            obtain ⟨V,hV,hCV⟩ := hcover
            have hv := a.history_flags_subset h (le_refl i) hV
            have hUV : U = V := by
              by_contra hn
              exact disjoint_left.mp (G.components_disjoint _ U hU V hv hn)
                (mem_filter.mp hfU).2.1 (hCV (mem_filter.mp hf).2.1)
            have hUflag : U ∈ t.flags i := hUV.symm ▸ hV
            have hb := hcert.2.1
            unfold err
            simpa only [ite_eq_left hsave,ite_eq_left hUflag] using hb
          · have hb := (a.fresh_cost hc hP (fun e => (ha.1.2.2.2.1.1.1 e).1)).2
            change _ ≤ 4*(rho : ℝ) + G.mass a.x long at hb
            rw [not_nonempty_iff_eq_empty.mp hlong] at hb
            simp only [mass,sum_empty,add_zero] at hb
            linarith only [hb,he]
        · have hb := hcert.2.1
          rw [ite_eq_right hsave,add_zero] at hb
          linarith only [hb,he]
    · obtain ⟨hproper,hl,hu,hslack⟩ := a.reset_small_shift ha h hp hr hji hC hc hD hcut hfe
      let P : Penalty G := ⟨[],[C]⟩
      have hP : a.resetPenalty t i S P := by
        apply hwrap
        rw [ite_eq_left hc]
        exact ⟨hproper,hl,hu,by simp [P,away]⟩
      exact hdone hP (fun w hw => (List.mem_singleton.mp hw).symm ▸ hproper) (hshift_bound hproper hslack) hzero
  · have hP : a.resetPenalty t i S ⟨[],[]⟩ := by
      unfold resetPenalty
      dsimp only
      split
      · rename_i hex
        exact (hd hex).elim
      · rfl
    apply hdone hP (by simp) _ (fun _ => rfl)
    simp only [evalPenalty,List.map_nil,List.sum_nil,add_zero]
    linarith only [hn,he]

end WeightedECSS
