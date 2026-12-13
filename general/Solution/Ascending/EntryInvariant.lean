module

public import Solution.Ascending.FlagSources
public import Solution.Ascending.ResetCertificates
import Solution.Ascending.LargeCertificates
import Solution.Ascending.SmallCertificates
import Solution.Ascending.ResetHistory
import Solution.Relaxation.IntegralPoints
import Solution.Graph.CutSums
import Solution.Parameters
import Mathlib.Tactic

/-! Reestablish the entry invariant from the finite purchase history and the current reset. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

private theorem age_of_no_reset {t : Trace G} (hr : t.residue < periodB) {j : ℕ} (h : ¬ resetAt t (j+1)) :
    age t (j+1) = age t j + 1 := by
  by_cases hj : j+1 < t.residue
  · simp [age,hj,show j < t.residue by omega]
  · have hJ : t.residue ≤ j := by
      by_contra hn
      have he : j+1 = t.residue := by omega
      exact h (by simp only [resetAt,he,Nat.mod_eq_of_lt hr])
    rw [age,age,ite_eq_right hj,ite_eq_right (not_lt_of_ge hJ)]
    have he : j+1-t.residue = (j-t.residue)+1 := by omega
    have hb : 1 < periodB := by norm_num [periodB]
    have hRel : (j+1-t.residue) % periodB = ((j-t.residue)%periodB+1)%periodB := by
      rw [he,Nat.add_mod (j-t.residue) 1 periodB,Nat.mod_eq_of_lt hb]
    have hNon : (j+1-t.residue)%periodB ≠ 0 := by
      intro hz
      apply h
      unfold resetAt
      have hsum : (j+1-t.residue)+t.residue = j+1 := Nat.sub_add_cancel (by omega)
      rw [← hsum,Nat.add_mod,hz,Nat.mod_eq_of_lt hr,zero_add,Nat.mod_eq_of_lt hr]
    have hf := Nat.mod_lt (j-t.residue) (by omega : 0 < periodB)
    have hLat : (j-t.residue)%periodB+1 < periodB := by
      by_contra hLe
      have hh : (j-t.residue)%periodB+1 = periodB := by omega
      rw [hRel,hh,Nat.mod_self] at hNon
      exact hNon rfl
    rw [hRel,Nat.mod_eq_of_lt hLat]

private theorem initial_cert {t : Trace G} (ha : a.valid) (h : a.history t 0) (hr : a.resetRule t 0) :
    a.invariant 0 (t.entry 0) (age t 0) (t.flags 0) (a.entryPenalty t 0) := by
  intro C hC S hex _
  obtain ⟨f,_,hF⟩ := hex
  let P : Penalty G := ⟨[],[]⟩
  have he : t.entry 0 = G.free := (a.entry_zero hr).trans h.2.1
  have hRest : a.rest 0 = (univ : Edges G) \ G.free := by
    have he := a.rest_zero_of_valid ha
    ext e
    have hh := congrArg (fun S : Edges G => e ∈ S) he
    simp only [mem_sdiff,mem_univ,true_and] at hh ⊢
    tauto
  have hReserve : a.reserve 0 (t.entry 0) = ∅ := by simp [reserve]
  have hFCut : G.cut G.free S = {f} := he ▸ hF
  have hf := (G.mem_cut_iff _ _ _).mp (hFCut ▸ mem_singleton_self f)
  have hProper : G.proper S := by
    obtain ⟨_,hs⟩ := hf
    by_cases hu : (G.ends f).1 ∈ S
    · have hV : (G.ends f).2 ∉ S := fun h => hs (iff_of_true hu h)
      exact ⟨⟨_,hu⟩,fun h => hV (h.symm ▸ mem_univ _)⟩
    · have hV : (G.ends f).2 ∈ S := by by_contra hV; exact hs (iff_of_false hu hV)
      exact ⟨⟨_,hV⟩,fun h => hu (h.symm ▸ mem_univ _)⟩
  have hHold (y : Point G) (hy : G.boxed y) :
      1 ≤ G.mass y (G.cut (a.reserve 0 (t.entry 0) ∪ a.rest 0) S) + G.evalPenalty P y := by
    have h := hy.2 S hProper
    have hle := (hy.1 f).2
    have hAll : (univ : Edges G) = G.free ∪ (univ \ G.free) := by ext e; simp
    nth_rw 1 [hAll] at h
    rw [G.cut_union] at h
    have hDis : Disjoint (G.cut G.free S) (G.cut (univ \ G.free) S) :=
      disjoint_left.mpr (fun f ha hb =>
        (mem_sdiff.mp ((G.mem_cut_iff _ _ _).mp hb).1).2 ((G.mem_cut_iff _ _ _).mp ha).1)
    rw [show G.mass y (G.cut G.free S ∪ G.cut (univ \ G.free) S) =
        G.mass y (G.cut G.free S) + G.mass y (G.cut (univ \ G.free) S) from sum_union hDis,hFCut] at h
    simp only [hReserve,hRest,empty_union,evalPenalty,P,List.map_nil,List.sum_nil,add_zero] at *
    have ha : G.mass y {f} = y f := sum_singleton _ _
    linarith only [h,hle,ha]
  refine ⟨P,rfl,?_,?_,hHold a.x ha.1.2.2.2.1.1,?_⟩
  · simp [P]
  · have hh := rho_le_penalty (age t 0) (C ∈ t.flags 0)
    simp only [P,evalPenalty,List.map_nil,List.sum_nil,add_zero]
    linarith only [hh]
  · intro O hO
    exact ⟨hHold (G.incidence O) (G.ordinary_incidence hO).1,0,by simp [P,evalPenalty]⟩

theorem entry_invariant_from_reset {t : Trace G} {i : ℕ} (ha : a.valid) (hi : i < a.p.count)
    (h : a.history t i) (hr : a.resetRule t i) :
    a.invariant i (t.entry i) (age t i) (t.flags i) (a.entryPenalty t i) := by
  by_cases hR : resetAt t i
  · have hinv := WeightedECSS.reset_certificates G a ha t i hi h hR hr
    intro C hC S hExp hc
    obtain ⟨P,hP,hC⟩ := hinv C hC S hExp hc
    refine ⟨P,hP,hC.1,?_,hC.2.2⟩
    have hBase : (1 : ℝ) ≤ 1 + 4*(largeL : ℝ) := le_add_of_nonneg_right (by positivity)
    have he : penaltyBound 0 (C ∈ t.flags i) ≤ penaltyBound (age t i) (C ∈ t.flags i) := by
      unfold penaltyBound
      apply mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hBase (Nat.zero_le _))
      exact add_nonneg (mul_nonneg (by norm_num) (Rat.cast_nonneg.mpr rho_pos.le)) (by
        split <;> first | exact Rat.cast_nonneg.mpr tinyT_pos.le | exact le_rfl)
    exact hC.2.1.trans (sub_le_sub_right he _)
  · cases i with
    | zero => exact a.initial_cert ha h hr
    | succ i =>
      have he : t.entry (i+1) = t.bought (i+1) := by unfold resetRule at hr; rwa [ite_eq_right hR] at hr
      rw [he,age_of_no_reset h.1 hR]
      obtain ⟨hp0,hp,hinv,_,hs⟩ := h.2.2.2 i (Nat.lt_succ_self _)
      intro C hC S hExp hc
      have hPost : a.invariantAt (i+1) (t.bought (i+1)) C (age t i+1) (C ∈ t.flags (i+1)) (a.postPenalty t i) := by
        by_cases hL : a.large i C
        · exact (Climb.large_step_certificates G a t i ha (Nat.lt_succ_self i |>.trans hi)
            (a.history_prefix h (Nat.le_succ i)) hp0 hp hinv hs C hL).1
        · exact Climb.small_step_certificates G a t i ha h.1 hp hinv hs C hC (le_of_not_gt (fun hn => hL ⟨hC,hn⟩))
      obtain ⟨P,hOrig,hCert⟩ := hPost S hExp hc
      refine ⟨P,?_,hCert⟩
      rw [entryPenalty,ite_eq_right hR]
      exact hOrig

theorem ready_after_reset {t : Trace G} {i : ℕ} (ha : a.valid) (hPlan : a.plan t) (hi : i < a.p.count)
    (h : a.history t i) (hr : a.resetRule t i) : a.ready t i :=
  ⟨ha,hPlan,hi,h,hr,a.history_entry_prefixOK ha h hr,a.entry_invariant_from_reset ha hi h hr,a.permitted_from_plan hPlan h hi⟩

end WeightedECSS.Graph.Climb
