module

public import Solution.Terminal.ReplayActions
import Solution.Graph.ComponentRefinement
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-! Scan backward for the latest deferred crossing and forward for its first receiver. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

theorem findFin_eq {n : ℕ} (p : Fin n → Bool) (x : Fin n) :
    (List.finRange n).find? p = some x ↔ p x = true ∧ ∀ y < x, ¬ p y = true := by
  rw [← List.ofFn_id]
  exact List.find?_ofFn_eq_some_of_injective Function.injective_id

namespace Graph.Climb

variable {G : Graph} (a : Climb G)

@[expose] def deferredAt (t : Trace G) (i j : ℕ) (S : Shore G) (f : E G) : Prop :=
  (G.cut (a.external j (a.crossingParent j f) \ t.entry i) S).Nonempty

@[expose] def receivesAt (j k : ℕ) (f : E G) : Prop :=
  j < k ∧ a.large k (a.crossingParent k f) ∧ a.eligibleChild k (a.splitChild k f)

@[expose] def stopAt (t : Trace G) (i j : ℕ) (S : Shore G) (f : E G) : Prop :=
  let C := a.crossingParent j f
  C ∈ t.saving j ∧ (a.longLabels j C (t.connectors j C) (a.fresh t j C S)).Nonempty ∧
    ¬ (∃ A ∈ t.flags i, C ⊆ A)

@[expose] def receiverIndex (i j : ℕ) (f : E G) : Option (Fin i) :=
  (List.finRange i).find? (fun k => decide (a.receivesAt j k.val f))

@[expose] def resetReplayAt (t : Trace G) (i j : ℕ) (S : Shore G) (f : E G) : Penalty G :=
  if ¬ a.large j (a.crossingParent j f) then ⟨[],[a.crossingParent j f]⟩
  else if a.stopAt t i j S f then
    match a.receiverIndex i j f with
    | none => ⟨[],[]⟩
    | some k => ⟨[],[a.splitChild k.val f]⟩
  else a.freshReplay t j S f

@[expose] def resetReplay (t : Trace G) (i : ℕ) (S : Shore G) (f : E G) : Penalty G :=
  match (List.finRange i).find? (fun j => decide (a.deferredAt t i j.rev.val S f)) with
  | none => ⟨[],[]⟩
  | some j => a.resetReplayAt t i j.rev.val S f

private theorem rest_mono_from (ha : a.valid) {i j : ℕ} (h : i ≤ j) : a.rest j ⊆ a.rest i := by
  induction j, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k _ ih => exact (a.rest_succ_subset ha k).trans ih

theorem partAt_mono (ha : a.valid) {i j : ℕ} (h : i ≤ j) (v : V G) : a.partAt i v ⊆ a.partAt j v := by
  intro u hu
  apply (G.mem_component_iff _ _ _).mpr
  refine G.joined_mono (sdiff_subset_sdiff_right univ (a.rest_mono_from ha h)) ?_
  exact (G.mem_component_iff _ _ _).mp hu

private theorem receivesAt_receives (ha : a.valid) {j k : ℕ} {f : E G} (h : a.receivesAt j k f) :
    a.receives (a.crossingParent j f) k (a.crossingParent k f) :=
  ⟨h.2.1,a.splitChild k f,mem_filter.mpr ⟨a.partAt_mem _ _,a.partAt_mono ha (Nat.le_succ _) _⟩,
    a.partAt_mono ha (by have := h.1; omega) _,h.2.2⟩

private theorem receives_eq {j k : ℕ} {D : Shore G} {f : E G} (hr : a.receives (a.crossingParent j f) k D)
    {v : Shore G} (hv : v ∈ a.kids k D) (hV : a.crossingParent j f ⊆ v) (he : a.eligibleChild k v) (hk : j < k) :
    a.receivesAt j k f ∧ a.splitChild k f = v := by
  have hu : (G.ends f).1 ∈ a.crossingParent j f := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
  have heq : a.crossingParent k f = D := a.partAt_eq hr.1.1 ((mem_filter.mp hv).2 (hV hu))
  have hv' : a.splitChild k f = v := a.partAt_eq (mem_filter.mp hv).1 (hV hu)
  exact ⟨⟨hk,heq.symm ▸ hr.1,hv'.symm ▸ he⟩,hv'⟩

theorem resetReplay_eq {t : Trace G} {i : ℕ} {S : Shore G} {f : E G} {P : Penalty G} (ha : a.valid)
    (hh : a.history t i) (hR : a.resetRule t i) (hf : G.cut (t.entry i) S = {f})
    (hP : a.resetPenalty t i S P) : a.resetReplay t i S f = P := by
  unfold resetPenalty at hP
  dsimp only at hP
  unfold resetReplay
  split at hP
  · rename_i hD
    obtain ⟨j,hj,C,⟨hC,hCdef⟩,hMax,hP⟩ := hP
    have hs := a.reset_source_crossing hh hR hj hf hC hCdef
    have heq : a.crossingParent j f = C := a.partAt_eq hC (mem_filter.mp hs).2.1
    let k : Fin i := ⟨j,hj⟩
    have hFind : (List.finRange i).find? (fun j => decide (a.deferredAt t i j.rev.val S f)) = some k.rev := by
      refine (findFin_eq _ _).mpr ⟨?_,?_⟩
      · simpa only [k,Fin.rev_rev,decide_eq_true_eq,deferredAt,heq] using hCdef
      · intro w hw h
        have hlt : j < w.rev.val := by
          have hlt' := (Fin.rev_lt_rev (i := k.rev) (j := w)).mpr hw
          simpa only [k,Fin.rev_rev,Fin.lt_def] using hlt'
        have hDefer : a.deferredAt t i w.rev.val S f := of_decide_eq_true h
        exact hMax w.rev.val hlt w.rev.isLt (a.crossingParent w.rev.val f) ⟨a.partAt_mem _ _,hDefer⟩
    rw [hFind]
    change a.resetReplayAt t i k.rev.rev.val S f = P
    rw [Fin.rev_rev]
    change a.resetReplayAt t i j S f = P
    rw [resetReplayAt,heq]
    by_cases hL : a.large j C
    · rw [ite_eq_right (not_not_intro hL)] at hP ⊢
      by_cases hStop : a.stopAt t i j S f
      · rw [ite_eq_left hStop]
        have hStop' : C ∈ t.saving j ∧ (a.longLabels j C (t.connectors j C) (a.fresh t j C S)).Nonempty ∧
            ¬ (∃ A ∈ t.flags i, C ⊆ A) := by simpa only [stopAt,heq] using hStop
        rw [ite_eq_left hStop'] at hP
        obtain ⟨u,hu,D,hr,v,hv,hvC,hvE,hP⟩ := hP
        rw [← heq] at hr hvC
        obtain ⟨hRec,hV⟩ := a.receives_eq hr.2.1 hv hvC hvE hr.1
        let w : Fin i := ⟨u,hu⟩
        have hFirst : (List.finRange i).find? (fun k => decide (a.receivesAt j k.val f)) = some w := by
          refine (findFin_eq _ _).mpr ⟨decide_eq_true hRec,?_⟩
          intro z hz h
          have ht : a.receivesAt j z.val f := of_decide_eq_true h
          exact hr.2.2 z.val ht.1 hz _ (a.receivesAt_receives ha ht)
        rw [receiverIndex,hFirst]
        change (⟨[],[a.splitChild u f]⟩ : Penalty G) = P
        rw [hV]
        simpa [Graph.away] using hP.2.2.2.symm
      · rw [ite_eq_right hStop]
        have hStop' : ¬ (C ∈ t.saving j ∧ (a.longLabels j C (t.connectors j C) (a.fresh t j C S)).Nonempty ∧
            ¬ (∃ A ∈ t.flags i, C ⊆ A)) := by simpa only [stopAt,heq] using hStop
        rw [ite_eq_right hStop'] at hP
        have hSub := (a.replay_bought_subset hh (Nat.succ_le_iff.mpr hj)).trans (a.reset_bought_subset hR)
        have hCut := G.cut_of_subset_of_singleton hSub hf (mem_filter.mp hs).1
        exact a.freshReplay_eq (hh.2.2.2 j hj).2.2.2.2.1 hCut heq.symm hP
    · rw [ite_eq_left hL] at hP ⊢
      simpa [Graph.away] using hP.2.2.2.symm
  · rename_i hD
    have hNone : (List.finRange i).find? (fun j => decide (a.deferredAt t i j.rev.val S f)) = none := by
      apply List.find?_eq_none.mpr
      intro j _ hj
      have hDefer : a.deferredAt t i j.rev.val S f := of_decide_eq_true hj
      exact hD ⟨j.rev.val,j.rev.isLt,a.crossingParent j.rev.val f,a.partAt_mem _ _,hDefer⟩
    rw [hNone]
    exact hP.symm

@[expose] def replay (t : Trace G) (S : Shore G) (f : E G) : ℕ → Penalty G
  | 0 => ⟨[],[]⟩
  | j+1 => if resetAt t (j+1) then a.resetReplay t (j+1) S f else a.stepReplay t j S f (replay t S f j)

theorem replay_eq {t : Trace G} {i : ℕ} {S : Shore G} {f : E G} {P : Penalty G} (ha : a.valid)
    (hh : a.history t i) (hR : a.resetRule t i) (hf : G.cut (t.entry i) S = {f})
    (hP : a.entryPenalty t i S P) : a.replay t S f i = P := by
  induction i generalizing P with
  | zero => exact hP.symm
  | succ j ih =>
    rw [entryPenalty] at hP
    rw [replay]
    by_cases hr : resetAt t (j+1)
    · rw [ite_eq_left hr] at hP ⊢
      exact a.resetReplay_eq ha hh hR hf hP
    · rw [ite_eq_right hr] at hP ⊢
      have he : t.entry (j+1) = t.bought (j+1) := by unfold resetRule at hR; rwa [ite_eq_right hr] at hR
      rw [he] at hf
      have hB := hh.2.2.2 j (Nat.lt_succ_self _)
      have hPast : a.history t j := ⟨hh.1,hh.2.1,hh.2.2.1,fun k hk => hh.2.2.2 k (hk.trans (Nat.lt_succ_self _))⟩
      exact a.stepReplay_eq hB.2.2.2.2.1 hf (fun hcut Q hQ => ih hPast hB.1 hcut hQ) hP

end Graph.Climb
end WeightedECSS
