module

public import Solution.Terminal.ReplayChoices
import Solution.Terminal.ReplayCoverage
import Solution.Ascending.AwayCrossings
import Solution.Graph.Connectivity
import Solution.Graph.ComponentEdges
import Solution.Graph.CutSums
import Mathlib.Tactic

/-! Reset and transfer in a ready history reconstruct a unique penalty for a specified leaf cut. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

theorem reset_source_crossing {t : Trace G} {i j : ℕ} (h : a.history t i) (hReset : a.resetRule t i) (hj : j < i)
    {S C : Shore G} {f : E G} (hf : G.cut (t.entry i) S = {f}) (hC : C ∈ a.parts (j+1))
    (hDefer : (G.cut (a.external j C \ t.entry i) S).Nonempty) : f ∈ G.internal (t.bought (j+1)) C := by
  have hB := (a.replay_bought_subset h (Nat.succ_le_iff.mpr hj)).trans (a.reset_bought_subset hReset)
  have hStep := (h.2.2.2 j hj).2.2.2.2
  obtain ⟨e,he⟩ := hDefer
  obtain ⟨he,hSep⟩ := (G.mem_cut_iff _ _ _).mp he
  have hEnds := (mem_filter.mp (mem_filter.mp (mem_sdiff.mp he).1).1).2
  have hc : C ∈ G.components (t.bought (j+1)) := hStep.2.2.1.2.2.symm ▸ hC
  have hJoin := G.joined_componentEdges_of_mem hc hEnds.1 hEnds.2
  have hCut : (G.cut (G.componentEdges (t.bought (j+1)) C) S).Nonempty := by
    by_contra hn
    exact hSep ((G.joined_iff _ _ _).mp hJoin S (not_nonempty_iff_eq_empty.mp hn))
  obtain ⟨a,ha⟩ := hCut
  have haI := (G.mem_cut_iff _ _ _).mp ha
  have haE := G.mem_componentEdges.mp haI.1
  have hEq : a = f := mem_singleton.mp (hf ▸ (G.mem_cut_iff _ _ _).mpr ⟨hB haE.1,haI.2⟩)
  exact hEq ▸ mem_filter.mpr ⟨haE.1,haE.2,(G.componentEnds hc haE.1).mp haE.2⟩

theorem first_receiver_unique {j k k' : ℕ} {C D D' : Shore G} (hC : C.Nonempty)
    (h : a.firstReceiver j C k D) (h' : a.firstReceiver j C k' D') : k = k' ∧ D = D' := by
  have hk : k = k' := by
    rcases lt_trichotomy k k' with hlt | heq | hgt
    · exact (h'.2.2 k h.1 hlt D h.2.1).elim
    · exact heq
    · exact (h.2.2 k' h'.1 hgt D' h'.2.1).elim
  subst k'
  obtain ⟨u,hu⟩ := hC
  obtain ⟨v,hv,hvC,_⟩ := h.2.1.2
  obtain ⟨v',hv',hv'C,_⟩ := h'.2.1.2
  exact ⟨rfl,a.part_eq_of_common_vertex h.2.1.1.1 h'.2.1.1.1 ((mem_filter.mp hv).2 (hvC hu)) ((mem_filter.mp hv').2 (hv'C hu))⟩

theorem resetPenalty_unique {t : Trace G} {i : ℕ} (h : a.history t i) (hReset : a.resetRule t i)
    {S : Shore G} {f : E G} (hf : G.cut (t.entry i) S = {f})
    {P Q : Penalty G} (hP : a.resetPenalty t i S P) (hQ : a.resetPenalty t i S Q) : P = Q := by
  unfold resetPenalty at hP hQ
  dsimp only at hP hQ
  split at hP
  · rename_i hD
    rw [ite_eq_left hD] at hQ
    obtain ⟨j,hji,C,⟨hC,hCdef⟩,hMax,hP⟩ := hP
    obtain ⟨j',hj'i,C',⟨hC',hC'def⟩,hMax',hQ⟩ := hQ
    have hej : j = j' := by
      rcases lt_trichotomy j j' with hlt | heq | hgt
      · exact (hMax j' hlt hj'i C' ⟨hC',hC'def⟩).elim
      · exact heq
      · exact (hMax' j hgt hji C ⟨hC,hCdef⟩).elim
    subst j'
    have hSource := a.reset_source_crossing h hReset hji hf hC hCdef
    have hSource' := a.reset_source_crossing h hReset hji hf hC' hC'def
    obtain rfl := a.part_eq_of_common_vertex hC hC' (mem_filter.mp hSource).2.1 (mem_filter.mp hSource').2.1
    by_cases hBig : a.large j C
    · have hnot : ¬ ¬ a.large j C := fun h => h hBig
      rw [ite_eq_right hnot] at hP hQ
      split at hP
      · rename_i hz
        rw [ite_eq_left hz] at hQ
        obtain ⟨k,_,D,hRec,v,hv,hSource,_,hP⟩ := hP
        obtain ⟨k',_,D',hRec',v',hv',hSource',_,hQ⟩ := hQ
        have hCn := G.components_nonempty _ hC
        obtain ⟨rfl,rfl⟩ := a.first_receiver_unique hCn hRec hRec'
        obtain ⟨u,hu⟩ := hCn
        obtain rfl := a.part_eq_of_common_vertex (mem_filter.mp hv).1 (mem_filter.mp hv').1 (hSource hu) (hSource' hu)
        exact hP.2.2.2.trans hQ.2.2.2.symm
      · rename_i hz
        rw [ite_eq_right hz] at hQ
        have hSub := (a.replay_bought_subset h (Nat.succ_le_iff.mpr hji)).trans (a.reset_bought_subset hReset)
        have hfBuy := G.cut_of_subset_of_singleton hSub hf (mem_filter.mp hSource).1
        exact a.freshPenalty_unique (h.2.2.2 j hji).2.2.2.2.1 hfBuy hP hQ
    · rw [ite_eq_left hBig] at hP hQ
      exact hP.2.2.2.trans hQ.2.2.2.symm
  · rename_i hD
    rw [ite_eq_right hD] at hQ
    exact hP.trans hQ.symm

theorem entryPenalty_unique {t : Trace G} {i : ℕ} (h : a.history t i) (hReset : a.resetRule t i)
    {S : Shore G} {f : E G} (hf : G.cut (t.entry i) S = {f})
    {P Q : Penalty G} (hP : a.entryPenalty t i S P) (hQ : a.entryPenalty t i S Q) : P = Q := by
  induction i generalizing P Q with
  | zero => exact hP.trans hQ.symm
  | succ i ih =>
    rw [entryPenalty] at hP hQ
    by_cases hAt : resetAt t (i+1)
    · rw [ite_eq_left hAt] at hP hQ
      exact a.resetPenalty_unique h hReset hf hP hQ
    · rw [ite_eq_right hAt] at hP hQ
      have hEq : t.entry (i+1) = t.bought (i+1) := by unfold resetRule at hReset; rwa [ite_eq_right hAt] at hReset
      rw [hEq] at hf
      have hB := h.2.2.2 i (Nat.lt_succ_self _)
      have hp : a.history t i := ⟨h.1,h.2.1,h.2.2.1,fun j hj => h.2.2.2 j (hj.trans (Nat.lt_succ_self _))⟩
      exact a.stepPenalty_unique hB.2.2.2.2.1 hf (fun hcut P Q hP hQ => ih hp hB.1 hcut hP hQ) hP hQ

end WeightedECSS.Graph.Climb
