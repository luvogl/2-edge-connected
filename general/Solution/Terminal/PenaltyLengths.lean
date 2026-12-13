module

public import Solution.Terminal.Indices
import Mathlib.Tactic

/-! A transfer appends at most one label mask's worth of coordinates.
Every replacement keeps at most two physical shores. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

private theorem shifted_length {S v : Shore G} {D : Edges G} {P : Penalty G}
    (h : shifted S v D P) : P.coords.length ≤ G.m ∧ P.cuts.length ≤ 2 := by
  obtain ⟨_,_,_,rfl⟩ := h
  simp only [length_sort,List.length_cons,List.length_nil]
  exact ⟨(card_le_univ _).trans_eq (by simp),by omega⟩

private theorem freshPenalty_length {t : Trace G} {i : ℕ} {C S : Shore G} {P : Penalty G}
    (h : a.freshPenalty t i C S P) : P.coords.length ≤ G.m ∧ P.cuts.length ≤ 2 := by
  unfold freshPenalty at h
  dsimp only at h
  split at h
  · split at h
    · subst P
      exact ⟨(length_sort _).trans_le ((card_le_univ _).trans_eq (by simp)),by simp⟩
    · obtain ⟨v,_,w,_,_,_,_,_,_,_,rfl⟩ := h
      exact ⟨(length_sort _).trans_le ((card_le_univ _).trans_eq (by simp)),by simp⟩
  · obtain ⟨v,_,_,_,_,hp⟩ := h
    exact shifted_length hp

private theorem resetPenalty_length {t : Trace G} {i : ℕ} {S : Shore G} {P : Penalty G}
    (h : a.resetPenalty t i S P) : P.coords.length ≤ G.m ∧ P.cuts.length ≤ 2 := by
  unfold resetPenalty at h
  dsimp only at h
  split at h
  · obtain ⟨j,_,C,_,_,h⟩ := h
    split at h
    · exact shifted_length h
    · split at h
      · obtain ⟨k,_,D,_,v,_,_,_,hq⟩ := h
        exact shifted_length hq
      · exact freshPenalty_length a h
  · subst P
    simp

theorem entryPenalty_lengths {t : Trace G} {i : ℕ} {S : Shore G} {P : Penalty G}
    (h : a.entryPenalty t i S P) :
    P.coords.length ≤ (i+1) * G.m ∧ P.cuts.length ≤ 2 := by
  induction i generalizing P with
  | zero =>
    change P = ⟨[],[]⟩ at h
    subst P
    simp
  | succ i ih =>
    rw [entryPenalty] at h
    have grow : G.m ≤ (i+1+1) * G.m := by
      simpa only [one_mul] using Nat.mul_le_mul_right G.m (show 1 ≤ i+1+1 by omega)
    split at h
    · have hp := resetPenalty_length a h
      exact ⟨hp.1.trans grow,hp.2⟩
    · unfold stepPenalty at h
      dsimp only at h
      obtain ⟨C,hC,hcut,h⟩ := h
      split at h
      · have hp := freshPenalty_length a h
        exact ⟨hp.1.trans grow,hp.2⟩
      · split at h
        · obtain ⟨_,rfl⟩ := h
          simp
        · obtain ⟨v,hv,hcross,h⟩ := h
          split at h
          · have hp := shifted_length h
            exact ⟨hp.1.trans grow,hp.2⟩
          · obtain ⟨Q,hQ,rfl⟩ := h
            obtain ⟨hQ₁,hQ₂⟩ := ih hQ
            simp only [List.length_append,length_sort]
            have hcard : (a.fresh t i C S).card ≤ G.m := (card_le_univ _).trans_eq (by simp)
            refine ⟨?_,hQ₂⟩
            rw [Nat.add_mul]
            omega

theorem terminalPenalty_lengths {t : Trace G} {i : ℕ} {C v : Shore G} {T : Terminal G}
    (hT : a.terminalAt t i C T) (hv : v ∈ T.blocks) :
    (T.penalty v).coords.length ≤ (i+2) * G.m ∧ (T.penalty v).cuts.length ≤ 2 := by
  have hp := hT.2.2.2 v hv
  split at hp
  · rw [hp.2]
    simp only [List.length_nil,length_sort]
    have hn : (G.cut (a.rest i \ T.labels) v).card ≤ G.m := (card_le_univ _).trans_eq (by simp)
    refine ⟨hn.trans ?_,by omega⟩
    simpa only [one_mul] using Nat.mul_le_mul_right G.m (show 1 ≤ i+2 by omega)
  · obtain ⟨_,u,_,_,_,P,hP,_,h⟩ := hp
    obtain ⟨hP₁,hP₂⟩ := a.entryPenalty_lengths hP
    rw [h]
    simp only [List.length_append,length_sort]
    have hcard : (G.cut ((a.reserve i (t.entry i) ∪ a.rest i) \ T.labels) v).card ≤ G.m :=
      (card_le_univ _).trans_eq (by simp)
    refine ⟨?_,hP₂⟩
    rw [show i+2 = i+1+1 by omega,Nat.add_mul]
    omega

end WeightedECSS.Graph.Climb
