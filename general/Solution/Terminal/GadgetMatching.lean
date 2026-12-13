module

public import Solution.Terminal.SlotGadget
import Solution.Terminal.GadgetMass
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! Decode a gadget matching as a set of distinct physical labels. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable {G : Graph} (T : Terminal G)

@[expose] def gadgetIncident (hT : G.terminalOK T) (H : Finset (TerminalGadgetLabel T hT))
    (v : TerminalGadgetVertex T) : Finset (TerminalGadgetLabel T hT) :=
  H.filter fun i => ¬ ((G.terminalGadgetEnds T hT i).1 = v ↔ (G.terminalGadgetEnds T hT i).2 = v)

@[expose] def TerminalGadgetMatching (hT : G.terminalOK T) (H : Finset (TerminalGadgetLabel T hT)) : Prop :=
  ∀ v, (gadgetIncident T hT H v).card ≤ 1

@[expose] def attachmentUsed (hT : G.terminalOK T) (H : Finset (TerminalGadgetLabel T hT)) (a : TerminalPrivate T) : Prop :=
  ∃ i : Fin (T.demand (G.terminalPort T hT a.1 a.2)), Sum.inr ⟨a,i⟩ ∈ H

@[expose] def gadgetSelected (hT : G.terminalOK T) (H : Finset (TerminalGadgetLabel T hT)) : Finset (TerminalLabel T) :=
  univ.filter fun e => attachmentUsed T hT H (e,false) ∧ attachmentUsed T hT H (e,true)

@[expose] def gadgetProject (hT : G.terminalOK T) (H : Finset (TerminalGadgetLabel T hT)) : Edges G :=
  (gadgetSelected T hT H).map ⟨Subtype.val,Subtype.val_injective⟩

theorem gadget_project_subset (hT : G.terminalOK T) (H : Finset (TerminalGadgetLabel T hT)) :
    gadgetProject T hT H ⊆ T.labels := by
  intro e he
  obtain ⟨a,_,rfl⟩ := mem_map.mp he
  exact a.property

theorem gadget_project_mem (hT : G.terminalOK T) (H : Finset (TerminalGadgetLabel T hT)) (e : TerminalLabel T) :
    (e : E G) ∈ gadgetProject T hT H ↔ attachmentUsed T hT H (e,false) ∧ attachmentUsed T hT H (e,true) := by
  simp [gadgetProject,gadgetSelected,Subtype.ext_iff]

theorem attach_used_unique (hT : G.terminalOK T) (H : Finset (TerminalGadgetLabel T hT))
    (hH : TerminalGadgetMatching T hT H) (a : TerminalPrivate T)
    (i j : Fin (T.demand (G.terminalPort T hT a.1 a.2))) (hi : Sum.inr ⟨a,i⟩ ∈ H) (hj : Sum.inr ⟨a,j⟩ ∈ H) :
    i = j := by
  have hh (k : Fin (T.demand (G.terminalPort T hT a.1 a.2))) (hk : Sum.inr ⟨a,k⟩ ∈ H) :
      Sum.inr ⟨a,k⟩ ∈ gadgetIncident T hT H (Sum.inr a) := by
    rw [gadgetIncident,mem_filter]
    exact ⟨hk,by simp [terminalGadgetEnds]⟩
  have he := (card_le_one.mp (hH (Sum.inr a))) _ (hh i hi) _ (hh j hj)
  simpa only [Sum.inr.injEq,Sigma.mk.injEq,true_and,heq_eq_eq] using he

theorem middle_excludes_attachment (hT : G.terminalOK T) (H : Finset (TerminalGadgetLabel T hT))
    (hH : TerminalGadgetMatching T hT H) (e : TerminalLabel T) (hMid : Sum.inl e ∈ H) (b : Bool) :
    ¬ attachmentUsed T hT H (e,b) := by
  rintro ⟨i,hi⟩
  have hl : Sum.inl e ∈ gadgetIncident T hT H (Sum.inr (e,b)) := by
    rw [gadgetIncident,mem_filter]
    exact ⟨hMid,by cases b <;> simp [terminalGadgetEnds]⟩
  have hr : Sum.inr ⟨(e,b),i⟩ ∈ gadgetIncident T hT H (Sum.inr (e,b)) := by
    rw [gadgetIncident,mem_filter]
    exact ⟨hi,by simp [terminalGadgetEnds]⟩
  exact Sum.inl_ne_inr ((card_le_one.mp (hH (Sum.inr (e,b)))) _ hl _ hr)

private theorem attachments_card (hT : G.terminalOK T) (H : Finset (TerminalGadgetLabel T hT))
    (hH : TerminalGadgetMatching T hT H) (a : TerminalPrivate T) :
    (univ.filter fun i : Fin (T.demand (G.terminalPort T hT a.1 a.2)) => Sum.inr ⟨a,i⟩ ∈ H).card =
      if attachmentUsed T hT H a then 1 else 0 := by
  by_cases hu : attachmentUsed T hT H a
  · obtain ⟨i,hi⟩ := hu
    have he : (univ.filter fun j : Fin (T.demand (G.terminalPort T hT a.1 a.2)) => Sum.inr ⟨a,j⟩ ∈ H) = {i} := by
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨fun hj => attach_used_unique T hT H hH a j i hj hi,fun h => h ▸ hi⟩
    rw [he,card_singleton]
    exact (ite_eq_left ⟨i,hi⟩).symm
  · rw [ite_eq_right hu]
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun i hi => hu ⟨i,(mem_filter.mp hi).2⟩

theorem gadget_project_card (hT : G.terminalOK T) (H : Finset (TerminalGadgetLabel T hT))
    (hH : TerminalGadgetMatching T hT H) : H.card ≤ T.labels.card + (gadgetProject T hT H).card := by
  have hCard : H.card = ∑ j : TerminalGadgetLabel T hT, (if j ∈ H then 1 else 0 : ℕ) := by
    rw [← sum_filter]
    simp
  rw [hCard,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_prod_type,← sum_add_distrib]
  have hOne : T.labels.card = ∑ _ : TerminalLabel T, (1:ℕ) := by simp
  have hSel : (gadgetProject T hT H).card = ∑ e : TerminalLabel T, (if e ∈ gadgetSelected T hT H then 1 else 0 : ℕ) := by
    rw [gadgetProject,card_map,← sum_filter]
    rw [filter_mem_eq_inter,univ_inter]
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
  rw [hOne,hSel,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  rw [Fintype.sum_bool,← sum_filter,← sum_filter]
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,gadgetSelected,mem_filter,mem_univ,true_and]
  rw [attachments_card T hT H hH (e,true),attachments_card T hT H hH (e,false)]
  by_cases he : Sum.inl e ∈ H
  · simp [he,middle_excludes_attachment T hT H hH e he false,middle_excludes_attachment T hT H hH e he true]
  · by_cases hf : attachmentUsed T hT H (e,false) <;> by_cases ht : attachmentUsed T hT H (e,true) <;>
      simp [he,hf,ht]

theorem gadget_project_degree (hT : G.terminalOK T) (H : Finset (TerminalGadgetLabel T hT))
    (hH : TerminalGadgetMatching T hT H) (v : TerminalBlock T) :
    (G.cut (gadgetProject T hT H) v).card ≤ T.demand v := by
  let A := G.cut (gadgetProject T hT H) v
  have hPick (e : A) : ∃ a : TerminalAttachment T hT,
      (a.1.1 : E G) = e ∧ G.terminalPort T hT a.1.1 a.1.2 = v ∧ Sum.inr a ∈ H := by
    have he := (G.mem_cut_iff _ _ _).mp e.property
    let f : TerminalLabel T := ⟨e,gadget_project_subset T hT H he.1⟩
    have hCut : (f : E G) ∈ G.cut T.labels v := (G.mem_cut_iff _ _ _).mpr ⟨f.property,he.2⟩
    have hu := (gadget_project_mem T hT H f).mp he.1
    rcases (port_cuts_iff T hT f v).mp hCut with h | h
    · obtain ⟨i,hi⟩ := hu.1
      exact ⟨⟨(f,false),i⟩,rfl,h,hi⟩
    · obtain ⟨i,hi⟩ := hu.2
      exact ⟨⟨(f,true),i⟩,rfl,h,hi⟩
  choose pick hPhysical hBlock hUsed using hPick
  let slot (e : A) : Fin (T.demand v) := (pick e).2.cast (congrArg (fun z : TerminalBlock T => T.demand z) (hBlock e))
  have hSlot (e : A) : (⟨G.terminalPort T hT (pick e).1.1 (pick e).1.2,(pick e).2⟩ : TerminalSlot T) =
      ⟨v,slot e⟩ := by
    apply Sigma.ext (hBlock e)
    exact (Fin.heq_ext_iff (congrArg (fun z : TerminalBlock T => T.demand z) (hBlock e))).mpr rfl
  have hInc (e : A) : Sum.inr (pick e) ∈ gadgetIncident T hT H (Sum.inl ⟨v,slot e⟩) := by
    rw [gadgetIncident,mem_filter]
    exact ⟨hUsed e,by simp [terminalGadgetEnds,hSlot e]⟩
  have hInjective : Function.Injective slot := by
    intro e f hef
    have hf := hInc f
    rw [← hef] at hf
    have hEq := (card_le_one.mp (hH (Sum.inl ⟨v,slot e⟩))) _ (hInc e) _ hf
    have hEq' := congrArg (fun a : TerminalAttachment T hT => (a.1.1 : E G)) (Sum.inr.inj hEq)
    exact Subtype.ext ((hPhysical e).symm.trans (hEq'.trans (hPhysical f)))
  simpa only [Fintype.card_coe,Fintype.card_fin,A] using Fintype.card_le_of_injective slot hInjective

end WeightedECSS.Graph
