module

public import Solution.Terminal.GadgetCutCases
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! Translate a uniform odd gadget shore back to the terminal row index. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable {G : Graph} (T : Terminal G)

@[expose] def gadgetRowBlocks (S : Finset (TerminalGadgetVertex T)) : Finset (Shore G) :=
  (uniformSlotShore T S).map ⟨Subtype.val,Subtype.val_injective⟩

@[expose] def gadgetRowLabels (S : Finset (TerminalGadgetVertex T)) : Edges G :=
  (splitPrivateMask T S).map ⟨Subtype.val,Subtype.val_injective⟩

theorem gadgetRowBlocks_subset (S : Finset (TerminalGadgetVertex T)) : gadgetRowBlocks T S ⊆ T.blocks := by
  intro v hv
  obtain ⟨b,_,rfl⟩ := mem_map.mp hv
  exact b.property

theorem gadgetRowLabels_subset (S : Finset (TerminalGadgetVertex T)) : gadgetRowLabels T S ⊆ T.labels := by
  intro e he
  obtain ⟨f,_,rfl⟩ := mem_map.mp he
  exact f.property

theorem gadget_row_vertex_mem (hT : G.terminalOK T) (S : Finset (TerminalGadgetVertex T))
    (e : TerminalLabel T) (b : Bool) :
    G.terminalEndpoint T e b ∈ (gadgetRowBlocks T S).biUnion id ↔
      G.terminalPort T hT e b ∈ uniformSlotShore T S := by
  simp only [gadgetRowBlocks,mem_biUnion,mem_map,Function.Embedding.coeFn_mk,id_eq]
  constructor
  · rintro ⟨v,⟨a,ha,rfl⟩,hv⟩
    rwa [(terminal_port_eq T hT e b a).mpr hv]
  · intro h
    exact ⟨_,⟨_,h,rfl⟩,terminal_port_mem T hT e b⟩

theorem gadget_row_label_cuts (hT : G.terminalOK T) (S : Finset (TerminalGadgetVertex T))
    (e : TerminalLabel T) :
    (e : E G) ∈ G.cut T.labels ((gadgetRowBlocks T S).biUnion id) ↔
      ¬ (G.terminalPort T hT e false ∈ uniformSlotShore T S ↔
        G.terminalPort T hT e true ∈ uniformSlotShore T S) := by
  have hl := gadget_row_vertex_mem T hT S e false
  have hr := gadget_row_vertex_mem T hT S e true
  simp only [terminalEndpoint,Bool.false_eq_true,ite_false,ite_true] at hl hr
  simp only [G.mem_cut_iff,e.property,true_and,hl,hr]

theorem gadget_row_split_mem (S : Finset (TerminalGadgetVertex T)) (e : TerminalLabel T) :
    (e : E G) ∈ gadgetRowLabels T S ↔ ¬ (Sum.inr (e,false) ∈ S ↔ Sum.inr (e,true) ∈ S) := by
  simp [gadgetRowLabels,splitPrivateMask,Subtype.ext_iff]

theorem gadget_row_parity (S : Finset (TerminalGadgetVertex T))
    (hUniform : ∀ v : TerminalBlock T, ¬ ((∃ i : Fin (T.demand v), Sum.inl ⟨v,i⟩ ∈ S) ∧
        (∃ i : Fin (T.demand v), Sum.inl ⟨v,i⟩ ∉ S))) (hOdd : Odd S.card) :
    Odd ((∑ v ∈ gadgetRowBlocks T S, T.demand v) + (gadgetRowLabels T S).card) := by
  let both := (univ : Finset (TerminalLabel T)).filter fun e => Sum.inr (e,false) ∈ S ∧ Sum.inr (e,true) ∈ S
  have hCard : S.card = (∑ z : TerminalGadgetVertex T, if z ∈ S then 1 else 0 : ℕ) := by
    rw [← sum_filter]
    simp
  rw [Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_prod_type] at hCard
  have hSlots (v : TerminalBlock T) :
      (∑ i : Fin (T.demand v), if Sum.inl ⟨v,i⟩ ∈ S then 1 else 0 : ℕ) =
        if v ∈ uniformSlotShore T S then T.demand v else 0 := by
    simp_rw [uniform_slot_membership T S hUniform v]
    split <;> simp [*]
  have hPrivate (e : TerminalLabel T) :
      (∑ b : Bool, if Sum.inr (e,b) ∈ S then 1 else 0 : ℕ) =
        (if e ∈ splitPrivateMask T S then 1 else 0) + (if e ∈ both then 2 else 0) := by
    rw [Fintype.sum_bool]
    by_cases h0 : Sum.inr (e,false) ∈ S <;> by_cases h1 : Sum.inr (e,true) ∈ S <;>
      simp [splitPrivateMask,both,h0,h1]
  simp_rw [hSlots,hPrivate] at hCard
  rw [sum_add_distrib,← sum_filter,← sum_filter,← sum_filter] at hCard
  have hs : (∑ v ∈ gadgetRowBlocks T S, T.demand v) =
      ∑ v ∈ uniformSlotShore T S, T.demand v := by simp only [gadgetRowBlocks,sum_map,Function.Embedding.coeFn_mk]
  have hJ : (gadgetRowLabels T S).card = (splitPrivateMask T S).card := card_map _
  simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at hCard
  rw [hs,hJ]
  obtain ⟨k,hk⟩ := hOdd
  refine ⟨k-both.card,?_⟩
  omega

end WeightedECSS.Graph
