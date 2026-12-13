module

public import Solution.Terminal.SlotGadget
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! Express every gadget cut as the sum of its contributions from the physical labels. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable {G : Graph} (T : Terminal G)

@[expose] def gadgetSideCut (hT : G.terminalOK T) (y : Guide G)
    (S : Finset (TerminalGadgetVertex T)) (a : TerminalPrivate T) : ℚ :=
  ∑ i : Fin (T.demand (G.terminalPort T hT a.1 a.2)),
    if ¬ (Sum.inr a ∈ S ↔ Sum.inl ⟨G.terminalPort T hT a.1 a.2,i⟩ ∈ S)
      then y a.1 / T.demand (G.terminalPort T hT a.1 a.2)
      else 0

@[expose] def gadgetMiddleCut (y : Guide G) (S : Finset (TerminalGadgetVertex T)) (e : TerminalLabel T) : ℚ :=
  if ¬ (Sum.inr (e,false) ∈ S ↔ Sum.inr (e,true) ∈ S) then 1-y e else 0

@[expose] def terminalGadgetCut (hT : G.terminalOK T) (y : Guide G)
    (S : Finset (TerminalGadgetVertex T)) : ℚ :=
  ∑ j : TerminalGadgetLabel T hT,
    if ¬ ((G.terminalGadgetEnds T hT j).1 ∈ S ↔ (G.terminalGadgetEnds T hT j).2 ∈ S)
      then G.terminalGadgetWeight T hT y j else 0

theorem terminal_gadget_cut_sum (hT : G.terminalOK T) (y : Guide G) (S : Finset (TerminalGadgetVertex T)) :
    G.terminalGadgetCut T hT y S =
      ∑ e : TerminalLabel T, (G.gadgetMiddleCut T y S e + G.gadgetSideCut T hT y S (e,false) +
        G.gadgetSideCut T hT y S (e,true)) := by
  rw [terminalGadgetCut,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_prod_type,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  simp only [terminalGadgetEnds,terminalGadgetWeight,Fintype.sum_bool,gadgetSideCut,gadgetMiddleCut]
  ac_rfl

theorem gadget_side_nonneg (hT : G.terminalOK T) (y : Guide G) (hy : ∀ e, 0 ≤ y e)
    (S : Finset (TerminalGadgetVertex T)) (a : TerminalPrivate T) : 0 ≤ G.gadgetSideCut T hT y S a := by
  apply sum_nonneg
  intro i _
  split
  · exact div_nonneg (hy a.1) (Nat.cast_nonneg _)
  · exact le_rfl

theorem gadget_middle_nonneg (y : Guide G) (hy : ∀ e, y e ≤ 1) (S : Finset (TerminalGadgetVertex T))
    (e : TerminalLabel T) : 0 ≤ G.gadgetMiddleCut T y S e := by
  unfold gadgetMiddleCut
  split
  · exact sub_nonneg.mpr (hy e)
  · exact le_rfl

theorem port_cuts_iff (hT : G.terminalOK T) (e : TerminalLabel T) (v : TerminalBlock T) :
    (e : E G) ∈ G.cut T.labels v ↔ G.terminalPort T hT e false = v ∨ G.terminalPort T hT e true = v := by
  simp only [G.mem_cut_iff,e.property,true_and,terminal_port_eq,terminalEndpoint,
    Bool.false_eq_true,ite_false,ite_true]
  have hne := terminal_ports_distinct T hT e
  have hd : ¬ ((G.ends e).1 ∈ (v : Shore G) ∧ (G.ends e).2 ∈ (v : Shore G)) := by
    rintro ⟨h0,h1⟩
    exact hne (((terminal_port_eq T hT e false v).mpr h0).trans ((terminal_port_eq T hT e true v).mpr h1).symm)
  tauto

theorem sum_ports_of_block (hT : G.terminalOK T) (v : TerminalBlock T) (f : E G → ℚ) :
    (∑ a : TerminalPrivate T, if G.terminalPort T hT a.1 a.2 = v then f a.1 else 0) =
      ∑ e ∈ G.cut T.labels v, f e := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have h (e : TerminalLabel T) :
      (if G.terminalPort T hT e true = v then f e else 0) +
        (if G.terminalPort T hT e false = v then f e else 0) =
        if (e : E G) ∈ G.cut T.labels v then f e else 0 := by
    have hc := port_cuts_iff T hT e v
    by_cases h0 : G.terminalPort T hT e false = v <;> by_cases h1 : G.terminalPort T hT e true = v
    · exact (terminal_ports_distinct T hT e (h0.trans h1.symm)).elim
    · simp [hc,h0,h1]
    · simp [hc,h0,h1]
    · simp [hc,h0,h1]
  simp_rw [h]
  have hu : (univ : Finset (TerminalLabel T)) = T.labels.attach := by ext e; simp
  rw [hu,sum_attach _ (fun e => if e ∈ G.cut T.labels v then f e else 0),← sum_filter]
  congr 1
  ext e
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(G.mem_cut_iff _ _ _).mp h |>.1,h⟩⟩

theorem singleton_slot_cut (hT : G.terminalOK T) (y : Guide G) (s : TerminalSlot T) :
    G.terminalGadgetCut T hT y {Sum.inl s} = G.terminalDegree T y s.1 / T.demand s.1 := by
  have hMid (e : TerminalLabel T) : G.gadgetMiddleCut T y {Sum.inl s} e = 0 := by simp [gadgetMiddleCut]
  have hSide (a : TerminalPrivate T) :
      G.gadgetSideCut T hT y {Sum.inl s} a =
        if G.terminalPort T hT a.1 a.2 = s.1 then y a.1 / T.demand s.1 else 0 := by
    rcases s with ⟨v,j⟩
    unfold gadgetSideCut
    simp only [mem_singleton,Sum.inr_ne_inl,false_iff,not_not,Sum.inl.injEq]
    generalize G.terminalPort T hT a.1 a.2 = u
    by_cases he : u = v
    · subst u
      simp only [Sigma.mk.injEq,heq_eq_eq,true_and,ite_true]
      rw [sum_eq_single j]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    · simp only [Sigma.mk.injEq,he,ite_false,false_and,sum_const_zero]
  rw [terminal_gadget_cut_sum]
  simp only [hMid,zero_add,hSide]
  change _ = (∑ e ∈ G.cut T.labels s.1, y e) / T.demand s.1
  rw [sum_div,← sum_ports_of_block T hT s.1 (fun e => y e / T.demand s.1),Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,add_comm]

theorem singleton_private_cut (hT : G.terminalOK T) (y : Guide G) (a : TerminalPrivate T) :
    G.terminalGadgetCut T hT y {Sum.inr a} = 1 := by
  rcases a with ⟨f,b⟩
  have hMid (e : TerminalLabel T) : G.gadgetMiddleCut T y {Sum.inr (f,b)} e = if e = f then 1-y e else 0 := by
    by_cases he : e = f
    · subst e
      cases b <;> simp [gadgetMiddleCut]
    · cases b <;> simp [gadgetMiddleCut,he]
  have hSide (a : TerminalPrivate T) :
      G.gadgetSideCut T hT y {Sum.inr (f,b)} a = if a = (f,b) then y a.1 else 0 := by
    by_cases he : a = (f,b)
    · subst a
      simpa only [gadgetSideCut,terminalGadgetWeight,mem_singleton,Sum.inr.injEq,Sum.inl_ne_inr,true_iff,not_false_eq_true,
        ite_true] using terminal_attachment_weight_sum T hT y (f,b)
    · simp [gadgetSideCut,he]
  rw [terminal_gadget_cut_sum,sum_eq_single f]
  · simp only [hMid,hSide,ite_true,Prod.mk.injEq,true_and]
    cases b <;> simp
  · intro e _ he
    simp [hMid,hSide,he]
  · simp

theorem gadget_total_error (x : Guide G) (r : Shore G → ℚ) (hT : G.terminalOK T) :
    (∑ a : TerminalGadgetVertex T, G.terminalGadgetError T x r a) =
      ∑ v ∈ T.blocks, (2*r v + G.terminalOverload T x v + G.terminalLoss T x v) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  simp only [terminalGadgetError,sum_const_zero,add_zero]
  have h (v : TerminalBlock T) : (∑ _ : Fin (T.demand v), G.terminalSlotError T x r v) =
      2*r v + G.terminalOverload T x v + G.terminalLoss T x v := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,terminalSlotError]
    have hD : ((T.demand v : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (terminal_demand_pos T hT v).ne'
    rw [mul_comm,div_mul_cancel₀ _ hD]
  simp_rw [h]
  have hu : (univ : Finset (TerminalBlock T)) = T.blocks.attach := by ext v; simp
  rw [hu,sum_attach _ (fun v => 2*r v + G.terminalOverload T x v + G.terminalLoss T x v)]

end WeightedECSS.Graph
