module

public import Solution.Terminal.GadgetMass
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! Classify small gadget cuts by their slot and private-vertex memberships. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable {G : Graph} (T : Terminal G)

@[expose] def gadgetSlotMask (S : Finset (TerminalGadgetVertex T)) (v : TerminalBlock T) :
    Finset (Fin (T.demand v)) := univ.filter fun i => Sum.inl ⟨v,i⟩ ∈ S

@[expose] def uniformSlotShore (S : Finset (TerminalGadgetVertex T)) : Finset (TerminalBlock T) :=
  univ.filter fun v => ∀ i : Fin (T.demand v), Sum.inl ⟨v,i⟩ ∈ S

@[expose] def splitPrivateMask (S : Finset (TerminalGadgetVertex T)) : Finset (TerminalLabel T) :=
  univ.filter fun e => ¬ (Sum.inr (e,false) ∈ S ↔ Sum.inr (e,true) ∈ S)

private theorem side_cut_by_slot_count (hT : G.terminalOK T) (y : Guide G)
    (S : Finset (TerminalGadgetVertex T)) (a : TerminalPrivate T) :
    let v := G.terminalPort T hT a.1 a.2
    let k := (gadgetSlotMask T S v).card
    G.gadgetSideCut T hT y S a =
      ((if Sum.inr a ∈ S then T.demand v-k else k : ℕ) : ℚ) * (y a.1 / T.demand v) := by
  let v := G.terminalPort T hT a.1 a.2
  unfold gadgetSideCut
  by_cases h : Sum.inr a ∈ S
  · simp only [h,true_iff,ite_true]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hCard : (univ.filter fun i : Fin (T.demand v) => Sum.inl ⟨v,i⟩ ∉ S).card =
        T.demand v - (gadgetSlotMask T S v).card := by
      have hh := card_filter_add_card_filter_not (s := (univ : Finset (Fin (T.demand v))))
        (fun i => Sum.inl ⟨v,i⟩ ∈ S)
      simp only [card_univ,Fintype.card_fin] at hh
      unfold gadgetSlotMask
      omega
    rw [hCard]
  · simp only [h,false_iff,not_not,ite_false]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl

theorem side_cut_uniform (hT : G.terminalOK T) (y : Guide G)
    (S : Finset (TerminalGadgetVertex T)) (a : TerminalPrivate T) (inside : Prop) [Decidable inside]
    (h : ∀ i : Fin (T.demand (G.terminalPort T hT a.1 a.2)),
      Sum.inl ⟨G.terminalPort T hT a.1 a.2,i⟩ ∈ S ↔ inside) :
    G.gadgetSideCut T hT y S a = if ¬ (Sum.inr a ∈ S ↔ inside) then y a.1 else 0 := by
  have hD : ((T.demand (G.terminalPort T hT a.1 a.2) : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (terminal_demand_pos T hT (G.terminalPort T hT a.1 a.2)).ne'
  simp only [gadgetSideCut,h]
  split
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm,div_mul_cancel₀ _ hD]
  · simp

theorem slot_split_count (hT : G.terminalOK T) (S : Finset (TerminalGadgetVertex T)) (v : TerminalBlock T)
    (hIn : ∃ i : Fin (T.demand v), Sum.inl ⟨v,i⟩ ∈ S)
    (hOut : ∃ i : Fin (T.demand v), Sum.inl ⟨v,i⟩ ∉ S) :
    T.demand v = 2 ∧ (gadgetSlotMask T S v).card = 1 := by
  obtain ⟨i,hi⟩ := hIn
  obtain ⟨j,hj⟩ := hOut
  have h1 : 0 < (gadgetSlotMask T S v).card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have h2 : (gadgetSlotMask T S v).card < T.demand v := by
    have hStrict : gadgetSlotMask T S v ⊂ univ := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨subset_univ _,fun he => ?_⟩
      have hMem : j ∈ gadgetSlotMask T S v := he.symm ▸ mem_univ j
      exact hj ((mem_filter.mp hMem).2)
    simpa only [card_univ,Fintype.card_fin] using card_lt_card hStrict
  rcases (hT.1 _ v.property).2.1 with h | h <;> omega

theorem side_cut_split (hT : G.terminalOK T) (y : Guide G)
    (S : Finset (TerminalGadgetVertex T)) (a : TerminalPrivate T) (v : TerminalBlock T)
    (hv : G.terminalPort T hT a.1 a.2 = v)
    (hIn : ∃ i : Fin (T.demand v), Sum.inl ⟨v,i⟩ ∈ S)
    (hOut : ∃ i : Fin (T.demand v), Sum.inl ⟨v,i⟩ ∉ S) :
    G.gadgetSideCut T hT y S a = y a.1 / 2 := by
  obtain ⟨hTwo,hCount⟩ := slot_split_count T hT S v hIn hOut
  have hEq := side_cut_by_slot_count T hT y S a
  dsimp only at hEq
  rw [hEq,hv,hCount,hTwo]
  split <;> norm_num

theorem gadget_cut_split_lower (hT : G.terminalOK T) (y : Guide G) (hy : ∀ e, y e ∈ Set.Icc (0:ℚ) 1)
    (S : Finset (TerminalGadgetVertex T)) (v : TerminalBlock T)
    (hIn : ∃ i : Fin (T.demand v), Sum.inl ⟨v,i⟩ ∈ S)
    (hOut : ∃ i : Fin (T.demand v), Sum.inl ⟨v,i⟩ ∉ S) :
    G.terminalDegree T y v / 2 ≤ G.terminalGadgetCut T hT y S := by
  have hSum := sum_ports_of_block T hT v (fun e => y e / 2)
  rw [← sum_div] at hSum
  change _ = G.terminalDegree T y v / 2 at hSum
  rw [← hSum,terminal_gadget_cut_sum,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  apply sum_le_sum
  intro e _
  have hPart (b : Bool) :
      (if G.terminalPort T hT e b = v then y e/2 else 0) ≤ G.gadgetSideCut T hT y S (e,b) := by
    by_cases h : G.terminalPort T hT e b = v
    · simp [h,side_cut_split T hT y S (e,b) v h hIn hOut]
    · simpa only [h,ite_false] using gadget_side_nonneg T hT y (fun e => (hy e).1) S (e,b)
  linarith only [hPart false,hPart true,gadget_middle_nonneg T y (fun e => (hy e).2) S e]

theorem uniform_slot_membership (S : Finset (TerminalGadgetVertex T))
    (h : ∀ v : TerminalBlock T, ¬ ((∃ i : Fin (T.demand v), Sum.inl ⟨v,i⟩ ∈ S) ∧
        (∃ i : Fin (T.demand v), Sum.inl ⟨v,i⟩ ∉ S)))
    (v : TerminalBlock T) (i : Fin (T.demand v)) :
    Sum.inl ⟨v,i⟩ ∈ S ↔ v ∈ uniformSlotShore T S := by
  simp only [uniformSlotShore,mem_filter,mem_univ,true_and]
  exact ⟨fun hi j => by by_contra hj; exact h v ⟨⟨i,hi⟩,⟨j,hj⟩⟩,fun hv => hv i⟩

end WeightedECSS.Graph
