module

public import Solution.Terminal.Trimming
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! Give each terminal its demanded slots and each physical label its two private vertices. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable {G : Graph} (T : Terminal G)

abbrev TerminalBlock := {v : Shore G // v ∈ T.blocks}
abbrev TerminalLabel := {e : E G // e ∈ T.labels}
abbrev TerminalSlot := (v : TerminalBlock T) × Fin (T.demand v)
abbrev TerminalPrivate := TerminalLabel T × Bool
abbrev TerminalGadgetVertex := TerminalSlot T ⊕ TerminalPrivate T

@[expose] def terminalEndpoint (e : TerminalLabel T) (side : Bool) : V G :=
  if side then (G.ends e).2 else (G.ends e).1

theorem terminal_endpoint_block_exists (hT : G.terminalOK T) (e : TerminalLabel T) (side : Bool) :
    ∃ v : TerminalBlock T, G.terminalEndpoint T e side ∈ (v : Shore G) := by
  obtain ⟨v,hv,w,hw,_,hLeft,hRight⟩ := hT.2.2 e e.property
  cases side
  · exact ⟨⟨v,hv⟩,hLeft⟩
  · exact ⟨⟨w,hw⟩,hRight⟩

@[expose] def terminalPort (hT : G.terminalOK T) (e : TerminalLabel T) (side : Bool) : TerminalBlock T :=
  Classical.choose (terminal_endpoint_block_exists T hT e side)

theorem terminal_port_mem (hT : G.terminalOK T) (e : TerminalLabel T) (side : Bool) :
    G.terminalEndpoint T e side ∈ (G.terminalPort T hT e side : Shore G) :=
  Classical.choose_spec (terminal_endpoint_block_exists T hT e side)

theorem terminal_port_eq (hT : G.terminalOK T) (e : TerminalLabel T) (side : Bool) (v : TerminalBlock T) :
    G.terminalPort T hT e side = v ↔ G.terminalEndpoint T e side ∈ (v : Shore G) := by
  refine ⟨fun h => h ▸ terminal_port_mem T hT e side,?_⟩
  intro hv
  by_contra h
  have hd := hT.2.1 _ (G.terminalPort T hT e side).property _ v.property (fun eq => h (Subtype.ext eq))
  exact disjoint_left.mp hd (terminal_port_mem T hT e side) hv

theorem terminal_ports_distinct (hT : G.terminalOK T) (e : TerminalLabel T) :
    G.terminalPort T hT e false ≠ G.terminalPort T hT e true := by
  obtain ⟨v,hv,w,hw,hne,hLeft,hRight⟩ := hT.2.2 e e.property
  have hl := (terminal_port_eq T hT e false ⟨v,hv⟩).mpr hLeft
  have hr := (terminal_port_eq T hT e true ⟨w,hw⟩).mpr hRight
  rw [hl,hr]
  exact fun h => hne (congrArg Subtype.val h)

abbrev TerminalAttachment (hT : G.terminalOK T) := (a : TerminalPrivate T) × Fin (T.demand (G.terminalPort T hT a.1 a.2))

abbrev TerminalGadgetLabel (hT : G.terminalOK T) := TerminalLabel T ⊕ TerminalAttachment T hT

@[expose] def terminalGadgetEnds (hT : G.terminalOK T) :
    TerminalGadgetLabel T hT → TerminalGadgetVertex T × TerminalGadgetVertex T
  | .inl e => (.inr (e,false),.inr (e,true))
  | .inr ⟨a,i⟩ => (.inr a,.inl ⟨G.terminalPort T hT a.1 a.2,i⟩)

theorem terminal_gadget_loopless (hT : G.terminalOK T) (j : TerminalGadgetLabel T hT) :
    (G.terminalGadgetEnds T hT j).1 ≠ (G.terminalGadgetEnds T hT j).2 := by
  rcases j with e | ⟨a,i⟩ <;> simp [terminalGadgetEnds]

@[expose] def terminalGadgetWeight (hT : G.terminalOK T) (y : Guide G) :
    TerminalGadgetLabel T hT → ℚ
  | .inl e => 1-y e
  | .inr ⟨a,_⟩ => y a.1 / T.demand (G.terminalPort T hT a.1 a.2)

@[expose] def terminalSlotError (T : Terminal G) (x : Guide G) (r : Shore G → ℚ) (v : TerminalBlock T) : ℚ :=
  (2*r v + G.terminalOverload T x v + G.terminalLoss T x v) / T.demand v

@[expose] def terminalGadgetError (T : Terminal G) (x : Guide G) (r : Shore G → ℚ) : TerminalGadgetVertex T → ℚ
  | .inl s => G.terminalSlotError T x r s.1
  | .inr _ => 0

theorem terminal_gadget_weight_nonneg (hT : G.terminalOK T) (y : Guide G)
    (hy : ∀ e, y e ∈ Set.Icc (0:ℚ) 1) (j : TerminalGadgetLabel T hT) : 0 ≤ G.terminalGadgetWeight T hT y j := by
  rcases j with e | ⟨a,i⟩
  · exact sub_nonneg.mpr (hy e).2
  · exact div_nonneg (hy a.1).1 (Nat.cast_nonneg _)

theorem terminal_demand_pos (hT : G.terminalOK T) (v : TerminalBlock T) : 0 < T.demand v := by
  rcases (hT.1 _ v.property).2.1 with h | h <;> omega

theorem terminal_attachment_weight_sum (hT : G.terminalOK T) (y : Guide G) (a : TerminalPrivate T) :
    (∑ i : Fin (T.demand (G.terminalPort T hT a.1 a.2)), G.terminalGadgetWeight T hT y (Sum.inr ⟨a,i⟩)) = y a.1 := by
  have hD : ((T.demand (G.terminalPort T hT a.1 a.2) : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (terminal_demand_pos T hT (G.terminalPort T hT a.1 a.2)).ne'
  simp only [terminalGadgetWeight,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_comm,div_mul_cancel₀ _ hD]

theorem terminal_gadget_mass (hT : G.terminalOK T) (y : Guide G) :
    (∑ j, G.terminalGadgetWeight T hT y j) = T.labels.card + G.matchMass y T.labels := by
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  simp_rw [terminal_attachment_weight_sum]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,terminalGadgetWeight,matchMass,← sum_add_distrib]
  calc
    _ = ∑ e : TerminalLabel T, (1+y e) := sum_congr rfl fun e _ => by ring
    _ = _ := by
      simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one]
      have h : (univ : Finset (TerminalLabel T)) = T.labels.attach := by ext e; simp
      rw [h,sum_attach]

end WeightedECSS.Graph
