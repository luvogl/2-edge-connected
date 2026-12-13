module

public import Solution.Terminal.GadgetInequality
import Solution.Graph.CutSums
import Mathlib.Tactic

/-! Translate a low odd gadget cut into a violated terminal row. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable {G : Graph} (T : Terminal G)

theorem gadget_shore_error (x : Guide G) (r : Shore G → ℚ) (hT : G.terminalOK T)
    (S : Finset (TerminalGadgetVertex T))
    (hUniform : ∀ v : TerminalBlock T, ¬ ((∃ i : Fin (T.demand v), Sum.inl ⟨v,i⟩ ∈ S) ∧
      (∃ i : Fin (T.demand v), Sum.inl ⟨v,i⟩ ∉ S))) :
    (∑ a ∈ S, G.terminalGadgetError T x r a) =
      ∑ v ∈ gadgetRowBlocks T S, (2*r v + G.terminalOverload T x v + G.terminalLoss T x v) := by
  let f (z : TerminalGadgetVertex T) : ℚ := G.terminalGadgetError T x r z
  have he : (∑ a ∈ S, f a) = ∑ a, if a ∈ S then f a else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  change (∑ a ∈ S, f a) = _
  rw [he,Fintype.sum_sum_type,Fintype.sum_sigma]
  have hZero (a : TerminalPrivate T) : (if Sum.inr a ∈ S then f (Sum.inr a) else 0) = 0 := by
    simp [f,terminalGadgetError]
  have hSlot (v : TerminalBlock T) :
      (∑ i : Fin (T.demand v), if Sum.inl ⟨v,i⟩ ∈ S then f (Sum.inl ⟨v,i⟩) else 0) =
        if v ∈ uniformSlotShore T S then 2*r v+G.terminalOverload T x v+G.terminalLoss T x v else 0 := by
    simp_rw [uniform_slot_membership T S hUniform v]
    split
    · simp only [f,terminalGadgetError,terminalSlotError,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      have hD : ((T.demand v : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (terminal_demand_pos T hT v).ne'
      rw [mul_comm,div_mul_cancel₀ _ hD]
    · simp
  simp only [hZero,hSlot,sum_const_zero,add_zero]
  rw [← sum_filter,gadgetRowBlocks,sum_map]
  rw [filter_mem_eq_inter,univ_inter]
  rfl

theorem terminal_gadget_violation (hT : G.terminalOK T) (x : Guide G) (hx : G.ordinary (realPoint x))
    (hDemand : ∀ v ∈ T.blocks, G.demandHolds T v (realPoint x))
    (S : Finset (TerminalGadgetVertex T)) (hOdd : Odd S.card)
    (hCut : G.terminalGadgetCut T hT (G.trimmedTerminal T x) S +
      (∑ a ∈ S, G.terminalGadgetError T x (fun v => terminalPenaltyValue (T.penalty v) x) a) < 1) :
    let U := gadgetRowBlocks T S
    let J := gadgetRowLabels T S
    G.rowIndex T U J ∧ ¬ G.terminalRow T U J (realPoint x) := by
  let y := G.trimmedTerminal T x
  let r (v : Shore G) := terminalPenaltyValue (T.penalty v) x
  let U := gadgetRowBlocks T S
  let J := gadgetRowLabels T S
  let C := G.cut T.labels (U.biUnion id)
  have hxQ (e : E G) : x e ∈ Set.Icc (0:ℚ) 1 := by
    have hUpper : (x e : ℝ) ≤ (1 : ℝ) := (hx.1.1 e).2
    exact ⟨(Rat.cast_nonneg (K := ℝ)).mp (hx.1.1 e).1,by exact_mod_cast hUpper⟩
  have hy (e : E G) : y e ∈ Set.Icc (0:ℚ) 1 :=
    ⟨(G.trimmedTerminal_bounds T x (fun e => (hxQ e).1) e).1,
      (G.trimmedTerminal_bounds T x (fun e => (hxQ e).1) e).2.trans (hxQ e).2⟩
  have hr (v : Shore G) (hv : v ∈ T.blocks) : 0 ≤ r v := terminalPenaltyValue_nonneg T hT x hx ⟨v,hv⟩
  have hd (v : Shore G) (hv : v ∈ T.blocks) : (T.demand v : ℚ) ≤ G.terminalDegree T x v + r v := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_add,Rat.cast_natCast,terminalDegree,G.matchMass_cast,terminalPenaltyValue_cast]
    exact sub_nonneg.mp (hDemand v hv)
  have hUniform := low_gadget_cut_uniform T hT x r hxQ hr hd S hCut
  have hJ : J ⊆ C := low_gadget_cut_split_crosses T hT x r y hy (fun e => (hxQ e).1) hr S hUniform hCut
  have hU : U ⊆ T.blocks := gadgetRowBlocks_subset T S
  refine ⟨⟨hU,hJ,gadget_row_parity T S hUniform hOdd⟩,?_⟩
  intro hRow
  have hCost := gadget_cut_lower_from_row T hT y hy S hUniform
  rw [gadget_shore_error T x r hT S hUniform] at hCut
  have hP (v : Shore G) : (G.terminalOverload T x v : ℝ) ≥ G.mass (realPoint x) (G.cut T.labels v) - T.demand v := by
    simp only [terminalOverload,Rat.cast_max,Rat.cast_zero,Rat.cast_sub,Rat.cast_natCast,terminalDegree,G.matchMass_cast]
    exact le_max_right _ _
  have hEval (v : Shore G) : (r v : ℝ) = G.evalPenalty (T.penalty v) (realPoint x) :=
    terminalPenaltyValue_cast _ x
  have hLoss (v : Shore G) :
      (G.terminalLoss T x v : ℝ) = G.mass (realPoint x) (G.cut T.labels v) -
        G.mass (realPoint y) (G.cut T.labels v) := by
    simp only [terminalLoss,Rat.cast_sub,terminalDegree,G.matchMass_cast,y]
  have hGap (e : E G) : 0 ≤ realPoint x e - realPoint y e :=
    sub_nonneg.mpr ((Rat.cast_le (K := ℝ)).mpr (G.trimmedTerminal_bounds T x (fun e => (hxQ e).1) e).2)
  let gap (e : E G) : ℝ := realPoint x e - realPoint y e
  have hGapSum : G.mass (realPoint x) (C \ J) - G.mass (realPoint y) (C \ J) ≤
      ∑ v ∈ U, (G.terminalLoss T x v : ℝ) := by
    calc
      _ = G.mass gap (C \ J) := by simp only [mass,gap,sum_sub_distrib]
      _ ≤ G.mass gap C := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun e _ _ => hGap e)
      _ ≤ 2*G.mass gap (G.internal T.labels (U.biUnion id)) + G.mass gap C := by
        have h := sum_nonneg (s := G.internal T.labels (U.biUnion id)) fun e _ => hGap e
        unfold mass
        linarith
      _ = _ := by
        rw [← G.sum_cut_blocks T.blocks T.labels hT.2.1 hT.2.2 U hU gap]
        simp only [hLoss,mass,gap,sum_sub_distrib]
  have hJMass : G.mass (realPoint y) J ≤ G.mass (realPoint x) J :=
    sum_le_sum fun e _ => sub_nonneg.mp (hGap e)
  have hSplit : G.mass (realPoint x) (C \ J) + G.mass (realPoint x) J = G.mass (realPoint x) C := sum_sdiff hJ
  have hDeg := G.sum_cut_blocks T.blocks T.labels hT.2.1 hT.2.2 U hU (realPoint x)
  have hPsum := sum_le_sum (s := U) (fun v _ => hP v)
  simp only [sum_sub_distrib] at hPsum
  have hBound := (Rat.cast_lt (K := ℝ)).mpr hCut
  simp only [Rat.cast_add,Rat.cast_sum,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one,hEval,sum_add_distrib,← mul_sum] at hBound
  have hLower := (Rat.cast_le (K := ℝ)).mpr hCost
  simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_natCast,G.matchMass_cast] at hLower
  change _ ≤ G.mass (realPoint x) (G.internal T.labels (U.biUnion id)) +
    G.mass (realPoint x) (C \ J) + ∑ v ∈ U, G.evalPenalty (T.penalty v) (realPoint x) at hRow
  linarith only [hBound,hLower,hGapSum,hJMass,hSplit,hDeg,hPsum,hRow]

end WeightedECSS.Graph
