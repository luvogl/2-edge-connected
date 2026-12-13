module

public import Solution.Terminal.GadgetParity
import Solution.Graph.CutSums
import Mathlib.Tactic

/-! A gadget shore below unit cost gives either a demand failure or a terminal row violation. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable {G : Graph} (T : Terminal G)

@[expose] def terminalPenaltyValue (P : Penalty G) (x : Guide G) : ℚ :=
  (P.coords.map x).sum + (P.cuts.map (fun S => G.matchMass x (G.cut univ S) - 2)).sum

theorem terminalPenaltyValue_cast (P : Penalty G) (x : Guide G) :
    (terminalPenaltyValue P x : ℝ) = G.evalPenalty P (realPoint x) := by
  simp only [terminalPenaltyValue,evalPenalty,Rat.cast_add,Rat.cast_list_sum,List.map_map,Function.comp_def,
    Rat.cast_sub,Rat.cast_ofNat,G.matchMass_cast]
  rfl

theorem terminalPenaltyValue_nonneg (hT : G.terminalOK T) (x : Guide G) (hx : G.ordinary (realPoint x))
    (v : TerminalBlock T) : 0 ≤ terminalPenaltyValue (T.penalty v) x := by
  apply (Rat.cast_nonneg (K := ℝ)).mp
  rw [terminalPenaltyValue_cast]
  unfold evalPenalty
  refine add_nonneg (List.sum_nonneg ?_) (List.sum_nonneg ?_)
  · intro q hq
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hq
    exact (hx.1.1 e).1
  · intro q hq
    obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hq
    exact sub_nonneg.mpr (hx.1.2 S ((hT.1 _ v.property).2.2 _ hS))

theorem terminal_gadget_error_nonneg (x : Guide G) (hx : ∀ e, 0 ≤ x e) (r : Shore G → ℚ)
    (hr : ∀ v ∈ T.blocks, 0 ≤ r v) (a : TerminalGadgetVertex T) :
    0 ≤ G.terminalGadgetError T x r a := by
  rcases a with ⟨v,i⟩ | a
  · have hLoss : 0 ≤ G.terminalLoss T x v := sub_nonneg.mpr (sum_le_sum fun e _ => (G.trimmedTerminal_bounds T x hx e).2)
    exact div_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (hr v v.property)) (le_max_left _ _)) hLoss)
      (Nat.cast_nonneg _)
  · exact le_rfl

theorem low_gadget_cut_uniform (hT : G.terminalOK T) (x : Guide G) (r : Shore G → ℚ)
    (hx : ∀ e, x e ∈ Set.Icc (0:ℚ) 1) (hr : ∀ v ∈ T.blocks, 0 ≤ r v)
    (hDemand : ∀ v ∈ T.blocks, (T.demand v : ℚ) ≤ G.terminalDegree T x v + r v)
    (S : Finset (TerminalGadgetVertex T))
    (hCut : G.terminalGadgetCut T hT (G.trimmedTerminal T x) S + (∑ a ∈ S, G.terminalGadgetError T x r a) < 1) :
    ∀ v : TerminalBlock T, ¬ ((∃ i : Fin (T.demand v), Sum.inl ⟨v,i⟩ ∈ S) ∧
        (∃ i : Fin (T.demand v), Sum.inl ⟨v,i⟩ ∉ S)) := by
  intro v hSplit
  obtain ⟨hTwo,_⟩ := slot_split_count T hT S v hSplit.1 hSplit.2
  obtain ⟨i,hi⟩ := hSplit.1
  let y := G.trimmedTerminal T x
  have hy (e : E G) : y e ∈ Set.Icc (0:ℚ) 1 :=
    ⟨(G.trimmedTerminal_bounds T x (fun e => (hx e).1) e).1,
      (G.trimmedTerminal_bounds T x (fun e => (hx e).1) e).2.trans (hx e).2⟩
  have hLower := gadget_cut_split_lower T hT y hy S v ⟨i,hi⟩ hSplit.2
  have hErr := single_le_sum (fun a _ => terminal_gadget_error_nonneg T x (fun e => (hx e).1) r hr a) hi
  change (2*r v + G.terminalOverload T x v + G.terminalLoss T x v)/(T.demand v : ℚ) ≤ _ at hErr
  have hDv := hDemand v v.property
  rw [hTwo] at hErr hDv
  have hPos : 0 ≤ G.terminalOverload T x v := le_max_left _ _
  have hR := hr v v.property
  have hLoss : G.terminalLoss T x v = G.terminalDegree T x v - G.terminalDegree T y v := rfl
  push_cast at hErr hDv
  linarith only [hLower,hErr,hCut,hDv,hPos,hR,hLoss]

private def gadgetContribution (hT : G.terminalOK T) (y : Guide G) (S : Finset (TerminalGadgetVertex T))
    (e : TerminalLabel T) : ℚ :=
  G.gadgetMiddleCut T y S e + G.gadgetSideCut T hT y S (e,false) + G.gadgetSideCut T hT y S (e,true)

theorem low_gadget_cut_split_crosses (hT : G.terminalOK T) (x : Guide G) (r : Shore G → ℚ) (y : Guide G)
    (hy : ∀ e, y e ∈ Set.Icc (0:ℚ) 1) (hx : ∀ e, 0 ≤ x e) (hr : ∀ v ∈ T.blocks, 0 ≤ r v)
    (S : Finset (TerminalGadgetVertex T))
    (hUniform : ∀ v : TerminalBlock T, ¬ ((∃ i : Fin (T.demand v), Sum.inl ⟨v,i⟩ ∈ S) ∧
      (∃ i : Fin (T.demand v), Sum.inl ⟨v,i⟩ ∉ S)))
    (hCut : G.terminalGadgetCut T hT y S + (∑ a ∈ S, G.terminalGadgetError T x r a) < 1) :
    gadgetRowLabels T S ⊆ G.cut T.labels ((gadgetRowBlocks T S).biUnion id) := by
  intro e he
  let f : TerminalLabel T := ⟨e,gadgetRowLabels_subset T S he⟩
  change (f : E G) ∈ _
  rw [gadget_row_label_cuts T hT S f]
  intro hSame
  have hSplit := (gadget_row_split_mem T S f).mp he
  have hSides (b : Bool) := side_cut_uniform T hT y S (f,b) (G.terminalPort T hT f b ∈ uniformSlotShore T S)
    (uniform_slot_membership T S hUniform (G.terminalPort T hT f b))
  have hOne : gadgetContribution T hT y S f = 1 := by
    unfold gadgetContribution gadgetMiddleCut
    rw [ite_eq_left hSplit,hSides false,hSides true]
    simp only [← hSame]
    by_cases h0 : Sum.inr (f,false) ∈ S <;> by_cases h1 : Sum.inr (f,true) ∈ S <;>
      by_cases h2 : G.terminalPort T hT f false ∈ uniformSlotShore T S <;> simp_all
  have hContrib (j : TerminalLabel T) : 0 ≤ gadgetContribution T hT y S j :=
    add_nonneg (add_nonneg (gadget_middle_nonneg T y (fun e => (hy e).2) S j)
      (gadget_side_nonneg T hT y (fun e => (hy e).1) S (j,false)))
      (gadget_side_nonneg T hT y (fun e => (hy e).1) S (j,true))
  have hLower := single_le_sum (fun j _ => hContrib j) (mem_univ f)
  change gadgetContribution T hT y S f ≤ ∑ j : TerminalLabel T, gadgetContribution T hT y S j at hLower
  have hSum : (∑ e : TerminalLabel T, gadgetContribution T hT y S e) = G.terminalGadgetCut T hT y S :=
    (terminal_gadget_cut_sum T hT y S).symm
  rw [hSum,hOne] at hLower
  have hErr := sum_nonneg (fun a (_ : a ∈ S) => terminal_gadget_error_nonneg T x hx r hr a)
  linarith only [hLower,hErr,hCut]

theorem gadget_cut_lower_from_row (hT : G.terminalOK T) (y : Guide G) (hy : ∀ e, y e ∈ Set.Icc (0:ℚ) 1)
    (S : Finset (TerminalGadgetVertex T))
    (hUniform : ∀ v : TerminalBlock T, ¬ ((∃ i : Fin (T.demand v), Sum.inl ⟨v,i⟩ ∈ S) ∧
      (∃ i : Fin (T.demand v), Sum.inl ⟨v,i⟩ ∉ S))) :
    let J := gadgetRowLabels T S
    let C := G.cut T.labels ((gadgetRowBlocks T S).biUnion id)
    G.matchMass y (C \ J) + J.card - G.matchMass y J ≤ G.terminalGadgetCut T hT y S := by
  let J := gadgetRowLabels T S
  let C := G.cut T.labels ((gadgetRowBlocks T S).biUnion id)
  have hJ := gadgetRowLabels_subset T S
  have hC : C ⊆ T.labels := fun e he => (G.mem_cut_iff _ _ _).mp he |>.1
  have hSplit (e : TerminalLabel T) := gadget_row_split_mem T S e
  have hCross (e : TerminalLabel T) := gadget_row_label_cuts T hT S e
  have hCost (e : TerminalLabel T) :
      (if (e : E G) ∈ C \ J then y e else 0) + (if (e : E G) ∈ J then 1-y e else 0) ≤
        gadgetContribution T hT y S e := by
    have hs (b : Bool) := side_cut_uniform T hT y S (e,b) (G.terminalPort T hT e b ∈ uniformSlotShore T S)
      (uniform_slot_membership T S hUniform (G.terminalPort T hT e b))
    have hNon := (hy e).1
    have hOne := (hy e).2
    simp only [mem_sdiff,C,J,hSplit e,hCross e,gadgetContribution,gadgetMiddleCut,hs false,hs true,Prod.fst]
    by_cases h0 : Sum.inr (e,false) ∈ S <;> by_cases h1 : Sum.inr (e,true) ∈ S <;>
      by_cases h2 : G.terminalPort T hT e false ∈ uniformSlotShore T S <;>
      by_cases h3 : G.terminalPort T hT e true ∈ uniformSlotShore T S <;>
      simp only [h0,h1,h2,h3,true_iff,false_iff,iff_true,iff_false,not_true_eq_false,not_false_eq_true,
        and_true,and_false,false_and,true_and,not_not,ite_true,ite_false,add_zero,zero_add] <;> linarith
  have hSum := sum_le_sum (s := (univ : Finset (TerminalLabel T))) (fun e _ => hCost e)
  have hRight : (∑ e : TerminalLabel T, gadgetContribution T hT y S e) = G.terminalGadgetCut T hT y S :=
    (terminal_gadget_cut_sum T hT y S).symm
  rw [hRight,sum_add_distrib] at hSum
  have hu : (univ : Finset (TerminalLabel T)) = T.labels.attach := by ext e; simp
  rw [hu,sum_attach _ (fun e => if e ∈ C \ J then y e else 0),sum_attach _ (fun e => if e ∈ J then 1-y e else 0),
    ← sum_filter,← sum_filter] at hSum
  have hFilter {F : Edges G} (h : F ⊆ T.labels) : (T.labels.filter fun e => e ∈ F) = F := by
    ext e
    simp only [mem_filter]
    exact ⟨And.right,fun he => ⟨h he,he⟩⟩
  rw [hFilter (sdiff_subset.trans hC),hFilter hJ,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at hSum
  unfold matchMass
  linarith only [hSum]

end WeightedECSS.Graph
