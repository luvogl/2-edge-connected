module

public import Solution.Optimization.ExactLP.Separation.PairCutLPMatrix
public import Solution.Optimization.ExactLP.Slack.BinaryLPAssignment
import all Solution.Optimization.ExactLP.Separation.GadgetCutDual
import all Solution.Optimization.ExactLP.Separation.GreedyCutPotential
import all Solution.Optimization.ExactLP.Separation.OddCuts
import all Solution.Optimization.ExactLP.Separation.PairCutLPMatrix
import all Solution.Optimization.ExactLP.Separation.PairCutLPOrder
import all Solution.Optimization.ExactLP.Separation.SlackDualMultipliers
import all Solution.Optimization.ExactLP.Slack.BinaryLPAssignment
import all Solution.Optimization.ExactLP.Slack.FlowLP
import all Solution.Optimization.ExactLP.Slack.LPCertificate
import all Solution.Optimization.ExactLP.Slack.OptimizationReduction

/-! # The existing binary LP optimizer on a pair-cut matrix -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private instance (G : Instance) : DecidableEq (PairCutVariable G) := by
  letI : DecidableEq (SlackFlowPair G) := fun a b => decidable_of_iff (a.val = b.val)
    ⟨Subtype.ext, congrArg Subtype.val⟩
  letI : DecidableEq (SlackNetworkArc G) := fun a b => instDecidableEqSum a b
  letI : DecidableEq ((Fin G.n × Bool) ⊕ Unit) := fun a b => instDecidableEqSum a b
  letI : DecidableEq ((SlackNetworkArc G × Bool) ⊕ ((Fin G.n × Bool) ⊕ Unit)) :=
    fun a b => instDecidableEqSum a b
  letI : DecidableEq (SlackFlowRow G) := fun a b => instDecidableEqSum a b
  letI : DecidableEq (BoxedSlackRow G) := fun a b => instDecidableEqSum a b
  exact fun a b => instDecidableEqSum a b

private instance (G : Instance) : BEq (PairCutVariable G) := ⟨fun a b => decide (a = b)⟩

private instance (G : Instance) : LawfulBEq (PairCutVariable G) where
  eq_of_beq := of_decide_eq_true
  rfl := of_decide_eq_self_eq_true _

private def pairCutListedRow (G : Instance) (x : Point G) (s t : G.GadgetVertex) (r : PairCutRow G) :
    ℚ × List ℚ :=
  let data := pairCutRowData G x s t r
  (data.1, (pairCutColumnOrder G).map fun a => data.2 (Pi.single a 1))

private def listedPairCutLP (G : Instance) (x : Point G)
    (blocks : List (Finset G.GadgetVertex)) (s t : G.GadgetVertex) : ListedRationalLP :=
  ((pairCutColumnOrder G).map (pairCutObjective G x),
    (pairCutRowOrder G blocks).map (pairCutListedRow G x s t))

private theorem pair_cut_listed_dot (G : Instance) (f X : PairCutVariable G → ℚ) :
    listedDot ((pairCutColumnOrder G).map f) ((pairCutColumnOrder G).map X) = ∑ a, f a * X a := by
  let cols := pairCutColumnOrder G
  change listedDot (cols.map f) (cols.map X) = _
  simp only [listedDot, List.zipWith_map, List.zipWith_self]
  have hCover : cols.toFinset = univ := by
    ext a
    simp only [List.mem_toFinset, mem_univ, iff_true]
    exact pair_cut_column_order_complete G a
  rw [← hCover]
  change (cols.map fun a => f a * X a).sum = (cols.toFinset.val.map fun a => f a * X a).sum
  rw [List.toFinset_val, List.dedup_eq_self.mpr (pair_cut_column_order_nodup G)]
  rfl

private theorem listed_pair_cut_lp_rectangular (G : Instance) (x : Point G)
    (blocks : List (Finset G.GadgetVertex)) (s t : G.GadgetVertex) :
    ListedLPRectangular (listedPairCutLP G x blocks s t) := by
  intro r hr
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
  simp only [pairCutListedRow, List.length_map, listedPairCutLP]

private theorem listed_pair_cut_lp_feasible_iff (G : Instance) (x : Point G)
    (blocks : List (Finset G.GadgetVertex)) (s t : G.GadgetVertex)
    (X : PairCutVariable G → ℚ) :
    ListedLPFeasible (listedPairCutLP G x blocks s t) ((pairCutColumnOrder G).map X) ↔
      PairCutRowsHold G x blocks s t X := by
  have hRow (r : PairCutRow G) :
      listedDot (pairCutListedRow G x s t r).2 ((pairCutColumnOrder G).map X) =
        (pairCutRowData G x s t r).2 X := by
    rw [pairCutListedRow, pair_cut_listed_dot]
    exact (linear_form_dot_product (pairCutRowData G x s t r).2 X).symm
  constructor
  · intro h r hr
    have hMem := (mem_pair_cut_row_order G blocks r).mpr hr
    have hFeas := h.2 _ (List.mem_map_of_mem hMem)
    rw [hRow] at hFeas
    exact hFeas
  · intro h
    refine ⟨by simp only [listedPairCutLP, List.length_map], fun row hMem => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hMem
    rw [hRow]
    exact h r ((mem_pair_cut_row_order G blocks r).mp hr)

private def pairCutAssignment (G : Instance) (values : List ℚ) (a : PairCutVariable G) : ℚ :=
  values[(pairCutColumnOrder G).idxOf a]?.getD 0

private theorem pair_cut_assignment_ordered (G : Instance) (values : List ℚ)
    (h : values.length = (pairCutColumnOrder G).length) :
    (pairCutColumnOrder G).map (pairCutAssignment G values) = values := by
  apply List.ext_getElem (by simp only [List.length_map, h])
  intro i hi h'i
  have hi' : i < (pairCutColumnOrder G).length := by simpa only [List.length_map] using hi
  simp only [List.getElem_map, pairCutAssignment,
    (pair_cut_column_order_nodup G).idxOf_getElem i hi', List.getElem?_eq_getElem h'i, Option.getD_some]

private theorem listed_pair_cut_lp_bounded (G : Instance) (x : Point G)
    (blocks : List (Finset G.GadgetVertex)) (s t : G.GadgetVertex) :
    ListedLPBounded (listedPairCutLP G x blocks s t) := by
  refine ⟨max 1 (slackDualMultiplierBound G : ℚ), fun values hFeas q hq => ?_⟩
  let X := pairCutAssignment G values
  have hLength : values.length = (pairCutColumnOrder G).length :=
    hFeas.1.trans (List.length_map _)
  have hMap : (pairCutColumnOrder G).map X = values := pair_cut_assignment_ordered G values hLength
  rw [← hMap] at hFeas hq
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hq
  obtain ⟨hlo, hhi⟩ := pair_cut_bounds_of_rows G x blocks s t X
    ((listed_pair_cut_lp_feasible_iff G x blocks s t X).mp hFeas) a
  rw [abs_of_nonneg hlo]
  apply hhi.trans
  rcases a with v | e | r
  · exact le_max_left _ _
  · exact le_max_left _ _
  · exact le_max_right _ _

private theorem listed_pair_cut_lp_has_point (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (blocks : List (Finset G.GadgetVertex)) (s t : G.GadgetVertex)
    (hs : ∀ B ∈ blocks, s ∉ B) (hst : s ≠ t) :
    ∃ values, ListedLPFeasible (listedPairCutLP G x blocks s t) values := by
  have hRespects : respectsContractions blocks ({s} : Finset G.GadgetVertex) := by
    intro B hB
    refine Or.inr fun v hv => mem_cutComplement.mpr ?_
    intro hv'
    exact hs B hB ((mem_singleton.mp hv') ▸ hv)
  obtain ⟨d, μ, hPoint, hBox, _⟩ := gadget_cut_indicator_dual_lift G x hx hRespects
    (mem_singleton_self s) (fun ht => hst (mem_singleton.mp ht).symm)
  exact ⟨_, (listed_pair_cut_lp_feasible_iff G x blocks s t _).mpr
    ((pair_cut_rows_iff_dual_point G x blocks s t _ d μ).mpr ⟨hPoint, hBox⟩)⟩

private theorem pair_cut_lp_ordered_optimum_cut (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (blocks : List (Finset G.GadgetVertex)) (s t : G.GadgetVertex)
    (y : G.GadgetVertex → ℚ) (d : GadgetPathEdge G → ℚ) (μ : BoxedSlackRow G → ℚ)
    (hOpt : ListedLPOptimal (listedPairCutLP G x blocks s t)
      ((pairCutColumnOrder G).map (pairCutPack G y d μ))) :
    ∃ v : G.GadgetVertex, let Y := cutLevel y univ (y v)
      MinimumPairCut blocks (G.gadgetObjective x) s t Y ∧
      G.gadgetObjective x Y = -listedDot (listedPairCutLP G x blocks s t).1
        ((pairCutColumnOrder G).map (pairCutPack G y d μ)) := by
  obtain ⟨hPoint, _⟩ := (pair_cut_rows_iff_dual_point G x blocks s t y d μ).mp
    ((listed_pair_cut_lp_feasible_iff G x blocks s t (pairCutPack G y d μ)).mp hOpt.1)
  have hCost (u : G.GadgetVertex → ℚ) (d' : GadgetPathEdge G → ℚ) (μ' : BoxedSlackRow G → ℚ) :
      listedDot (listedPairCutLP G x blocks s t).1 ((pairCutColumnOrder G).map (pairCutPack G u d' μ')) =
        -gadgetCutDualCost G x d' μ' :=
    (pair_cut_listed_dot G _ _).trans (pair_cut_objective_eval G x u d' μ')
  have hMin (u : G.GadgetVertex → ℚ) (d' : GadgetPathEdge G → ℚ) (μ' : BoxedSlackRow G → ℚ)
      (hp : GadgetCutDualPoint G x blocks s t u d' μ') (hb : gadgetCutDualBox G d' μ') :
      gadgetCutDualCost G x d μ ≤ gadgetCutDualCost G x d' μ' := by
    have hR := (pair_cut_rows_iff_dual_point G x blocks s t u d' μ').mpr ⟨hp, hb⟩
    have h := hOpt.2 _ ((listed_pair_cut_lp_feasible_iff G x blocks s t _).mpr hR)
    rw [hCost, hCost] at h
    exact neg_le_neg_iff.mp h
  obtain ⟨v, hCut, hv⟩ := minimum_pair_cut_from_dual_optimum G x hx hPoint hMin
  refine ⟨v, hCut, ?_⟩
  rw [hCost, neg_neg]
  exact hv

private theorem listed_pair_cut_lp_optimum_cut (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (blocks : List (Finset G.GadgetVertex)) (s t : G.GadgetVertex) (values : List ℚ)
    (hOpt : ListedLPOptimal (listedPairCutLP G x blocks s t) values) :
    let y := fun v => pairCutAssignment G values (.inl v)
    ∃ v : G.GadgetVertex, let Y := cutLevel y univ (y v)
      MinimumPairCut blocks (G.gadgetObjective x) s t Y ∧
      G.gadgetObjective x Y = -listedDot (listedPairCutLP G x blocks s t).1 values := by
  let X := pairCutAssignment G values
  let y := fun v => X (.inl v)
  let d := fun e => X (.inr (.inl e))
  let μ := fun r => X (.inr (.inr r))
  have hWidth : values.length = (pairCutColumnOrder G).length := hOpt.1.1.trans (List.length_map _)
  have hMap : (pairCutColumnOrder G).map (pairCutPack G y d μ) = values :=
    (congrArg ((pairCutColumnOrder G).map) (pair_cut_unpack G X).symm).trans
      (pair_cut_assignment_ordered G values hWidth)
  obtain ⟨v, hCut, hv⟩ := pair_cut_lp_ordered_optimum_cut G x hx blocks s t y d μ (hMap.symm ▸ hOpt)
  exact ⟨v, hCut, hv.trans (congrArg (fun q => -listedDot (listedPairCutLP G x blocks s t).1 q) hMap)⟩

/-- The verified bounded LP optimizer supplies rational coordinates whose
thresholds include a minimum cut. Its output objective gives that cut's cost. -/
private theorem binary_pair_cut_lp_optimizes (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (blocks : List (Finset G.GadgetVertex)) (s t : G.GadgetVertex)
    (hs : ∀ B ∈ blocks, s ∉ B) (hst : s ≠ t) :
    let lp := listedPairCutLP G x blocks s t
    ∃ values : List ℚ, binaryBoundedLPOptimizer.computes (listedLPWord lp) (values.flatMap ratWord) ∧
      let y := fun v => pairCutAssignment G values (.inl v)
      ∃ v : G.GadgetVertex, let Y := cutLevel y univ (y v)
        MinimumPairCut blocks (G.gadgetObjective x) s t Y ∧ G.gadgetObjective x Y = -listedDot lp.1 values := by
  obtain ⟨values, hOpt, hRun⟩ := binary_bounded_lp_optimizer_computes (listedPairCutLP G x blocks s t)
    (listed_pair_cut_lp_rectangular G x blocks s t) (listed_pair_cut_lp_bounded G x blocks s t)
    (listed_pair_cut_lp_has_point G x hx blocks s t hs hst)
  exact ⟨values, hRun, listed_pair_cut_lp_optimum_cut G x hx blocks s t values hOpt⟩

end BoundedWeights.ExactLP
