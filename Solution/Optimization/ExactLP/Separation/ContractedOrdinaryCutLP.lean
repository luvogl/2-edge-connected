module

public import Solution.Optimization.ExactLP.Separation.OrdinaryCutLP
import all Solution.Optimization.ExactLP.Separation.OrdinaryCutLP
import all Solution.Optimization.ExactLP.Separation.OrdinaryCutRelaxation
import all Solution.Optimization.ExactLP.Separation.OddCuts
import all Solution.Optimization.ExactLP.Separation.PairCutSparseEncoding
import all Solution.Optimization.ExactLP.Slack.OptimizationReduction

/-! # A minimum-cut LP with equality constraints for contracted blocks -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private def ordinaryBlockRow (G : Instance) (B : Shore G) (u v : Fin G.n) : PairCutSparseAddresses :=
  ⟨0, if u ∈ B ∧ v ∈ B then u.val else G.n, if u ∈ B ∧ v ∈ B then v.val else G.n, G.f + G.m, G.f + G.m⟩

private def ordinaryBlockRows (G : Instance) (B : Shore G) : List (ℚ × List ℚ) :=
  (List.finRange G.n).flatMap (fun u =>
    (List.finRange G.n).map (fun v => ordinaryCutListedRow G (ordinaryBlockRow G B u v)))

private def ordinaryContractedCutLP (G : Instance) (x : Point G) (s t : Fin G.n) (blocks : List (Shore G)) :
    ListedRationalLP :=
  let lp := ordinaryCutLP G x s t
  (lp.1, lp.2 ++ blocks.flatMap (ordinaryBlockRows G))

private theorem ordinary_block_row_length (G : Instance) (B : Shore G) :
    (ordinaryBlockRows G B).length = G.n * G.n := by
  simp [ordinaryBlockRows, List.length_flatMap, List.map_const']

private theorem ordinary_blocks_row_count (G : Instance) (blocks : List (Shore G)) :
    (blocks.flatMap (ordinaryBlockRows G)).length = blocks.length * (G.n * G.n) := by
  simp [List.length_flatMap, ordinary_block_row_length, List.map_const']

private theorem ordinary_block_row_eval (G : Instance) (B : Shore G) (u v : Fin G.n)
    (y : Fin G.n → ℚ) (d : Edge G → ℚ) :
    listedDot (ordinaryCutListedRow G (ordinaryBlockRow G B u v)).2 (ordinaryCutAssignment G y d) =
      (if u ∈ B ∧ v ∈ B then y u - y v else 0) := by
  rw [ordinary_cut_row_dot]
  by_cases h : u ∈ B ∧ v ∈ B <;>
    simp [ordinaryBlockRow, h, value_at_fin, value_at_end]

private theorem ordinary_contracted_cut_feasible_base (G : Instance) (x : Point G) (s t : Fin G.n)
    (blocks : List (Shore G)) (values : List ℚ)
    (hv : ListedLPFeasible (ordinaryContractedCutLP G x s t blocks) values) :
    ListedLPFeasible (ordinaryCutLP G x s t) values :=
  ⟨hv.1, fun row hr => hv.2 row (List.mem_append_left _ hr)⟩

private theorem ordinary_contracted_cut_feasible_iff (G : Instance) (x : Point G) (s t : Fin G.n)
    (blocks : List (Shore G)) (y : Fin G.n → ℚ) (d : Edge G → ℚ) :
    ListedLPFeasible (ordinaryContractedCutLP G x s t blocks) (ordinaryCutAssignment G y d) ↔
      OrdinaryCutCoordinates G s t y d ∧ ConstantOnCutBlocks G blocks y := by
  let values := ordinaryCutAssignment G y d
  let lp := ordinaryCutLP G x s t
  have hBlock : (∀ row ∈ blocks.flatMap (ordinaryBlockRows G), row.1 ≤ listedDot row.2 values) ↔
      ConstantOnCutBlocks G blocks y := by
    simp only [ordinaryBlockRows, List.forall_mem_flatMap, List.forall_mem_map, List.mem_finRange,
      forall_true_left, values, ordinary_block_row_eval]
    change (∀ B ∈ blocks, ∀ u v : Fin G.n, (0 : ℚ) ≤
      (if u ∈ B ∧ v ∈ B then y u - y v else 0)) ↔ _
    constructor
    · intro h B hB u hu v hv
      have huv := h B hB u v
      have hvu := h B hB v u
      simp only [hu, hv, and_self, ite_true, sub_nonneg] at huv hvu
      exact le_antisymm hvu huv
    · intro h B hB u v
      by_cases huv : u ∈ B ∧ v ∈ B
      · simp [huv, h B hB u huv.1 v huv.2]
      · simp [huv]
  change (values.length = lp.1.length ∧
    ∀ row ∈ lp.2 ++ blocks.flatMap (ordinaryBlockRows G), row.1 ≤ listedDot row.2 values) ↔ _
  simp only [List.forall_mem_append, ← and_assoc]
  exact and_congr (ordinary_cut_lp_feasible_iff G x s t y d) hBlock

private theorem ordinary_contracted_cut_rectangular (G : Instance) (x : Point G) (s t : Fin G.n)
    (blocks : List (Shore G)) : ListedLPRectangular (ordinaryContractedCutLP G x s t blocks) := by
  intro row hr
  rcases List.mem_append.mp hr with hBase | hBlocks
  · exact ordinary_cut_lp_rectangular G x s t row hBase
  · obtain ⟨B, _, hB⟩ := List.mem_flatMap.mp hBlocks
    obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hB
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
    simp only [ordinaryContractedCutLP, ordinaryCutLP, ordinaryCutListedRow, ordinaryCutObjective, differenceCoefficients,
      List.length_append, List.length_replicate, List.length_ofFn]

private theorem ordinary_contracted_cut_bounded (G : Instance) (x : Point G) (s t : Fin G.n)
    (blocks : List (Shore G)) : ListedLPBounded (ordinaryContractedCutLP G x s t blocks) := by
  obtain ⟨bound, hBound⟩ := ordinary_cut_lp_bounded G x s t
  exact ⟨bound, fun values hv => hBound values (ordinary_contracted_cut_feasible_base G x s t blocks values hv)⟩

private theorem ordinary_contracted_cut_feasible (G : Instance) (x : Point G) (s t : Fin G.n) (hne : s ≠ t)
    (blocks : List (Shore G)) (hs : ∀ B ∈ blocks, s ∉ B) :
    ∃ values, ListedLPFeasible (ordinaryContractedCutLP G x s t blocks) values := by
  let U : Shore G := {s}
  let y := cutIndicator U
  let d := fun e => |ordinaryEdgeGap G y e|
  have hU : respectsContractions blocks U := by
    intro B hB
    right
    intro v hv
    exact mem_cutComplement.mpr (fun hU => hs B hB (mem_singleton.mp hU ▸ hv))
  have hCut := ordinary_cut_indicator_coordinates G x U (mem_singleton_self s)
    (fun ht => hne (mem_singleton.mp ht).symm)
  exact ⟨_, (ordinary_contracted_cut_feasible_iff G x s t blocks y d).mpr
    ⟨hCut.1, cut_indicator_constant_on_blocks G blocks U hU⟩⟩

private theorem ordinary_contracted_cut_optimal_shore (G : Instance) (x : Point G) (hx : ∀ e, 0 ≤ x e)
    (s t : Fin G.n) (blocks : List (Shore G)) (values : List ℚ)
    (hOpt : ListedLPOptimal (ordinaryContractedCutLP G x s t blocks) values) :
    let U := cutLevel (ordinaryAssignmentVertex G values) univ 1
    MinimumPairCut blocks (ordinaryCutValue G x) s t U ∧
      ordinaryCutValue G x U = -listedDot (ordinaryCutObjective G x) values := by
  have hLength : values.length = G.n + (G.f + G.m) := by
    simpa only [ordinaryContractedCutLP, ordinaryCutLP, ordinaryCutObjective,
      List.length_append, List.length_replicate, List.length_ofFn] using hOpt.1.1
  let y := ordinaryAssignmentVertex G values
  let d := ordinaryAssignmentEdge G values
  have hAssignment := ordinary_cut_assignment_of_values G values hLength
  have hCoords := (ordinary_contracted_cut_feasible_iff G x s t blocks y d).mp (hAssignment.symm ▸ hOpt.1)
  have hCost : listedDot (ordinaryCutObjective G x) values = -ordinaryFractionalCost G x d := by
    rw [← hAssignment, ordinary_cut_lp_objective]
  have hMin (z : Fin G.n → ℚ) (f : Edge G → ℚ) (h : OrdinaryCutCoordinates G s t z f)
      (hBlocks : ConstantOnCutBlocks G blocks z) :
      ordinaryFractionalCost G x d ≤ ordinaryFractionalCost G x f := by
    have hLe := hOpt.2 _ ((ordinary_contracted_cut_feasible_iff G x s t blocks z f).mpr ⟨h, hBlocks⟩)
    change listedDot (ordinaryCutObjective G x) (ordinaryCutAssignment G z f) ≤
      listedDot (ordinaryCutObjective G x) values at hLe
    rwa [ordinary_cut_lp_objective, hCost, neg_le_neg_iff] at hLe
  simpa only [hCost, neg_neg] using ordinary_optimal_top_cut_with_blocks G x blocks hx hCoords.1 hCoords.2 hMin

end BoundedWeights.ExactLP
