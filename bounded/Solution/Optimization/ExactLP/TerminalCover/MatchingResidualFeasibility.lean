module

public import Solution.Optimization.ExactLP.TerminalCover.MatchingResidualEncoding
import all Solution.Optimization.ExactLP.Separation.GadgetSearchEncoding
import all Solution.Optimization.ExactLP.Slack.ObjectiveCoordinateEncoding
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualEncoding
import all Solution.Optimization.ExactLP.TerminalCover.MatchingOddCutSearch
import all Solution.Optimization.ExactLP.TerminalCover.MatchingPeeling
import Solution.Optimization.ExactLP.Imports

/-! # A feasibility checker for unnormalized perfect-matching residuals -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

noncomputable section
open Classical

private theorem scaled_perfect_matching_iff_constraints {V E : Type*} [Fintype E]
    (ends : E → V × V) (z : Option E → ℚ) :
    ScaledPerfectMatching ends z ↔
      (0 ≤ z none ∧ ∀ e, 0 ≤ z (some e)) ∧
      (∀ v, ∑ e ∈ matchingCut ends {v}, z (some e) = z none) ∧
      ∀ U : Finset V, Odd U.card → z none ≤ ∑ e ∈ matchingCut ends U, z (some e) := by
  constructor
  · intro hz
    refine ⟨⟨hz.nonneg none, fun e => hz.nonneg (some (.inl e))⟩, hz.degree, fun U hU => ?_⟩
    have h := hz.nonneg (some (.inr ⟨U, hU⟩))
    rwa [matching_cone_odd_row, sub_nonneg] at h
  · rintro ⟨⟨hm, he⟩, hd, hc⟩
    refine ⟨fun row => ?_, hd⟩
    rcases row with _ | (e | ⟨U, hU⟩)
    · exact hm
    · exact he e
    · rw [matching_cone_odd_row, sub_nonneg]
      exact hc U hU

private theorem positive_residual_feasible_iff_odd_cuts {V E : Type*} [Fintype E]
    (ends : E → V × V) (z : Option E → ℚ) (hm : 0 < z none) (he : ∀ e, 0 ≤ z (some e))
    (hd : ∀ v, ∑ e ∈ matchingCut ends {v}, z (some e) = z none) :
    ScaledPerfectMatching ends z ↔
      ∀ U : Finset V, Odd U.card → 1 ≤ matchingCutMass ends (fun e => z (some e) / z none) U := by
  rw [scaled_perfect_matching_iff_constraints]
  simp only [hm.le, he, hd, true_and, implies_true]
  apply forall_congr'
  intro U
  apply imp_congr_right
  intro _
  rw [matchingCutMass, ← sum_div, le_div_iff₀ hm, one_mul]

private def canonicalRationalNonnegMachine : PolyMachine :=
  composePolyMachines headBitMachine complementBinaryWordMachine

private theorem canonical_rational_nonneg_machine_computes (q : ℚ) :
    canonicalRationalNonnegMachine.computes (ratWord q) [decide (0 ≤ q)] := by
  have hHead : headBitMachine.computes (ratWord q) [decide (q.num < 0)] :=
    head_bit_machine_computes _ _
  have hFlip := complement_binary_word_machine_computes [decide (q.num < 0)]
  have hFlag : (!decide (q.num < 0)) = decide (0 ≤ q) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_lt, Rat.num_nonneg]
  simp only [List.map_cons, List.map_nil, hFlag] at hFlip
  exact compose_poly_machines_computes _ _ _ _ _ hHead hFlip

private def matchingResidualCoordinate {m : ℕ} (i : Fin (m + 1)) : Option (Fin m) :=
  Fin.cases none (fun e => some e) i

private def matchingResidualNonnegFlags (G : Instance) (z : Option (Fin G.m) → ℚ) : Word :=
  List.ofFn (fun i : Fin (G.m + 1) => decide (0 ≤ z (matchingResidualCoordinate i)))

private def matchingResidualNonnegFlagsMachine : PolyMachine :=
  let count := composePolyMachines keepFrameContextMachine matchingGraphLinkCountMachine
  let mass := composePolyMachines (composePolyMachines takeFramePayloadMachine keepFrameContextMachine)
    canonicalRationalNonnegMachine
  let weights := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let labels := composePolyMachines (pairOutputMachine count weights) (mapRationalPrefixMachine canonicalRationalNonnegMachine)
  concatenateOutputsMachine mass labels

private theorem matching_residual_nonneg_flags_machine_computes (G : Instance) (z : Option (Fin G.m) → ℚ) :
    matchingResidualNonnegFlagsMachine.computes (matchingResidualInputWord G z) (matchingResidualNonnegFlags G z) := by
  let x : Point G := fun e => z (some e)
  let rows := List.ofFn x
  let fields := slackContextWord (ratWord (z none)) (pointWord x)
  let flags := fun q : ℚ => [decide (0 ≤ q)]
  have hGraph := keep_frame_context_machine_computes (graphWord G) fields
  have hCount := compose_poly_machines_computes _ _ _ _ _ hGraph (matching_graph_link_count_machine_computes G)
  have hFields := take_frame_payload_computes (graphWord G) fields
  have hMass := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hFields (keep_frame_context_machine_computes (ratWord (z none)) (pointWord x)))
    (canonical_rational_nonneg_machine_computes (z none))
  have hWeights := compose_poly_machines_computes _ _ _ _ _ hFields
    (take_frame_payload_computes (ratWord (z none)) (pointWord x))
  have hMap := map_rational_prefix_machine_computes canonicalRationalNonnegMachine flags
    canonical_rational_nonneg_machine_computes rows []
  simp only [List.append_nil, rows, List.length_ofFn] at hMap
  have hLabels := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hCount hWeights) hMap
  have h := concatenate_outputs_machine_computes hMass hLabels
  have hWire : [decide (0 ≤ z none)] ++ rows.flatMap flags = matchingResidualNonnegFlags G z := by
    rw [List.singleton_append, matchingResidualNonnegFlags, List.ofFn_succ]
    simp only [flags, rows, ← List.map_eq_flatMap, List.map_ofFn]
    congr 1
  rw [hWire] at h
  exact h

private def matchingResidualNonnegMachine : PolyMachine :=
  composePolyMachines matchingResidualNonnegFlagsMachine allWordMachine

private theorem matching_residual_nonneg_machine_computes (G : Instance) (z : Option (Fin G.m) → ℚ) :
    matchingResidualNonnegMachine.computes (matchingResidualInputWord G z)
      [decide (0 ≤ z none ∧ ∀ e, 0 ≤ z (some e))] := by
  have hAll := all_word_machine_computes (matchingResidualNonnegFlags G z)
  have hFlag : (matchingResidualNonnegFlags G z).all id = decide (0 ≤ z none ∧ ∀ e, 0 ≤ z (some e)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [matchingResidualNonnegFlags, List.all_eq_true, List.mem_ofFn, id_eq, decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨of_decide_eq_true (h _ ⟨0, rfl⟩), fun e => of_decide_eq_true (h _ ⟨e.succ, rfl⟩)⟩
    · rintro h _ ⟨i, rfl⟩
      refine Fin.cases ?_ (fun e => ?_) i
      · exact decide_eq_true h.1
      · exact decide_eq_true (h.2 e)
  rw [hFlag] at hAll
  exact compose_poly_machines_computes _ _ _ _ _ (matching_residual_nonneg_flags_machine_computes G z) hAll

private def matchingResidualPositiveMassMachine : PolyMachine :=
  let mass := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  composePolyMachines (composePolyMachines mass (addWordPrefixMachine (ratWord 0))) rationalLessMachine

private theorem matching_residual_positive_mass_machine_computes (G : Instance) (z : Option (Fin G.m) → ℚ) :
    matchingResidualPositiveMassMachine.computes (matchingResidualInputWord G z) [decide (0 < z none)] := by
  let point := pointWord (G := G) (fun e => z (some e))
  let residual := slackContextWord (ratWord (z none)) point
  have hMass := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes (graphWord G) residual)
    (keep_frame_context_machine_computes (ratWord (z none)) point)
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hMass (add_word_prefix_machine_computes (ratWord 0) (ratWord (z none))))
    (rational_less_machine_computes 0 (z none))

private def matchingResidualOddCutAcceptMachine : PolyMachine :=
  let search := composePolyMachines matchingResidualNormalizeMachine matchingOddCutSearchMachine
  composePolyMachines (composePolyMachines search headBitMachine) complementBinaryWordMachine

private theorem matching_residual_odd_cut_accept_machine_computes {n m : ℕ} (hn : 2 ≤ n) (hEven : Even n)
    (ends : Fin m → Fin n × Fin n) (hEnds : ∀ e, (ends e).1 ≠ (ends e).2)
    (z : Option (Fin m) → ℚ) (hPos : 0 < z none) (he : ∀ e, 0 ≤ z (some e))
    (hd : ∀ v, ∑ e ∈ matchingCut ends {v}, z (some e) = z none) :
    let G := matchingCutInstance hn ends hEnds
    matchingResidualOddCutAcceptMachine.computes (matchingResidualInputWord G z)
      [decide (ScaledPerfectMatching ends z)] := by
  let G := matchingCutInstance hn ends hEnds
  let x : Point G := fun e => z (some e) / z none
  have hNormal := matching_residual_normalize_machine_computes G z hPos.ne'
  let hIff := positive_residual_feasible_iff_odd_cuts ends z hPos he hd
  have finish (found : Bool) (tail : Word)
      (hSearch : matchingOddCutSearchMachine.computes (matchingOddCutParameters G x) (found :: tail))
      (hFlag : (!found) = decide (ScaledPerfectMatching ends z)) :
      matchingResidualOddCutAcceptMachine.computes (matchingResidualInputWord G z)
        [decide (ScaledPerfectMatching ends z)] := by
    have h := complement_binary_word_machine_computes [found]
    simp only [List.map_cons, List.map_nil, hFlag] at h
    exact compose_poly_machines_computes _ _ _ _ _
      (compose_poly_machines_computes _ _ _ _ _ (compose_poly_machines_computes _ _ _ _ _ hNormal hSearch)
        (head_bit_machine_computes found tail)) h
  rcases matching_odd_cut_search_machine_computes hn hEven ends hEnds x
    (fun e => div_nonneg (he e) hPos.le) with h | ⟨U, hOdd, hCut, h⟩
  · exact finish false [] h.2 (decide_eq_true (hIff.mpr h.1)).symm
  · have hBad : ¬ ScaledPerfectMatching ends z := fun hz => hCut.not_ge (hIff.mp hz U hOdd)
    exact finish true _ h (decide_eq_false hBad).symm

private def residualAcceptWordMachine (flag : Bool) : PolyMachine :=
  mapWordMachine (fun _ => []) [flag]

private def matchingResidualNonnegativeFeasibilityMachine : PolyMachine :=
  let input := mapWordMachine (fun b => [b]) []
  composePolyMachines (pairOutputMachine matchingResidualPositiveMassMachine input)
    (branchPayloadMachine matchingResidualOddCutAcceptMachine (residualAcceptWordMachine true))

private def matchingResidualFeasibilityMachine : PolyMachine :=
  let input := mapWordMachine (fun b => [b]) []
  composePolyMachines (pairOutputMachine matchingResidualNonnegMachine input)
    (branchPayloadMachine matchingResidualNonnegativeFeasibilityMachine (residualAcceptWordMachine false))

/-- With the degree equations already established, test the remaining
constraints, including a residual whose total mass is zero. -/
private theorem matching_residual_feasibility_machine_computes {n m : ℕ} (hn : 2 ≤ n) (hEven : Even n)
    (ends : Fin m → Fin n × Fin n) (hEnds : ∀ e, (ends e).1 ≠ (ends e).2)
    (z : Option (Fin m) → ℚ) (hd : ∀ v, ∑ e ∈ matchingCut ends {v}, z (some e) = z none) :
    let G := matchingCutInstance hn ends hEnds
    matchingResidualFeasibilityMachine.computes (matchingResidualInputWord G z)
      [decide (ScaledPerfectMatching ends z)] := by
  let G := matchingCutInstance hn ends hEnds
  let packet := matchingResidualInputWord G z
  let output : Word := [decide (ScaledPerfectMatching ends z)]
  have hCopy : (mapWordMachine (fun b => [b]) []).computes packet packet := by
    simpa using map_word_machine_computes (fun b => [b]) [] packet
  have hTest := matching_residual_nonneg_machine_computes G z
  by_cases hN : 0 ≤ z none ∧ ∀ e, 0 ≤ z (some e)
  · rw [decide_eq_true hN] at hTest
    have hPositive := matching_residual_positive_mass_machine_computes G z
    have hRun : PolyMachine.computes
        (if decide (0 < z none) then matchingResidualOddCutAcceptMachine else residualAcceptWordMachine true)
        packet output := by
      by_cases hPos : 0 < z none
      · rw [ite_eq_left (decide_eq_true hPos)]
        exact matching_residual_odd_cut_accept_machine_computes hn hEven ends hEnds z hPos hN.2 hd
      · have hm : z none = 0 := le_antisymm (not_lt.mp hPos) hN.1
        have hGood : ScaledPerfectMatching ends z := (scaled_perfect_matching_iff_constraints ends z).mpr
          ⟨hN, hd, fun U _ => hm.symm ▸ sum_nonneg (fun e _ => hN.2 e)⟩
        simp only [decide_eq_false hPos, Bool.false_eq_true, ite_false, output, decide_eq_true hGood]
        exact constant_word_machine_computes packet [true]
    have hNonnegative := compose_poly_machines_computes _ _ _ _ _
      (pair_output_machine_computes _ _ _ _ _ hPositive hCopy)
      (branch_payload_machine_computes _ _ (decide (0 < z none)) packet output hRun)
    exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hTest hCopy)
      (branch_payload_machine_computes _ _ true packet output hNonnegative)
  · have hBad : ¬ ScaledPerfectMatching ends z :=
      fun h => hN ((scaled_perfect_matching_iff_constraints ends z).mp h).1
    rw [decide_eq_false hN] at hTest
    have hReject : (residualAcceptWordMachine false).computes packet output := by
      simp only [output, decide_eq_false hBad]
      exact constant_word_machine_computes packet [false]
    exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hTest hCopy)
      (branch_payload_machine_computes _ _ false packet output hReject)

end

end BoundedWeights.ExactLP
