module

public import Solution.Optimization.ExactLP.TerminalCover.MatchingResidualFeasibility
import all Solution.Optimization.ExactLP.Separation.ContractedOrdinaryCutLPEncoding
import all Solution.Optimization.ExactLP.Separation.GadgetSearchEncoding
import all Solution.Optimization.ExactLP.Slack.InputParsing
import all Solution.Optimization.ExactLP.TerminalCover.MatchingOddCutSearch
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualFeasibility
import all Solution.Optimization.ExactLP.TerminalCover.MatchingPeeling
import Solution.Optimization.ExactLP.Imports

/-! # Exact violated-row certificates for perfect-matching residuals -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

noncomputable section
open Classical

private def matchingSeparationReplyWord (G : Instance) : Option (MatchingConeRow (Fin G.n) (Fin G.m)) → Word
  | none => [false]
  | some none => [true, false] ++ natWord 0
  | some (some (.inl e)) => [true, false] ++ natWord (e.val + 1)
  | some (some (.inr U)) => [true, true] ++ ordinaryBlockMaskWord G U.val

private theorem matching_separation_reply_word_head (G : Instance)
    (reply : Option (MatchingConeRow (Fin G.n) (Fin G.m))) :
    ∃ tail, matchingSeparationReplyWord G reply = reply.isSome :: tail := by
  cases reply with
  | none => exact ⟨[], rfl⟩
  | some row =>
    rcases row with _ | (_ | _)
    all_goals exact ⟨_, rfl⟩

private def MatchingSeparationReply {V E : Type*} [Fintype E] (ends : E → V × V) (z : Option E → ℚ) :
    Option (MatchingConeRow V E) → Prop
  | none => ScaledPerfectMatching ends z
  | some row => matchingConeRows ends row z < 0

private def matchingNegativeCoordinateMachine : PolyMachine :=
  let flags := composePolyMachines matchingResidualNonnegFlagsMachine complementBinaryWordMachine
  let positions := composePolyMachines flags shoreInsideVertexWordsMachine
  composePolyMachines (composePolyMachines positions keepFrameContextMachine) (addWordPrefixMachine [true, false])

private def matchingCoordinateRow (G : Instance) (i : Fin (G.m + 1)) : MatchingConeRow (Fin G.n) (Fin G.m) :=
  (matchingResidualCoordinate i).map Sum.inl

private theorem matching_coordinate_reply_word (G : Instance) (i : Fin (G.m + 1)) :
    matchingSeparationReplyWord G (some (matchingCoordinateRow G i)) = [true, false] ++ natWord i.val := by
  refine Fin.cases ?_ (fun e => ?_) i <;> rfl

private theorem matching_coordinate_row_eval (G : Instance) (i : Fin (G.m + 1)) (z : Option (Fin G.m) → ℚ) :
    matchingConeRows G.link (matchingCoordinateRow G i) z = z (matchingResidualCoordinate i) := by
  refine Fin.cases ?_ (fun e => ?_) i <;> rfl

private theorem matching_read_first_position {n : ℕ} (positions : List (Fin n)) (h : positions ≠ []) :
    ∃ j ∈ positions, keepFrameContextMachine.computes (wordBatch (positions.map fun i => natWord i.val)) (natWord j.val) := by
  cases positions with
  | nil => exact (h rfl).elim
  | cons j rest =>
    refine ⟨j, List.mem_cons_self, ?_⟩
    rw [List.map_cons, word_batch_cons_eq_context]
    exact keep_frame_context_machine_computes (natWord j.val) (wordBatch (rest.map fun i : Fin n => natWord i.val))

set_option maxHeartbeats 750000 in
private theorem matching_negative_coordinate_machine_computes (G : Instance) (z : Option (Fin G.m) → ℚ)
    (hBad : ¬ (0 ≤ z none ∧ ∀ e, 0 ≤ z (some e))) :
    ∃ row : MatchingConeRow (Fin G.n) (Fin G.m), matchingConeRows G.link row z < 0 ∧
      matchingNegativeCoordinateMachine.computes (matchingResidualInputWord G z) (matchingSeparationReplyWord G (some row)) := by
  let negative := (univ : Finset (Fin (G.m + 1))).filter (fun i => z (matchingResidualCoordinate i) < 0)
  have hSome : ∃ i : Fin (G.m + 1), i ∈ negative := by
    by_contra! h
    have hGood (i : Fin (G.m + 1)) : 0 ≤ z (matchingResidualCoordinate i) :=
      le_of_not_gt fun hi => h i (mem_filter.mpr ⟨mem_univ _, hi⟩)
    exact hBad ⟨hGood 0, fun e => hGood e.succ⟩
  obtain ⟨i, hi⟩ := hSome
  have hiPos : i ∈ shoreInsidePositions negative := List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hi⟩
  obtain ⟨j, hjPos, hRead⟩ := matching_read_first_position (shoreInsidePositions negative) (List.ne_nil_of_mem hiPos)
  have hj : z (matchingResidualCoordinate j) < 0 :=
    (mem_filter.mp (of_decide_eq_true (List.mem_filter.mp hjPos).2)).2
  have hMask : (matchingResidualNonnegFlags G z).map not = vertexMask negative := by
    simp only [matchingResidualNonnegFlags, List.map_ofFn, vertexMask]
    congr 1
    funext k
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_le, negative, mem_filter,
      mem_univ, true_and]
  have hSign := complement_binary_word_machine_computes (matchingResidualNonnegFlags G z)
  rw [hMask] at hSign
  have hFlags := compose_poly_machines_computes _ _ _ _ _
    (matching_residual_nonneg_flags_machine_computes G z) hSign
  have hPositions := shore_inside_vertex_words_machine_computes negative
  have hRank := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hFlags hPositions) hRead
  have hReply : matchingNegativeCoordinateMachine.computes (matchingResidualInputWord G z) ([true, false] ++ natWord j.val) :=
    compose_poly_machines_computes _ _ _ _ _ hRank (add_word_prefix_machine_computes [true, false] (natWord j.val))
  exact ⟨matchingCoordinateRow G j, (matching_coordinate_row_eval G j z).symm ▸ hj,
    (matching_coordinate_reply_word G j).symm ▸ hReply⟩

private def matchingTagOddCutReplyMachine : PolyMachine :=
  let tail := pairOutputMachine headBitMachine dropHeadMachine
  composePolyMachines tail
    (branchPayloadMachine (addWordPrefixMachine [true, true]) (mapWordMachine (fun _ => []) [false]))

private theorem matching_tag_odd_cut_reply_machine_computes (found : Bool) (body : Word) :
    matchingTagOddCutReplyMachine.computes (found :: body) (if found then [true, true] ++ body else [false]) := by
  have hFields := pair_output_machine_computes _ _ _ _ _ (head_bit_machine_computes found body)
    (drop_head_machine_computes (found :: body))
  have hBranch := branch_payload_machine_computes (addWordPrefixMachine [true, true]) (mapWordMachine (fun _ => []) [false])
    found body (if found then [true, true] ++ body else [false]) (by
      cases found
      · exact constant_word_machine_computes body [false]
      · exact add_word_prefix_machine_computes [true, true] body)
  exact compose_poly_machines_computes _ _ _ _ _ hFields hBranch

private def matchingPositiveResidualSeparationMachine : PolyMachine :=
  composePolyMachines (composePolyMachines matchingResidualNormalizeMachine matchingOddCutSearchMachine)
    matchingTagOddCutReplyMachine

private theorem matching_positive_residual_separation_machine_computes {n m : ℕ} (hn : 2 ≤ n) (hEven : Even n)
    (ends : Fin m → Fin n × Fin n) (hEnds : ∀ e, (ends e).1 ≠ (ends e).2)
    (z : Option (Fin m) → ℚ) (hm : 0 < z none) (he : ∀ e, 0 ≤ z (some e))
    (hd : ∀ v, ∑ e ∈ matchingCut ends {v}, z (some e) = z none) :
    let G := matchingCutInstance hn ends hEnds
    ∃ reply, MatchingSeparationReply ends z reply ∧
      matchingPositiveResidualSeparationMachine.computes (matchingResidualInputWord G z) (matchingSeparationReplyWord G reply) := by
  let G := matchingCutInstance hn ends hEnds
  let x : Point G := fun e => z (some e) / z none
  have hNormalize := matching_residual_normalize_machine_computes G z hm.ne'
  rcases matching_odd_cut_search_machine_computes hn hEven ends hEnds x
    (fun e => div_nonneg (he e) hm.le) with h | ⟨U, hOdd, hCut, hRun⟩
  · refine ⟨none, (positive_residual_feasible_iff_odd_cuts ends z hm he hd).mpr h.1, ?_⟩
    exact compose_poly_machines_computes _ _ _ _ _ (compose_poly_machines_computes _ _ _ _ _ hNormalize h.2)
      (matching_tag_odd_cut_reply_machine_computes false [])
  · refine ⟨some (some (.inr ⟨U, hOdd⟩)), ?_, ?_⟩
    · change matchingConeRows ends (some (.inr ⟨U, hOdd⟩)) z < 0
      change (∑ e ∈ matchingCut ends U, z (some e) / z none) < 1 at hCut
      rw [← sum_div, div_lt_iff₀ hm, one_mul] at hCut
      rwa [matching_cone_odd_row, sub_neg]
    · exact compose_poly_machines_computes _ _ _ _ _ (compose_poly_machines_computes _ _ _ _ _ hNormalize hRun)
        (matching_tag_odd_cut_reply_machine_computes true (ordinaryBlockMaskWord G U))

private def matchingNonnegativeResidualSeparationMachine : PolyMachine :=
  let copy := mapWordMachine (fun b => [b]) []
  composePolyMachines (pairOutputMachine matchingResidualPositiveMassMachine copy)
    (branchPayloadMachine matchingPositiveResidualSeparationMachine (residualAcceptWordMachine false))

private def matchingResidualSeparationMachine : PolyMachine :=
  let copy := mapWordMachine (fun b => [b]) []
  composePolyMachines (pairOutputMachine matchingResidualNonnegMachine copy)
    (branchPayloadMachine matchingNonnegativeResidualSeparationMachine matchingNegativeCoordinateMachine)

/-- Separate a degree-preserving query in polynomial time, returning the
actual violated coordinate or odd cut when the residual is infeasible. -/
private theorem matching_residual_separation_machine_computes {n m : ℕ} (hn : 2 ≤ n) (hEven : Even n)
    (ends : Fin m → Fin n × Fin n) (hEnds : ∀ e, (ends e).1 ≠ (ends e).2)
    (z : Option (Fin m) → ℚ) (hd : ∀ v, ∑ e ∈ matchingCut ends {v}, z (some e) = z none) :
    let G := matchingCutInstance hn ends hEnds
    ∃ reply, MatchingSeparationReply ends z reply ∧
      matchingResidualSeparationMachine.computes (matchingResidualInputWord G z) (matchingSeparationReplyWord G reply) := by
  let G := matchingCutInstance hn ends hEnds
  let packet := matchingResidualInputWord G z
  have hCopy : (mapWordMachine (fun b => [b]) []).computes packet packet := by
    simpa using map_word_machine_computes (fun b => [b]) [] packet
  have hTest := matching_residual_nonneg_machine_computes G z
  by_cases hN : 0 ≤ z none ∧ ∀ e, 0 ≤ z (some e)
  · rw [decide_eq_true hN] at hTest
    have hMass := matching_residual_positive_mass_machine_computes G z
    have hNonneg : ∃ reply, MatchingSeparationReply ends z reply ∧
        matchingNonnegativeResidualSeparationMachine.computes packet (matchingSeparationReplyWord G reply) := by
      by_cases hPos : 0 < z none
      · rw [decide_eq_true hPos] at hMass
        obtain ⟨reply, hValid, hRun⟩ := matching_positive_residual_separation_machine_computes hn hEven ends hEnds z hPos hN.2 hd
        exact ⟨reply, hValid, compose_poly_machines_computes _ _ _ _ _
          (pair_output_machine_computes _ _ _ _ _ hMass hCopy)
          (branch_payload_machine_computes _ _ true packet _ hRun)⟩
      · rw [decide_eq_false hPos] at hMass
        have hz : z none = 0 := le_antisymm (not_lt.mp hPos) hN.1
        have hGood : ScaledPerfectMatching ends z := (scaled_perfect_matching_iff_constraints ends z).mpr
          ⟨hN, hd, fun U _ => hz.symm ▸ sum_nonneg (fun e _ => hN.2 e)⟩
        exact ⟨none, hGood, compose_poly_machines_computes _ _ _ _ _
          (pair_output_machine_computes _ _ _ _ _ hMass hCopy) (branch_payload_machine_computes _ _ false packet _
            (constant_word_machine_computes packet [false]))⟩
    obtain ⟨reply, hValid, hRun⟩ := hNonneg
    exact ⟨reply, hValid, compose_poly_machines_computes _ _ _ _ _
      (pair_output_machine_computes _ _ _ _ _ hTest hCopy) (branch_payload_machine_computes _ _ true packet _ hRun)⟩
  · rw [decide_eq_false hN] at hTest
    obtain ⟨row, hViolation, hRun⟩ := matching_negative_coordinate_machine_computes G z hN
    exact ⟨some row, hViolation, compose_poly_machines_computes _ _ _ _ _
      (pair_output_machine_computes _ _ _ _ _ hTest hCopy) (branch_payload_machine_computes _ _ false packet _ hRun)⟩

end

end BoundedWeights.ExactLP
