module

public import Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionLPEncoding
import all Solution.Optimization.ExactLP.Machines.BinaryArithmetic
import all Solution.Optimization.ExactLP.Slack.ObjectiveCoordinateEncoding
import all Solution.Optimization.ExactLP.Slack.ShorePruning
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionBounds
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionLPEncoding
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualEncoding
import all Solution.Optimization.ExactLP.WordEncoding
import Solution.Optimization.ExactLP.Imports

/-! # Classifying the direction returned by the bounded LP -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

noncomputable section

private def matchingRationalIsZeroMachine : PolyMachine :=
  let size := composePolyMachines rationalNumeratorMachine (composePolyMachines unaryLengthMachine countFlagsMachine)
  composePolyMachines (pairOutputMachine size (mapWordMachine (fun _ => []) (natWord 0))) natEqualityMachine

private theorem matching_rational_is_zero_machine_computes (q : ℚ) :
    matchingRationalIsZeroMachine.computes (ratWord q) [decide (q = 0)] := by
  let bits := rationalNumeratorBits q
  have hNum := rational_numerator_machine_computes q []
  rw [List.append_nil] at hNum
  have hSize := compose_poly_machines_computes _ _ _ _ _ hNum (compose_poly_machines_computes _ _ _ _ _
    (unary_length_machine_computes bits) (count_unary_nat_word_machine_computes bits.length))
  have hTest := nat_equality_machine_computes bits.length 0
  have hBit : decide (bits.length = 0) = decide (q = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bits, rationalNumeratorBits, encode_nat_length, decide_eq_true_eq,
      Nat.size_eq_zero, Int.natAbs_eq_zero, Rat.num_eq_zero]
  rw [hBit] at hTest
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hSize (constant_word_machine_computes (ratWord q) (natWord 0))) hTest

private def matchingDirectionZeroFlagsMachine : PolyMachine :=
  mapRationalPrefixMachine matchingRationalIsZeroMachine

private theorem matching_direction_zero_flags_machine_computes (G : Instance) (x : Point G) :
    matchingDirectionZeroFlagsMachine.computes (slackContextWord (unaryNatWord G.m) (pointWord x))
      (List.ofFn fun i => decide (x i = 0)) := by
  have h := map_rational_prefix_machine_computes matchingRationalIsZeroMachine (fun q => [decide (q = 0)])
    matching_rational_is_zero_machine_computes (List.ofFn x) []
  simpa only [matchingDirectionZeroFlagsMachine, List.append_nil, List.length_ofFn, ← List.map_eq_flatMap,
    List.map_ofFn, Function.comp_def, pointWord] using h

private def matchingDirectionIsZeroMachine : PolyMachine :=
  composePolyMachines matchingDirectionZeroFlagsMachine allWordMachine

private theorem matching_direction_is_zero_machine_computes (G : Instance) (x : Point G) :
    matchingDirectionIsZeroMachine.computes (slackContextWord (unaryNatWord G.m) (pointWord x)) [decide (x = 0)] := by
  let flags := List.ofFn fun i => decide (x i = 0)
  have hAll : flags.all id = decide (x = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [flags, List.all_eq_true, List.mem_ofFn, forall_exists_index, id_eq, decide_eq_true_eq]
    constructor
    · intro h
      funext i
      exact decide_eq_true_eq.mp (h _ i rfl)
    · intro h _ i hi
      rw [← hi]
      exact decide_eq_true (show x i = 0 from congrFun h i)
  have hRun := all_word_machine_computes flags
  rw [hAll] at hRun
  exact compose_poly_machines_computes _ _ _ _ _ (matching_direction_zero_flags_machine_computes G x) hRun

private def matchingClassifiedDirectionMachine : PolyMachine :=
  let columns := composePolyMachines keepFrameContextMachine matchingGraphLinkCountMachine
  let assignment := pairOutputMachine columns matchingDirectionSearchMachine
  composePolyMachines assignment (pairOutputMachine matchingDirectionIsZeroMachine takeFramePayloadMachine)

private theorem matching_search_direction_grid (G : Instance) (x : Point G) :
    ∃ K, MatchingDirectionGrid (matchingResidual 0 x) ((pointWord x).length + 5) K := by
  apply matching_direction_grid_of_wire_length
  rw [Fintype.sum_option]
  change (ratWord (0 : ℚ)).length + (∑ e, (ratWord (x e)).length) ≤ (pointWord x).length + 5
  rw [← matching_point_wire_length G x, show (ratWord (0 : ℚ)).length = 5 by decide]
  exact (Nat.add_comm _ _).le

/-- The flag detects exhaustion of the direction space. The direction's
length is bounded using just the graph and the known rows. -/
private theorem matching_classified_direction_machine_computes (G : Instance)
    (known : List (MatchingConeRow (Fin G.n) (Fin G.m))) :
    ∃ x : Point G,
      matchingClassifiedDirectionMachine.computes (matchingDirectionSearchWord G known)
        (slackContextWord [decide (x = 0)] (pointWord x)) ∧
      MatchingDegreeDirection G.link (matchingResidual 0 x) ∧
      matchingResidual 0 x ∈ matchingKnownDirections G.link known ∧
      (x = 0 → ∀ d ∈ matchingKnownDirections G.link known, MatchingDegreeDirection G.link d → d = 0) ∧
      (pointWord x).length ≤ (polyMachineOutputBound matchingDirectionSearchMachine).eval (matchingDirectionSearchWord G known).length ∧
      (∃ K, MatchingDirectionGrid (matchingResidual 0 x) ((pointWord x).length + 5) K) := by
  obtain ⟨x, hFind, hd, hKnown, hUnique⟩ := matching_direction_search_machine_computes G known
  have hColumns := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (graphWord G) (matchingDirectionKnownRowsWord G known))
    (matching_graph_link_count_machine_computes G)
  have hPair := pair_output_machine_computes _ _ _ _ _ hColumns hFind
  have hClassify := pair_output_machine_computes _ _ _ _ _ (matching_direction_is_zero_machine_computes G x)
    (take_frame_payload_computes (unaryNatWord G.m) (pointWord x))
  exact ⟨x, compose_poly_machines_computes _ _ _ _ _ hPair hClassify, hd, hKnown, hUnique,
    poly_machine_output_length _ _ _ hFind, matching_search_direction_grid G x⟩

end

end BoundedWeights.ExactLP
