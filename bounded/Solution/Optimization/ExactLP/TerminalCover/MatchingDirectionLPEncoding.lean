module

public import Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionRows
import all Solution.Optimization.ExactLP.Separation.CutCrossingEncoding
import all Solution.Optimization.ExactLP.Separation.ContractedOrdinaryCutLPEncoding
import all Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Slack.NormalizationEncoding
import all Solution.Optimization.ExactLP.Slack.ObjectiveCoordinateEncoding
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionLP
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionRows
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualEncoding
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualSeparation
import all Solution.Optimization.ExactLP.WordEncoding
import Solution.Optimization.ExactLP.Imports

/-! # Assembling the bounded LP from the encoded graph and recorded rows -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

noncomputable section

private def matchingDirectionKnownRowsWord (G : Instance) (known : List (MatchingConeRow (Fin G.n) (Fin G.m))) : Word :=
  wordBatch (known.map fun r => matchingSeparationReplyWord G (some r))

private def matchingDirectionSearchWord (G : Instance) (known : List (MatchingConeRow (Fin G.n) (Fin G.m))) : Word :=
  slackContextWord (graphWord G) (matchingDirectionKnownRowsWord G known)

private theorem matching_direction_row_word_length (G : Instance) (r : MatchingConeRow (Fin G.n) (Fin G.m)) :
    (matchingSeparationReplyWord G (some r)).length ≤ 3 * G.n + 2 * G.m.size + 3 := by
  rcases r with _ | (e | ⟨U, hU⟩)
  · simp only [matchingSeparationReplyWord, List.length_append, List.length_cons, List.length_nil,
      nat_word_length, Nat.size_zero]
    omega
  · simp only [matchingSeparationReplyWord, List.length_append, List.length_cons, List.length_nil, nat_word_length]
    have hSize := Nat.size_le_size (show e.val + 1 ≤ G.m from e.isLt)
    omega
  · have hMask : (ordinaryBlockMaskWord G U).length = 3 * G.n := by
      simp only [ordinaryBlockMaskWord, wordBatch, List.length_flatMap, List.map_ofFn, Function.comp_def,
        batch_entry_word_length, List.length_cons, List.length_nil, List.ofFn_const, List.sum_replicate, nsmul_eq_mul]
      exact Nat.mul_comm _ _
    simp only [matchingSeparationReplyWord, List.length_append, List.length_cons, List.length_nil, hMask]
    omega

private theorem matching_direction_search_word_length (G : Instance)
    (known : List (MatchingConeRow (Fin G.n) (Fin G.m))) :
    (matchingDirectionSearchWord G known).length ≤
      2 * (graphWord G).length + 1 + known.length * (6 * G.n + 4 * G.m.size + 7) := by
  let width := 6 * G.n + 4 * G.m.size + 7
  have hBatch : (matchingDirectionKnownRowsWord G known).length ≤ known.length * width := by
    induction known with
    | nil => simp [matchingDirectionKnownRowsWord, wordBatch]
    | cons row rows ih =>
      simp only [matchingDirectionKnownRowsWord, List.map_cons, wordBatch, List.flatMap_cons, List.length_append,
        List.length_cons, Nat.succ_mul, batch_entry_word_length] at ih ⊢
      have hRow := matching_direction_row_word_length G row
      dsimp only [width] at ih ⊢
      omega
  rw [matchingDirectionSearchWord, slack_context_word_length]
  exact add_le_add le_rfl hBatch

private def matchingDirectionVertexCountMachine : PolyMachine :=
  composePolyMachines (composePolyMachines keepFrameContextMachine graphUnaryDimensionsMachine) keepFrameContextMachine

private theorem matching_direction_vertex_count_machine_computes (G : Instance)
    (known : List (MatchingConeRow (Fin G.n) (Fin G.m))) :
    matchingDirectionVertexCountMachine.computes (matchingDirectionSearchWord G known) (unaryNatWord G.n) :=
  compose_poly_machines_computes _ _ _ _ _ (compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (graphWord G) (matchingDirectionKnownRowsWord G known))
    (graph_unary_dimensions_machine_computes G))
    (keep_frame_context_machine_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord G.f) (unaryNatWord G.m)))

private def matchingDirectionEquationCountMachine : PolyMachine :=
  let countKnown := composePolyMachines takeFramePayloadMachine (batchMachine (mapWordMachine (fun _ => []) [true]))
  unarySumMachine matchingDirectionVertexCountMachine countKnown

private theorem matching_direction_equation_count_machine_computes (G : Instance)
    (known : List (MatchingConeRow (Fin G.n) (Fin G.m))) :
    matchingDirectionEquationCountMachine.computes (matchingDirectionSearchWord G known) (unaryNatWord (G.n + known.length)) := by
  have hBatch := batch_machine_on_entries (mapWordMachine (fun _ => []) [true]) known
    (fun r => matchingSeparationReplyWord G (some r)) (fun _ => [true])
    (fun r _ => constant_word_machine_computes (matchingSeparationReplyWord G (some r)) [true])
  have hLength : known.flatMap (fun _ => [true]) = unaryNatWord known.length := by
    rw [← List.map_eq_flatMap, List.map_const']
    rfl
  rw [hLength] at hBatch
  exact unary_sum_machine_computes (matching_direction_vertex_count_machine_computes G known)
    (compose_poly_machines_computes _ _ _ _ _
      (take_frame_payload_computes (graphWord G) (matchingDirectionKnownRowsWord G known)) hBatch)

private def matchingDirectionPositiveEquationsMachine : PolyMachine :=
  let degree := composePolyMachines (pairOutputMachine matchingDirectionVertexCountMachine keepFrameContextMachine)
    (unaryIndexedBatchMachine matchingDirectionDegreeRowMachine)
  let known := composePolyMachines frameBatchWithContextMachine (batchMachine matchingDirectionKnownRowMachine)
  concatenateOutputsMachine degree known

private theorem matching_direction_positive_equations_machine_computes (G : Instance)
    (known : List (MatchingConeRow (Fin G.n) (Fin G.m))) :
    matchingDirectionPositiveEquationsMachine.computes (matchingDirectionSearchWord G known)
      ((matchingDirectionEquationRows G.link known).flatMap fun c => encodeListedLPRow (0, c)) := by
  have hDegrees := unary_indexed_batch_machine_computes matchingDirectionDegreeRowMachine G.n (graphWord G)
    (fun v => encodeListedLPRow (0, matchingDirectionCutCoefficients G.link {v}))
    (matching_direction_degree_row_machine_computes G)
  have hDegree := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (matching_direction_vertex_count_machine_computes G known)
      (keep_frame_context_machine_computes (graphWord G) (matchingDirectionKnownRowsWord G known))) hDegrees
  have hContexts := frame_batch_with_context_machine_computes (graphWord G)
    (known.map fun r => matchingSeparationReplyWord G (some r))
  simp only [List.map_map, Function.comp_def] at hContexts
  have hBatch := batch_machine_on_entries matchingDirectionKnownRowMachine known
    (fun r => slackContextWord (graphWord G) (matchingSeparationReplyWord G (some r)))
    (fun r => encodeListedLPRow (0, matchingDirectionRowCoefficients G.link r))
    (fun r _ => matching_direction_known_row_machine_computes G r)
  have hKnown := compose_poly_machines_computes _ _ _ _ _ hContexts hBatch
  simpa only [matchingDirectionPositiveEquationsMachine, matchingDirectionSearchWord, matchingDirectionKnownRowsWord,
    matchingDirectionEquationRows, List.flatMap_append, List.ofFn_eq_map, List.flatMap_map, Function.comp_def] using
    concatenate_outputs_machine_computes hDegree hKnown

private def matchingDirectionLPEncoder : PolyMachine :=
  let columns := composePolyMachines keepFrameContextMachine matchingGraphLinkCountMachine
  let equations := matchingDirectionEquationCountMachine
  let rows := unarySumMachine (unarySumMachine columns columns) (unarySumMachine equations equations)
  let header := concatenateOutputsMachine (composePolyMachines columns countFlagsMachine) (composePolyMachines rows countFlagsMachine)
  let obj := composePolyMachines columns (mapWordMachine (fun _ => ratWord 0) [])
  let box (negative : Bool) := composePolyMachines (pairOutputMachine columns columns)
    (unaryIndexedBatchMachine (directionCoordinateRowMachine negative))
  let positive := matchingDirectionPositiveEquationsMachine
  let rowWidth := unarySumMachine columns (mapWordMachine (fun _ => []) (unaryNatWord 1))
  let records := unaryProductMachine equations rowWidth
  let negative := composePolyMachines (pairOutputMachine records positive) (mapRationalPrefixMachine negateRationalWordMachine)
  concatenateOutputsMachine header (concatenateOutputsMachine obj (concatenateOutputsMachine (box false)
    (concatenateOutputsMachine (box true) (concatenateOutputsMachine positive negative))))

set_option maxHeartbeats 800000 in
/-- Write the exact rectangular direction LP, including both signs of
each homogeneous equation and the coordinate bounds. -/
private theorem matching_direction_lp_encoder_computes (G : Instance)
    (known : List (MatchingConeRow (Fin G.n) (Fin G.m))) :
    matchingDirectionLPEncoder.computes (matchingDirectionSearchWord G known) (listedLPWord (matchingDirectionLP G.link known)) := by
  let input := matchingDirectionSearchWord G known
  let eqs := matchingDirectionEquationRows G.link known
  let posRows := eqs.map fun c => ((0 : ℚ), c)
  let negRows := eqs.map fun c => ((0 : ℚ), c.map Neg.neg)
  let count := G.n + known.length
  have hColumns := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (graphWord G) (matchingDirectionKnownRowsWord G known))
    (matching_graph_link_count_machine_computes G)
  have hEquations := matching_direction_equation_count_machine_computes G known
  have hCount : eqs.length = count := by
    simp only [count, eqs, matchingDirectionEquationRows, List.length_append, List.length_ofFn, List.length_map]
  have hRowCount : (matchingDirectionLP G.link known).2.length = (G.m + G.m) + (count + count) := by
    simp only [matchingDirectionLP, matchingDirectionBoxRows, List.length_append, List.length_ofFn, List.length_map]
    change G.m + G.m + eqs.length + eqs.length = _
    rw [hCount]
    omega
  have hRows := unary_sum_machine_computes (unary_sum_machine_computes hColumns hColumns)
    (unary_sum_machine_computes hEquations hEquations)
  have hHeader := concatenate_outputs_machine_computes
    (compose_poly_machines_computes _ _ _ _ _ hColumns (count_unary_nat_word_machine_computes G.m))
    (compose_poly_machines_computes _ _ _ _ _ hRows (count_unary_nat_word_machine_computes _))
  rw [← hRowCount] at hHeader
  have hObjective := compose_poly_machines_computes _ _ _ _ _ hColumns (constant_rational_encoding_from_ticks G.m 0)
  have hBox (negative : Bool) := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hColumns hColumns)
    (unary_indexed_batch_machine_computes (directionCoordinateRowMachine negative) G.m (unaryNatWord G.m)
      (fun i => encodeListedLPRow (-1, if negative then (coordinateLPObjective i).map Neg.neg else coordinateLPObjective i))
      (fun i => direction_coordinate_row_machine_computes i negative))
  have hPos := matching_direction_positive_equations_machine_computes G known
  have hPosWord : eqs.flatMap (fun c => encodeListedLPRow (0, c)) = posRows.flatMap encodeListedLPRow := by
    simp only [posRows, List.flatMap_map]
  change matchingDirectionPositiveEquationsMachine.computes input
    (eqs.flatMap fun c => encodeListedLPRow (0, c)) at hPos
  rw [hPosWord] at hPos
  let records := posRows.flatMap fun row => row.1 :: row.2
  have hLength : records.length = count * (G.m + 1) := by
    rw [listed_lp_rows_record_count posRows G.m]
    · simp only [posRows, List.length_map, hCount]
    · intro row hr
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
      exact matching_direction_equation_width G.link known c hc
  have hRecordWord : records.flatMap ratWord = posRows.flatMap encodeListedLPRow := flat_map_listed_lp_rows posRows
  have hNegWord : records.flatMap (fun q => ratWord (-q)) = negRows.flatMap encodeListedLPRow := by
    simp only [records, posRows, negRows, List.flatMap_map, List.flatMap_assoc, List.flatMap_cons,
      encodeListedLPRow, neg_zero]
  have hNegate := map_rational_prefix_machine_computes negateRationalWordMachine (fun q => ratWord (-q))
    negate_rational_word_machine_computes records []
  rw [List.append_nil, hLength, hRecordWord, hNegWord] at hNegate
  have hWidth := unary_sum_machine_computes hColumns (constant_word_machine_computes input (unaryNatWord 1))
  have hRecords := unary_product_machine_computes hEquations hWidth
  have hNegative := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hRecords hPos) hNegate
  have hRun := concatenate_outputs_machine_computes hHeader (concatenate_outputs_machine_computes hObjective
    (concatenate_outputs_machine_computes (hBox false) (concatenate_outputs_machine_computes (hBox true)
      (concatenate_outputs_machine_computes hPos hNegative))))
  simpa only [matchingDirectionLPEncoder, input, matchingDirectionSearchWord, Bool.false_eq_true, ite_false, ite_true,
    matchingDirectionLP, matchingDirectionBoxRows, listedLPWord, List.length_replicate, List.flatMap_append,
    List.ofFn_eq_map, List.flatMap_map, Function.comp_def, posRows, negRows, eqs, List.append_assoc] using hRun

private def matchingDirectionSearchMachine : PolyMachine :=
  composePolyMachines matchingDirectionLPEncoder lpFeasibleAssignmentMachine

private theorem matching_direction_search_machine_computes (G : Instance)
    (known : List (MatchingConeRow (Fin G.n) (Fin G.m))) :
    ∃ x : Point G, matchingDirectionSearchMachine.computes (matchingDirectionSearchWord G known) (pointWord x) ∧
      MatchingDegreeDirection G.link (matchingResidual 0 x) ∧
      matchingResidual 0 x ∈ matchingKnownDirections G.link known ∧
      (x = 0 → ∀ d ∈ matchingKnownDirections G.link known, MatchingDegreeDirection G.link d → d = 0) := by
  obtain ⟨x, hCompute, hd, hKnown, hUnique⟩ := matching_direction_lp_assignment_computes G.link known
  exact ⟨x, compose_poly_machines_computes _ _ _ _ _ (matching_direction_lp_encoder_computes G known) hCompute,
    hd, hKnown, hUnique⟩

end

end BoundedWeights.ExactLP
