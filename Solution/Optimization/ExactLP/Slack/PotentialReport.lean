module

public import Solution.Optimization.ExactLP.Slack.ResidualQueries
public import Solution.Optimization.ExactLP.Slack.PotentialNormalization
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Slack.ResidualQueries
import all Solution.Optimization.ExactLP.Slack.PotentialNormalization

/-! # Encoding normalized least-slack potentials -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private noncomputable def negateRationalWordMachine : PolyMachine :=
  let sign := composePolyMachines (addWordPrefixMachine (ratWord 0)) rationalLessMachine
  concatenateOutputsMachine sign dropHeadMachine

/-- Negation preserves the reduced numerator magnitude and denominator.
The zero test gives the canonical sign even at zero. -/
private theorem negate_rational_word_machine_computes (q : ℚ) :
    negateRationalWordMachine.computes (ratWord q) (ratWord (-q)) := by
  have hSign := compose_poly_machines_computes _ _ _ _ _ (add_word_prefix_machine_computes (ratWord 0) (ratWord q))
    (rational_less_machine_computes 0 q)
  have h := concatenate_outputs_machine_computes hSign (drop_head_machine_computes (ratWord q))
  have hEq : [decide (0 < q)] ++ (ratWord q).tail = ratWord (-q) := by
    simp only [ratWord, intWord, List.cons_append, List.tail_cons, List.nil_append, Rat.num_neg_eq_neg_num,
      Int.natAbs_neg, Rat.den_neg_eq_den]
    congr 1
    have hPos : -q.num < 0 ↔ 0 < q := by
      rw [← Rat.num_neg_eq_neg_num, ← not_le, Rat.num_nonneg, not_le, neg_lt_zero]
    by_cases hq : 0 < q
    · rw [decide_eq_true hq, decide_eq_true (hPos.mpr hq)]
    · rw [decide_eq_false hq, decide_eq_false (fun h => hq (hPos.mp h))]
  rwa [hEq] at h

private noncomputable def normalizedPotentialCoordinateMachine : PolyMachine :=
  let positive := takeRationalMachine
  let negative := dropRationalMachine
  let sign := composePolyMachines negative
    (composePolyMachines (addWordPrefixMachine (ratWord 0)) rationalLessMachine)
  let negated := composePolyMachines negative negateRationalWordMachine
  composePolyMachines (pairOutputMachine sign (pairOutputMachine negated positive)) selectFramedWordMachine

private theorem normalized_potential_coordinate_machine_computes (a b : ℚ) (hb : 0 ≤ b) (hZero : a = 0 ∨ b = 0) :
    normalizedPotentialCoordinateMachine.computes (ratWord a ++ ratWord b) (ratWord (a - b)) := by
  have hPositive := take_rational_machine_computes a (ratWord b)
  have hNegative := drop_rational_machine_computes a (ratWord b)
  have hSign := compose_poly_machines_computes _ _ _ _ _ hNegative
    (compose_poly_machines_computes _ _ _ _ _ (add_word_prefix_machine_computes (ratWord 0) (ratWord b))
      (rational_less_machine_computes 0 b))
  have hNegated := compose_poly_machines_computes _ _ _ _ _ hNegative (negate_rational_word_machine_computes b)
  have hBase := pair_output_machine_computes _ _ _ _ _ hSign
    (pair_output_machine_computes _ _ _ _ _ hNegated hPositive)
  have hSelect := select_framed_word_machine_computes (decide (0 < b)) (ratWord (-b)) (ratWord a)
  have hWord : (if decide (0 < b) then ratWord (-b) else ratWord a) = ratWord (a - b) := by
    by_cases h : b = 0
    · simp [h]
    · have hpos := lt_of_le_of_ne hb (Ne.symm h)
      simp [hpos, hZero.resolve_right h]
  rw [hWord] at hSelect
  exact compose_poly_machines_computes _ _ _ _ _ hBase hSelect

private noncomputable def potentialColumnLookupMachine (sign : Bool) : PolyMachine :=
  let rank := composePolyMachines unaryLookupEntriesMachine unaryLengthMachine
  let signWord := mapWordMachine (fun _ => []) (unaryNatWord sign.toNat)
  let index := composePolyMachines (unarySumMachine (unarySumMachine rank rank) signWord) countFlagsMachine
  let lookup := concatenateOutputsMachine index dropUnaryHeaderMachine
  composePolyMachines lookup rationalLookupMachine

private theorem potential_column_lookup_machine_computes (G : Instance) (X : SlackFlowColumn G → ℚ)
    (v : Fin G.n) (sign : Bool) :
    (potentialColumnLookupMachine sign).computes (shoreSelectorIndex v.val ++ slackLPAssignmentWord G X)
      (ratWord (X (.inl (v, sign)))) := by
  let table := slackLPAssignmentWord G X
  let input := shoreSelectorIndex v.val ++ table
  let column : SlackFlowColumn G := .inl (v, sign)
  have hTicks := unary_length_machine_computes (List.replicate v.val false)
  rw [List.length_replicate] at hTicks
  have hRank := compose_poly_machines_computes _ _ _ _ _
    (unary_lookup_entries_machine_computes v.val table) hTicks
  have hOrdinal := unary_sum_machine_computes (unary_sum_machine_computes hRank hRank)
    (constant_word_machine_computes input (unaryNatWord sign.toNat))
  rw [← two_mul v.val] at hOrdinal
  have hIndex := compose_poly_machines_computes _ _ _ _ _ hOrdinal
    (count_unary_nat_word_machine_computes (2 * v.val + sign.toNat))
  have hLookup := slack_lp_column_lookup_machine_computes G X column
  rw [slack_lp_column_offset_eq, show slackLPColumnOffset column = 2 * v.val + sign.toNat from rfl] at hLookup
  exact compose_poly_machines_computes _ _ _ _ _
    (concatenate_outputs_machine_computes hIndex (drop_unary_header_machine_computes v.val table)) hLookup

private noncomputable def potentialCoordinateLookupMachine : PolyMachine :=
  composePolyMachines (concatenateOutputsMachine (potentialColumnLookupMachine false) (potentialColumnLookupMachine true))
    normalizedPotentialCoordinateMachine

private theorem potential_coordinate_lookup_machine_computes (G : Instance) (X : SlackFlowColumn G → ℚ)
    (hX : NormalizedSlackAssignment G X) (v : Fin G.n) :
    potentialCoordinateLookupMachine.computes (shoreSelectorIndex v.val ++ slackLPAssignmentWord G X)
      (ratWord (slackPotentialFromAssignment G X v)) :=
  compose_poly_machines_computes _ _ _ _ _ (concatenate_outputs_machine_computes
    (potential_column_lookup_machine_computes G X v false) (potential_column_lookup_machine_computes G X v true))
    (normalized_potential_coordinate_machine_computes _ _ (hX v).2.1 (hX v).2.2)

private noncomputable def slackPotentialCoordinatesMachine : PolyMachine :=
  let ranks := composePolyMachines (composePolyMachines keepFrameContextMachine unaryLengthMachine) insideIndexMachine
  let jobs := composePolyMachines (pairOutputMachine takeFramePayloadMachine ranks) sharedBatchMachine
  composePolyMachines jobs (batchMachine potentialCoordinateLookupMachine)

private theorem slack_potential_coordinates_machine_computes (G : Instance) (X : SlackFlowColumn G → ℚ)
    (hX : NormalizedSlackAssignment G X) (sizing : Word) (hSize : sizing.length = G.n) :
    slackPotentialCoordinatesMachine.computes (slackContextWord sizing (slackLPAssignmentWord G X))
      ((List.ofFn (slackPotentialFromAssignment G X)).flatMap ratWord) := by
  let table := slackLPAssignmentWord G X
  let vertices := List.finRange G.n
  let ranks := vertices.map fun v => shoreSelectorIndex v.val
  let input (v : Fin G.n) := shoreSelectorIndex v.val ++ table
  let output (v : Fin G.n) := ratWord (slackPotentialFromAssignment G X v)
  have hVal : vertices.map Fin.val = List.range G.n := by
    apply List.ext_getElem
    · simp only [vertices, List.length_map, List.length_finRange, List.length_range]
    · intro i hi hj
      simp only [vertices, List.getElem_map, List.getElem_finRange, List.getElem_range]
      rfl
  have hLength := unary_length_machine_computes sizing
  rw [hSize] at hLength
  have hIndex := inside_index_machine_computes (List.replicate G.n true)
  rw [inside_index_words_true_ticks, ← List.range_eq_range', ← hVal, List.map_map] at hIndex
  have hRanks := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes sizing table) hLength) hIndex
  have hShare : sharedBatchMachine.computes (slackContextWord table (wordBatch ranks))
      (wordBatch (vertices.map input)) := by
    simpa only [ranks, input, sharedBatchWord, List.map_map, Function.comp_def] using shared_batch_machine_computes table ranks
  have hBatch := batch_machine_on_entries potentialCoordinateLookupMachine vertices input output (fun v _ =>
    potential_coordinate_lookup_machine_computes G X hX v)
  have hOut : vertices.flatMap output = (List.ofFn (slackPotentialFromAssignment G X)).flatMap ratWord := by
    simp only [List.ofFn_eq_map, vertices, output, List.flatMap_map]
  rw [hOut] at hBatch
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _
      (pair_output_machine_computes _ _ _ _ _ (take_frame_payload_computes sizing table) hRanks) hShare)
    hBatch

private noncomputable def slackPotentialHeaderMachine : PolyMachine :=
  let shore := composePolyMachines keepFrameContextMachine takeFramePayloadMachine
  let assignment := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let potential := composePolyMachines (pairOutputMachine shore assignment) slackPotentialCoordinatesMachine
  composePolyMachines splitSlackRecoveryInputMachine (pairOutputMachine shore potential)

/-- Produce the exact header used by the cut report, from the canonical
assignment of a normalized optimum and the input shore. -/
private theorem slack_potential_header_machine_computes (G : Instance) (x : Point G) (Z : Shore G) (values : List ℚ)
    (hWidth : values.length = (slackLPColumnOrder G).length)
    (hX : NormalizedSlackAssignment G (slackLPAssignmentFromList G values)) :
    slackPotentialHeaderMachine.computes (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) (values.flatMap ratWord))
      (slackFlowReportContext G Z (slackPotentialFromAssignment G (slackLPAssignmentFromList G values))) := by
  let X := slackLPAssignmentFromList G values
  let p := slackPotentialFromAssignment G X
  let assignment := slackLPAssignmentWord G X
  let context := slackContextWord (graphWord G) (shoreWord Z)
  let body := slackContextWord (pointWord x) assignment
  have hAssignment : assignment = values.flatMap ratWord := by
    unfold assignment slackLPAssignmentWord
    rw [← List.flatMap_map, slack_lp_ordered_map_from_assignment G values hWidth]
  have hSplit := split_slack_recovery_input_machine_computes G x Z assignment
  have hShore := compose_poly_machines_computes _ _ _ _ _ (keep_frame_context_machine_computes context body)
    (take_frame_payload_computes (graphWord G) (shoreWord Z))
  have hValues := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes context body)
    (take_frame_payload_computes (pointWord x) assignment)
  have hSize : (shoreWord Z).length = G.n := List.length_ofFn
  have hPotential := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hShore hValues)
    (slack_potential_coordinates_machine_computes G X hX (shoreWord Z) hSize)
  have h := compose_poly_machines_computes _ _ _ _ _ hSplit (pair_output_machine_computes _ _ _ _ _ hShore hPotential)
  have hHeader : slackContextWord (shoreWord Z) ((List.ofFn p).flatMap ratWord) = slackFlowReportContext G Z p := by
    simp only [slackContextWord, slackFlowReportContext, hSize]
  rw [hAssignment, hHeader] at h
  exact h

/-- After a normalized LP solution has been found, the entire certificate,
including the canonical potential words and the list of cuts, is computable. -/
private theorem slack_certificate_for_normalized_lp_exists :
    ∃ finish : PolyMachine, ∀ (G : Instance) (x : Point G) (Z : Shore G) (values : List ℚ) (report : Word),
      values.length = (slackLPColumnOrder G).length →
      NormalizedSlackAssignment G (slackLPAssignmentFromList G values) →
      slackCertificateFromLPWord G x Z (values.flatMap ratWord) = some report →
      finish.computes (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) (values.flatMap ratWord)) report :=
  slack_certificate_from_potential_encoder slackPotentialHeaderMachine
    (fun G values => NormalizedSlackAssignment G (slackLPAssignmentFromList G values))
    slack_potential_header_machine_computes

end BoundedWeights.ExactLP
