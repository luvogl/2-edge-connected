module

public import Solution.Optimization.ExactLP.Slack.OptimizationReduction
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Slack.OptimizationReduction

/-! # Encoding the LP that normalizes the potential -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private theorem boxed_slack_lp_word_eq_listed (G : Instance) (x : Point G) (Z : Shore G) :
    boxedSlackLPWord G x Z = listedLPWord (listedBoxedSlackLP G x Z) := by
  simp only [boxedSlackLPWord, listedLPWord, listedBoxedSlackLP, encodeListedLPRow, List.length_map,
    List.flatMap_map]

private theorem listed_lp_row_count_le_bits (rows : List (ℚ × List ℚ)) :
    rows.length ≤ (rows.flatMap encodeListedLPRow).length := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [encodeListedLPRow, List.length_cons, List.flatMap_cons, List.length_append, rat_word_length] at *
    omega

private theorem slack_normalization_objective_as_blocks (G : Instance) :
    (slackLPColumnOrder G).map slackNormalizationObjective =
      List.replicate (2 * G.n) (-1) ++ List.replicate ((slackLPColumnOrder G).length - 2 * G.n) 0 := by
  let vertices := listBothOrientations (List.finRange G.n)
  let flows := listCartesian (listCartesian (List.finRange G.n) (List.finRange G.n)) (slackFlowArcOrder G)
  have hv : vertices.length = 2 * G.n := by
    simp only [vertices, list_orientations_length, List.length_finRange]
  have hc : (slackLPColumnOrder G).length = 2 * G.n + flows.length := by
    rw [slack_column_order_eq]
    simp only [← hv, List.length_append, List.length_map, vertices, flows]
  rw [hc, Nat.add_sub_cancel_left, slack_column_order_eq]
  change ((vertices.map (Sum.inl : _ → SlackFlowColumn G) ++ flows.map Sum.inr).map slackNormalizationObjective) =
    List.replicate (2 * G.n) (-1) ++ List.replicate flows.length 0
  simp only [List.map_append, List.map_map, Function.comp_def, slackNormalizationObjective, List.map_const', hv]

private theorem constant_rational_encoding_from_ticks (n : ℕ) (q : ℚ) :
    (mapWordMachine (fun _ => ratWord q) []).computes (unaryNatWord n)
      ((List.replicate n q).flatMap ratWord) := by
  have h (k : ℕ) : (unaryNatWord k).flatMap (fun _ => ratWord q) = (List.replicate k q).flatMap ratWord := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [unaryNatWord, List.replicate_succ, List.flatMap_cons] at ih ⊢
      rw [ih]
  simpa only [List.append_nil, h] using map_word_machine_computes (fun _ => ratWord q) [] (unaryNatWord n)

private noncomputable def incrementBoundedNatWordMachine : PolyMachine :=
  composePolyMachines boundedNatToUnaryMachine (composePolyMachines (addWordPrefixMachine [true]) countFlagsMachine)

private theorem increment_bounded_nat_word_machine_computes (n : ℕ) (rest : Word) (hBound : n ≤ rest.length) :
    incrementBoundedNatWordMachine.computes (natWord n ++ rest) (natWord (n + 1)) := by
  have h := add_word_prefix_machine_computes [true] (unaryNatWord n)
  change (addWordPrefixMachine [true]).computes (unaryNatWord n) (unaryNatWord (n + 1)) at h
  exact compose_poly_machines_computes _ _ _ _ _ (bounded_nat_to_unary_machine_computes n rest hBound)
    (compose_poly_machines_computes _ _ _ _ _ h (count_unary_nat_word_machine_computes (n + 1)))

private noncomputable def slackNormalizationLPEncoder : PolyMachine :=
  let input := keepFrameContextMachine
  let raw := composePolyMachines input keepFrameContextMachine
  let lp := composePolyMachines input takeFramePayloadMachine
  let vertexCount := composePolyMachines raw (composePolyMachines unaryLookupEntriesMachine unaryLengthMachine)
  let splitCount := unarySumMachine vertexCount vertexCount
  let columnCount := composePolyMachines lp boundedNatToUnaryMachine
  let flowCount := composePolyMachines (pairOutputMachine splitCount columnCount) trimSuffixMachine
  let negative := composePolyMachines splitCount (mapWordMachine (fun _ => ratWord (-1)) [])
  let zeros := composePolyMachines flowCount (mapWordMachine (fun _ => ratWord 0) [])
  let nCols := composePolyMachines lp takeEncodedNatMachine
  let nRows := composePolyMachines lp (composePolyMachines takeFramePayloadMachine incrementBoundedNatWordMachine)
  let value := composePolyMachines takeFramePayloadMachine takeRationalMachine
  let matrix := composePolyMachines lp dropEncodedEdgeMachine
  concatenateOutputsMachine nCols (concatenateOutputsMachine nRows (concatenateOutputsMachine negative
    (concatenateOutputsMachine zeros (concatenateOutputsMachine value matrix))))

/-- Write the normalization LP by changing the objective and inserting one
row. The old objective becomes the new row's coefficient vector. -/
private theorem slack_normalization_lp_encoder_computes (G : Instance) (x : Point G) (Z : Shore G)
    (value : ℚ) (other : List ℚ) :
    slackNormalizationLPEncoder.computes
      (slackContextWord (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) (boxedSlackLPWord G x Z))
        ((value :: other).flatMap ratWord))
      (listedLPWord (slackNormalizationLP G x Z value)) := by
  let lp := listedBoxedSlackLP G x Z
  let wire := graphWord G ++ pointWord x ++ shoreWord Z
  let n := lp.1.length
  let m := lp.2.length
  let rows := lp.2.flatMap encodeListedLPRow
  let tail := lp.1.flatMap ratWord ++ rows
  let rowPart := natWord m ++ tail
  let lpWord := boxedSlackLPWord G x Z
  let solution := (value :: other).flatMap ratWord
  have hLP : lpWord = natWord n ++ rowPart := by
    simp only [lpWord, boxed_slack_lp_word_eq_listed, listedLPWord, lp, n, m, rowPart, tail, rows, List.append_assoc]
  have hContext := keep_frame_context_machine_computes (slackContextWord wire lpWord) solution
  have hRaw := compose_poly_machines_computes _ _ _ _ _ hContext (keep_frame_context_machine_computes wire lpWord)
  have hProgram := compose_poly_machines_computes _ _ _ _ _ hContext (take_frame_payload_computes wire lpWord)
  have hWire := graph_word_fields G (pointWord x ++ shoreWord Z)
  rw [← List.append_assoc] at hWire
  have hVertex := unary_lookup_entries_machine_computes G.n
    (natWord G.f ++ (natWord G.m ++ ((graphEdgeEndpoints G).flatMap encodeEdgeWord ++ (pointWord x ++ shoreWord Z))))
  rw [← hWire] at hVertex
  have hCount := unary_length_machine_computes (List.replicate G.n false)
  rw [List.length_replicate] at hCount
  have hVertices := compose_poly_machines_computes _ _ _ _ _ hRaw
    (compose_poly_machines_computes _ _ _ _ _ hVertex hCount)
  have hSplit := unary_sum_machine_computes hVertices hVertices
  rw [← two_mul G.n] at hSplit
  have hN : n = (slackLPColumnOrder G).length := List.length_map _
  have hWidth : 2 * G.n ≤ n := by
    rw [hN, slack_column_order_eq, List.length_append, List.length_map, list_orientations_length, List.length_finRange]
    omega
  have hBoundRows : m ≤ tail.length := by
    simp only [tail, List.length_append]
    have := listed_lp_row_count_le_bits lp.2
    change m ≤ rows.length at this
    omega
  have hBoundCols : n ≤ rowPart.length := by
    simp only [rowPart, tail, List.length_append]
    have := rational_list_encoding_length lp.1
    change n ≤ (lp.1.flatMap ratWord).length at this
    omega
  have hAll := bounded_nat_to_unary_machine_computes n rowPart hBoundCols
  rw [← hLP] at hAll
  have hWidths := pair_output_machine_computes _ _ _ _ _ hSplit (compose_poly_machines_computes _ _ _ _ _ hProgram hAll)
  have hTrim := trim_suffix_machine_computes (unaryNatWord (2 * G.n)) (unaryNatWord (n - 2 * G.n))
    (unaryNatWord (2 * G.n)) rfl
  rw [unary_nat_word_append, Nat.sub_add_cancel hWidth] at hTrim
  have hFlows := compose_poly_machines_computes _ _ _ _ _ hWidths hTrim
  have hNegative := compose_poly_machines_computes _ _ _ _ _ hSplit (constant_rational_encoding_from_ticks (2 * G.n) (-1))
  have hZeros := compose_poly_machines_computes _ _ _ _ _ hFlows (constant_rational_encoding_from_ticks (n - 2 * G.n) 0)
  have hFirst := take_encoded_nat_machine_computes n rowPart
  rw [← hLP] at hFirst
  have hRest := take_frame_payload_computes (Computability.encodeNat n) rowPart
  rw [← nat_word_append_context, ← hLP] at hRest
  have hRows := compose_poly_machines_computes _ _ _ _ _ hProgram
    (compose_poly_machines_computes _ _ _ _ _ hRest (increment_bounded_nat_word_machine_computes m tail hBoundRows))
  have hCols := compose_poly_machines_computes _ _ _ _ _ hProgram hFirst
  have hTake := take_rational_machine_computes value (other.flatMap ratWord)
  have hValue := compose_poly_machines_computes _ _ _ _ _
    (take_frame_payload_computes (slackContextWord wire lpWord) solution) hTake
  have hTail := drop_encoded_edge_machine_computes (n, m) tail
  simp only [encodeEdgeWord, List.append_assoc] at hTail
  rw [← show lpWord = natWord n ++ (natWord m ++ tail) from hLP] at hTail
  have hMatrix := compose_poly_machines_computes _ _ _ _ _ hProgram hTail
  have hOutput := concatenate_outputs_machine_computes hCols (concatenate_outputs_machine_computes hRows
    (concatenate_outputs_machine_computes hNegative (concatenate_outputs_machine_computes hZeros
      (concatenate_outputs_machine_computes hValue hMatrix))))
  have hTotal : 2 * G.n + (n - 2 * G.n) = n := by omega
  simpa only [slackNormalizationLPEncoder, listedLPWord, slackNormalizationLP, slack_normalization_objective_as_blocks,
    List.length_map, List.length_cons, List.length_append, List.length_replicate, List.flatMap_append,
    List.flatMap_cons, encodeListedLPRow, ← hN, hTotal, rows, m, tail, lp, wire, lpWord, solution,
    List.append_assoc] using hOutput

private theorem least_slack_from_boxed_lps (prepare lift optimize : PolyMachine)
    (hPrepare : ∀ (G : Instance) (x : Point G) (Z : Shore G), G.BaseFeasible x →
      prepare.computes (graphWord G ++ pointWord x ++ shoreWord Z) (boxedSlackLPWord G x Z))
    (hLift : ∀ (G : Instance) (x : Point G) (Z : Shore G),
      lift.computes (boxedSlackLPWord G x Z) (listedLPWord (listedObjectiveCoordinateLP (listedBoxedSlackLP G x Z))))
    (hOptimize : ComputesBoundedListedLPs optimize) :
    ∃ machine : PolyMachine, ∀ (G : Instance) (x : Point G), G.BaseFeasible x →
      ∀ U : Shore G, ∃ (p : Fin G.n → ℚ) (D : List (Shore G)),
        D.Nodup ∧ G.admissibleFamily D.toFinset ∧ G.sameCutParity D.toFinset U ∧
        G.slackPotential x p ∧ (∑ v ∈ U, p v) = G.leastSlack x U ∧
        G.familySlack x D.toFinset = G.leastSlack x U ∧
        machine.computes (graphWord G ++ pointWord x ++ shoreWord (G := G) U)
          ((List.ofFn p).flatMap ratWord ++ shoreListWord (G := G) D) :=
  least_slack_from_bounded_lp_optimizer prepare lift slackNormalizationLPEncoder optimize
    hPrepare hLift slack_normalization_lp_encoder_computes hOptimize

end BoundedWeights.ExactLP
