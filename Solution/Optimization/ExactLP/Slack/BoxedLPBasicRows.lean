module

public import Solution.Optimization.ExactLP.Slack.BoxedLPHeader
public import Solution.Optimization.ExactLP.Slack.ObjectiveCoordinateEncoding
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Slack.BoxedLPHeader
import all Solution.Optimization.ExactLP.Slack.ObjectiveCoordinateEncoding

/-! # Coordinate bounds and balance rows of the boxed least-slack LP -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private def boxedSlackRowWord (G : Instance) (x : Point G) (row : BoxedSlackRow G) : Word :=
  encodeListedLPRow (boxedSlackLPRhs G x row, (slackLPColumnOrder G).map (boxedSlackLPMatrix G x row))

private def coordinateCoefficients {width : ℕ} (i : Fin width) (q : ℚ) : List ℚ :=
  List.ofFn (fun j : Fin width => if i = j then q else 0)

private theorem coordinate_coefficients_in_column_order (G : Instance) (i : Fin (slackLPColumnOrder G).length)
    (q : ℚ) :
    coordinateCoefficients i q =
      (slackLPColumnOrder G).map (fun a => if (slackLPColumnOrder G)[i.val] = a then q else 0) := by
  let cols := slackLPColumnOrder G
  apply List.ext_getElem
  · simp only [coordinateCoefficients, List.length_ofFn, List.length_map]
  · intro j hj hj'
    have hjcol : j < cols.length := by simpa only [List.length_map] using hj'
    have hmatch : i = (⟨j, hjcol⟩ : Fin cols.length) ↔ cols[i.val] = cols[j] :=
      Fin.ext_iff.trans (slack_lp_column_order_nodup G).getElem_inj_iff.symm
    simp only [coordinateCoefficients, List.getElem_ofFn, List.getElem_map, hmatch]
    rfl

private noncomputable def coordinateCoefficientsMachine (q : ℚ) : PolyMachine :=
  composePolyMachines (composePolyMachines (addWordPrefixMachine [true]) endpointMaskMachine)
    (mapWordMachine (fun b => if b then ratWord q else ratWord 0) [])

private theorem coordinate_coefficients_machine_computes {width : ℕ} (sizing : Word) (hWidth : sizing.length = width)
    (i : Fin width) (q : ℚ) :
    (coordinateCoefficientsMachine q).computes (shoreSelectorIndex i.val ++ sizing) ((coordinateCoefficients i q).flatMap ratWord) := by
  let bits := vertexMask ({i} : Finset (Fin width))
  let input := shoreSelectorIndex i.val ++ sizing
  have hMask := endpoint_mask_machine_computes sizing hWidth true i
  simp only [unaryEndpointQueryWord, endpointShore, ite_true, List.cons_append] at hMask
  have hEncode := map_word_machine_computes (fun b => if b then ratWord q else ratWord 0) [] bits
  have hWord : bits.flatMap (fun b => if b then ratWord q else ratWord 0) ++ [] =
      (coordinateCoefficients i q).flatMap ratWord := by
    simp only [bits, vertexMask, coordinateCoefficients, List.append_nil, List.ofFn_eq_map, List.flatMap_map,
      Finset.mem_singleton, decide_eq_true_eq]
    apply congrArg ((List.finRange width).flatMap)
    funext j
    by_cases hj : j = i
    · simp only [hj, ite_true]
    · simp only [hj, Ne.symm hj, ite_false]
  rw [hWord] at hEncode
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (add_word_prefix_machine_computes [true] input) hMask) hEncode

private noncomputable def coordinateJobsMachine : PolyMachine :=
  let ranks := composePolyMachines takeFramePayloadMachine insideIndexMachine
  composePolyMachines (pairOutputMachine keepFrameContextMachine ranks) sharedBatchMachine

private theorem coordinate_jobs_machine_computes (count : ℕ) (sizing : Word) :
    coordinateJobsMachine.computes (slackContextWord sizing (unaryNatWord count))
      (wordBatch ((List.finRange count).map fun i => shoreSelectorIndex i.val ++ sizing)) := by
  let ticks := unaryNatWord count
  let ranks := (List.finRange count).map fun i => shoreSelectorIndex i.val
  have hShare := shared_batch_machine_computes sizing ranks
  simp only [sharedBatchWord, ranks, List.map_map, Function.comp_def] at hShare
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (keep_frame_context_machine_computes sizing ticks)
      (compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes sizing ticks)
        (unary_index_batch_machine_computes count))) hShare

private noncomputable def negativeBoxBoundMachine : PolyMachine :=
  let counts := takeFramePayloadMachine
  let free := composePolyMachines counts keepFrameContextMachine
  let paid := composePolyMachines counts takeFramePayloadMachine
  let magnitude := composePolyMachines (unarySumMachine free paid) (offsetUnaryCountMachine 1)
  let sign := composePolyMachines magnitude (addWordPrefixMachine [true])
  concatenateOutputsMachine sign (mapWordMachine (fun _ => []) (natWord 1))

private theorem negative_box_bound_word (G : Instance) :
    ratWord (-slackLPBoxUpper G) = ([true] ++ natWord (G.f + G.m + 1)) ++ natWord 1 := by
  let n := G.f + G.m + 1
  have he : slackLPBoxUpper G = (n : ℚ) := by simp [slackLPBoxUpper, n, Nat.cast_add]
  have hPos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast (show 0 < n by dsimp [n]; omega)
  simp only [he, n, ratWord, intWord, Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den, Rat.num_natCast, Rat.den_natCast,
    Int.natAbs_neg, Int.natAbs_natCast, neg_lt_zero, hPos, decide_true, List.singleton_append]

private theorem negative_box_bound_machine_computes (G : Instance) :
    negativeBoxBoundMachine.computes (slackUnaryDimensionsWord G.n G.f G.m) (ratWord (-slackLPBoxUpper G)) := by
  let dims := slackUnaryDimensionsWord G.n G.f G.m
  let counts := slackContextWord (unaryNatWord G.f) (unaryNatWord G.m)
  have hCounts := take_frame_payload_computes (unaryNatWord G.n) counts
  have hFree := compose_poly_machines_computes _ _ _ _ _ hCounts
    (keep_frame_context_machine_computes (unaryNatWord G.f) (unaryNatWord G.m))
  have hPaid := compose_poly_machines_computes _ _ _ _ _ hCounts
    (take_frame_payload_computes (unaryNatWord G.f) (unaryNatWord G.m))
  have hMagnitude := compose_poly_machines_computes _ _ _ _ _ (unary_sum_machine_computes hFree hPaid)
    (offset_unary_count_machine_computes (G.f + G.m) 1)
  have hSign := compose_poly_machines_computes _ _ _ _ _ hMagnitude
    (add_word_prefix_machine_computes [true] (natWord (G.f + G.m + 1)))
  rw [negative_box_bound_word]
  exact concatenate_outputs_machine_computes hSign (constant_word_machine_computes dims (natWord 1))

private noncomputable def lowerCoordinateEntryMachine : PolyMachine :=
  composePolyMachines (coordinateCoefficientsMachine 1) (addWordPrefixMachine (ratWord 0))

private noncomputable def boxCoordinateEntryMachine : PolyMachine :=
  let lower := composePolyMachines takeFramePayloadMachine lowerCoordinateEntryMachine
  let upperCoeffs := composePolyMachines takeFramePayloadMachine (coordinateCoefficientsMachine (-1))
  let upper := concatenateOutputsMachine keepFrameContextMachine upperCoeffs
  concatenateOutputsMachine lower upper

private theorem lower_coordinate_entry_machine_computes {width : ℕ} (sizing : Word) (hWidth : sizing.length = width)
    (i : Fin width) :
    lowerCoordinateEntryMachine.computes (shoreSelectorIndex i.val ++ sizing)
      (encodeListedLPRow (0, coordinateCoefficients i 1)) := by
  have h := coordinate_coefficients_machine_computes sizing hWidth i 1
  exact compose_poly_machines_computes _ _ _ _ _ h (add_word_prefix_machine_computes (ratWord 0) _)

private theorem box_coordinate_entry_machine_computes (G : Instance) (x : Point G) (sizing : Word)
    (hWidth : sizing.length = (slackLPColumnOrder G).length) (i : Fin (slackLPColumnOrder G).length) :
    boxCoordinateEntryMachine.computes (slackContextWord (ratWord (-slackLPBoxUpper G)) (shoreSelectorIndex i.val ++ sizing))
      (boxedSlackRowWord G x (.inr ((slackLPColumnOrder G)[i.val], false)) ++
        boxedSlackRowWord G x (.inr ((slackLPColumnOrder G)[i.val], true))) := by
  let bound := ratWord (-slackLPBoxUpper G)
  let query := shoreSelectorIndex i.val ++ sizing
  have hContext := keep_frame_context_machine_computes bound query
  have hQuery := take_frame_payload_computes bound query
  have hLower := compose_poly_machines_computes _ _ _ _ _ hQuery (lower_coordinate_entry_machine_computes sizing hWidth i)
  have hUpper := concatenate_outputs_machine_computes hContext
    (compose_poly_machines_computes _ _ _ _ _ hQuery (coordinate_coefficients_machine_computes sizing hWidth i (-1)))
  simpa only [boxCoordinateEntryMachine, coordinate_coefficients_in_column_order, encodeListedLPRow,
    boxedSlackRowWord, boxedSlackLPMatrix, boxedSlackLPRhs, Bool.false_eq_true, ite_false, ite_true, List.flatMap_map, bound, query]
    using concatenate_outputs_machine_computes hLower hUpper

private def slackBoxRows (G : Instance) : List (BoxedSlackRow G) :=
  (listBothOrientations (slackLPColumnOrder G)).map Sum.inr

private noncomputable def boxedSlackBoxRowsMachine : PolyMachine :=
  let sizing := pairOutputMachine slackLPColumnCountMachine slackLPColumnCountMachine
  let entries := composePolyMachines sizing coordinateJobsMachine
  let framed := composePolyMachines (pairOutputMachine negativeBoxBoundMachine entries) prefixFramedBatchMachine
  composePolyMachines framed (batchMachine boxCoordinateEntryMachine)

/-- Emit each lower coordinate bound immediately before its upper bound. -/
private theorem boxed_slack_box_rows_machine_computes (G : Instance) (x : Point G) :
    boxedSlackBoxRowsMachine.computes (slackUnaryDimensionsWord G.n G.f G.m)
      ((slackBoxRows G).flatMap (boxedSlackRowWord G x)) := by
  let cols := slackLPColumnOrder G
  let ranks := List.finRange cols.length
  let sizing := unaryNatWord cols.length
  let bound := ratWord (-slackLPBoxUpper G)
  let query (i : Fin cols.length) := shoreSelectorIndex i.val ++ sizing
  let input (i : Fin cols.length) := slackContextWord bound (query i)
  let output (a : SlackFlowColumn G) :=
    boxedSlackRowWord G x (.inr (a, false)) ++ boxedSlackRowWord G x (.inr (a, true))
  have hWidth := slack_lp_column_count_machine_computes G
  have hQueries := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hWidth hWidth) (coordinate_jobs_machine_computes cols.length sizing)
  have hPrefix : prefixFramedBatchMachine.computes (slackContextWord bound (wordBatch (ranks.map query)))
      (wordBatch (ranks.map input)) := by
    simpa only [input, List.map_map, Function.comp_def] using prefix_framed_batch_machine_computes bound (ranks.map query)
  have hEntries := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (negative_box_bound_machine_computes G) hQueries) hPrefix
  have hBatch := batch_machine_on_entries boxCoordinateEntryMachine ranks input (fun i => output cols[i.val])
    (fun i _ => box_coordinate_entry_machine_computes G x sizing (List.length_replicate ..) i)
  have hOrder : ranks.map (fun i => cols[i.val]) = cols := by
    change (List.finRange cols.length).map (fun i => cols[i.val]) = cols
    rw [← List.ofFn_eq_map, List.ofFn_getElem]
  have hOutput : ranks.flatMap (fun i => output cols[i.val]) = (slackBoxRows G).flatMap (boxedSlackRowWord G x) := by
    rw [← List.flatMap_map, hOrder]
    simp only [output, cols, slackBoxRows, listBothOrientations, List.flatMap_map, List.flatMap_assoc,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [hOutput] at hBatch
  exact compose_poly_machines_computes _ _ _ _ _ hEntries hBatch

private def slackPotentialColumns (G : Instance) : List (Fin G.n × Bool) :=
  listBothOrientations (List.finRange G.n)

private def slackPotentialRows (G : Instance) : List (BoxedSlackRow G) :=
  (slackPotentialColumns G).map fun v => .inl (.inl v)

private theorem potential_column_at_rank (G : Instance) (i : Fin (slackPotentialColumns G).length) :
    ∃ h : i.val < (slackLPColumnOrder G).length,
      (slackLPColumnOrder G)[i.val]'h = .inl (slackPotentialColumns G)[i.val] := by
  let potentials := slackPotentialColumns G
  let flowCols : List (SlackFlowColumn G) :=
    (listCartesian (listCartesian (List.finRange G.n) (List.finRange G.n)) (slackFlowArcOrder G)).map Sum.inr
  have hLeft : i.val < (potentials.map (Sum.inl : _ → SlackFlowColumn G)).length := by
    simpa only [List.length_map] using i.isLt
  have hLookup : (slackLPColumnOrder G)[i.val]? = some (.inl potentials[i.val]) := by
    rw [slack_column_order_eq]
    change (potentials.map Sum.inl ++ flowCols)[i.val]? = some (.inl potentials[i.val])
    rw [List.getElem?_append_left hLeft, List.getElem?_map, List.getElem?_eq_getElem i.isLt, Option.map_some]
  exact List.getElem?_eq_some_iff.mp hLookup

private theorem boxed_slack_potential_row (G : Instance) (x : Point G) (v : Fin G.n × Bool) :
    boxedSlackRowWord G x (.inl (.inl v)) =
      encodeListedLPRow (0, (slackLPColumnOrder G).map (fun a =>
        if (Sum.inl v : SlackFlowColumn G) = a then 1 else 0)) := by
  rcases v with ⟨v, b⟩
  have h (a : SlackFlowColumn G) :
      boxedSlackLPMatrix G x (.inl (.inl (v, b))) a =
        if Sum.inl (v, b) = a then 1 else 0 := by
    simp only [boxedSlackLPMatrix, slackLPMatrix, slackLPRow, slackLPPrice, LinearMap.proj_apply, Pi.single_apply]
  simp only [boxedSlackRowWord, boxedSlackLPRhs, slackLPRow]
  rw [funext h]

private noncomputable def boxedSlackPotentialRowsMachine : PolyMachine :=
  let vertices := keepFrameContextMachine
  let potentialCount := unarySumMachine vertices vertices
  let queryBatch := composePolyMachines (pairOutputMachine slackLPColumnCountMachine potentialCount) coordinateJobsMachine
  composePolyMachines queryBatch (batchMachine lowerCoordinateEntryMachine)

/-- Emit the nonnegativity rows for the positive and negative potential coordinates. -/
private theorem boxed_slack_potential_rows_machine_computes (G : Instance) (x : Point G) :
    boxedSlackPotentialRowsMachine.computes (slackUnaryDimensionsWord G.n G.f G.m)
      ((slackPotentialRows G).flatMap (boxedSlackRowWord G x)) := by
  let potentials := slackPotentialColumns G
  let cols := slackLPColumnOrder G
  let ranks := List.finRange potentials.length
  let sizing := unaryNatWord cols.length
  let input (i : Fin potentials.length) := shoreSelectorIndex i.val ++ sizing
  let output (v : Fin G.n × Bool) := boxedSlackRowWord G x (.inl (.inl v))
  have hVertices := keep_frame_context_machine_computes (unaryNatWord G.n)
    (slackContextWord (unaryNatWord G.f) (unaryNatWord G.m))
  have hCount : potentials.length = G.n + G.n := by
    simp only [potentials, slackPotentialColumns, list_orientations_length, List.length_finRange, two_mul]
  have hPotential := unary_sum_machine_computes hVertices hVertices
  rw [← hCount] at hPotential
  have hQueries := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (slack_lp_column_count_machine_computes G) hPotential)
    (coordinate_jobs_machine_computes potentials.length sizing)
  have hBatch := batch_machine_on_entries lowerCoordinateEntryMachine ranks input (fun i => output potentials[i.val])
    (fun i _ => by
      obtain ⟨hi, hcol⟩ := potential_column_at_rank G i
      have h := lower_coordinate_entry_machine_computes sizing (List.length_replicate ..) (⟨i.val, hi⟩ : Fin cols.length)
      rw [coordinate_coefficients_in_column_order] at h
      simpa only [Fin.val_mk, hcol, input, output, boxed_slack_potential_row] using h)
  have hOrder : ranks.map (fun i => potentials[i.val]) = potentials := by
    change (List.finRange potentials.length).map (fun i => potentials[i.val]) = potentials
    rw [← List.ofFn_eq_map, List.ofFn_getElem]
  have hOutput : ranks.flatMap (fun i => output potentials[i.val]) =
      (slackPotentialRows G).flatMap (boxedSlackRowWord G x) := by
    rw [← List.flatMap_map, hOrder]
    simp only [output, potentials, slackPotentialRows, List.flatMap_map]
  rw [hOutput] at hBatch
  exact compose_poly_machines_computes _ _ _ _ _ hQueries hBatch

private def slackBalanceRows (G : Instance) : List (BoxedSlackRow G) :=
  [false, true].map fun b => .inl (.inr (.inl b))

private def signedBalanceCoefficient (b : Bool) (q : ℚ) : ℚ := if b then -q else q

private def balancePotentialWord (b : Bool) : Word :=
  ratWord (signedBalanceCoefficient b 1) ++ ratWord (signedBalanceCoefficient b (-1))

private theorem balance_row_matrix (G : Instance) (x : Point G) (b : Bool) (a : SlackFlowColumn G) :
    boxedSlackLPMatrix G x (.inl (.inr (.inl b))) a =
      signedBalanceCoefficient b (slackLPObjectiveVector G univ a) := by
  cases b <;> simp only [boxedSlackLPMatrix, slackLPMatrix, slackLPRow, slackLPSigned, slackLPObjectiveVector,
    slackLPObjective, signedBalanceCoefficient, Bool.false_eq_true, ite_false, ite_true, LinearMap.neg_apply]

private theorem balance_row_word (G : Instance) (x : Point G) (b : Bool) :
    boxedSlackRowWord G x (.inl (.inr (.inl b))) =
      ratWord 0 ++ ((List.replicate G.n (balancePotentialWord b)).flatten ++
        (List.replicate ((G.n * G.n) * (slackFlowArcOrder G).length) (0 : ℚ)).flatMap ratWord) := by
  let vertices := List.finRange G.n
  let arcs := slackFlowArcOrder G
  let flows := listCartesian (listCartesian vertices vertices) arcs
  have hFlowLength : flows.length = (G.n * G.n) * arcs.length := by
    simp only [flows, vertices, list_cartesian_length, List.length_finRange]
  simp only [boxedSlackRowWord, boxedSlackLPRhs, slackLPRow, encodeListedLPRow, List.flatMap_map, balance_row_matrix]
  rw [slack_column_order_eq, List.flatMap_append, List.flatMap_map, List.flatMap_map]
  have hPotential (v : Fin G.n) (sign : Bool) :
      slackLPObjectiveVector G univ (.inl (v, sign)) = if sign then -1 else 1 := by
    simp only [slack_lp_objective_potential_coefficient, Finset.mem_univ, ite_true]
  have hPotentials :
      (listBothOrientations vertices).flatMap
        (fun a => ratWord (signedBalanceCoefficient b (slackLPObjectiveVector G univ (.inl a)))) =
          (List.replicate G.n (balancePotentialWord b)).flatten := by
    simp only [listBothOrientations, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hPotential, Bool.false_eq_true, ite_false, ite_true]
    simp only [balancePotentialWord, List.flatMap_def, List.map_const', vertices, List.length_finRange]
  have hFlows : flows.flatMap (fun a => ratWord (signedBalanceCoefficient b (slackLPObjectiveVector G univ (.inr a)))) =
      (List.replicate ((G.n * G.n) * arcs.length) (0 : ℚ)).flatMap ratWord := by
    have hZero : signedBalanceCoefficient b 0 = 0 := by cases b <;> simp [signedBalanceCoefficient]
    simp only [slack_lp_objective_flow_coefficient, hZero]
    rw [← hFlowLength, List.flatMap_replicate]
    simp only [List.flatMap_def, List.map_const']
  change ratWord 0 ++ ((listBothOrientations vertices).flatMap _ ++ flows.flatMap _) = _
  rw [hPotentials, hFlows]

private noncomputable def boxedSlackBalanceRowMachine (b : Bool) : PolyMachine :=
  let potentials := composePolyMachines keepFrameContextMachine (mapWordMachine (fun _ => balancePotentialWord b) [])
  let flows := composePolyMachines slackFlowColumnCountMachine (mapWordMachine (fun _ => ratWord 0) [])
  composePolyMachines (concatenateOutputsMachine potentials flows) (addWordPrefixMachine (ratWord 0))

private theorem boxed_slack_balance_row_machine_computes (G : Instance) (x : Point G) (b : Bool) :
    (boxedSlackBalanceRowMachine b).computes (slackUnaryDimensionsWord G.n G.f G.m)
      (boxedSlackRowWord G x (.inl (.inr (.inl b)))) := by
  have hEmit := map_word_machine_computes (fun _ => balancePotentialWord b) [] (unaryNatWord G.n)
  simp only [List.append_nil, unaryNatWord, List.flatMap_replicate] at hEmit
  have hPotentials := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord G.f) (unaryNatWord G.m))) hEmit
  have hFlows := compose_poly_machines_computes _ _ _ _ _ (slack_flow_column_count_machine_computes G)
    (constant_rational_encoding_from_ticks _ 0)
  rw [balance_row_word]
  exact compose_poly_machines_computes _ _ _ _ _ (concatenate_outputs_machine_computes hPotentials hFlows)
    (add_word_prefix_machine_computes (ratWord 0) _)

private noncomputable def boxedSlackBalanceRowsMachine : PolyMachine :=
  concatenateOutputsMachine (boxedSlackBalanceRowMachine false) (boxedSlackBalanceRowMachine true)

private theorem boxed_slack_balance_rows_machine_computes (G : Instance) (x : Point G) :
    boxedSlackBalanceRowsMachine.computes (slackUnaryDimensionsWord G.n G.f G.m)
      ((slackBalanceRows G).flatMap (boxedSlackRowWord G x)) := by
  simpa only [boxedSlackBalanceRowsMachine, slackBalanceRows, List.map_cons, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil] using
    concatenate_outputs_machine_computes (boxed_slack_balance_row_machine_computes G x false)
      (boxed_slack_balance_row_machine_computes G x true)

private def slackPairRowBlock (G : Instance) (p : SlackFlowPair G) : List (BoxedSlackRow G) :=
  ((listBothOrientations (slackFlowArcOrder G)).map fun a => .inl (.inr (.inr (p, .inl a)))) ++
  ((slackPotentialColumns G).map fun v => .inl (.inr (.inr (p, .inr (.inl v))))) ++
  [.inl (.inr (.inr (p, .inr (.inr ()))))]

private def slackPairRows (G : Instance) : List (BoxedSlackRow G) :=
  (slackLPPairOrder G).flatMap (slackPairRowBlock G)

private theorem slack_lp_row_order_blocks (G : Instance) :
    slackLPRowOrder G = slackPotentialRows G ++ slackBalanceRows G ++ slackPairRows G ++ slackBoxRows G := by
  simp only [slackLPRowOrder, slackPotentialRows, slackPotentialColumns, slackBalanceRows, slackPairRows,
    slackBoxRows, List.map_append, List.map_map, List.map_flatMap, List.map_cons, List.map_nil, Function.comp_def]
  rfl

private noncomputable def boxedSlackLPRowsMachine (pairs : PolyMachine) : PolyMachine :=
  let dims := composePolyMachines slackInputGraphMachine graphUnaryDimensionsMachine
  let firstRows := composePolyMachines dims (concatenateOutputsMachine boxedSlackPotentialRowsMachine boxedSlackBalanceRowsMachine)
  let suffix := composePolyMachines dims boxedSlackBoxRowsMachine
  concatenateOutputsMachine (concatenateOutputsMachine firstRows pairs) suffix

private noncomputable def boxedSlackLPPreparer (pairs : PolyMachine) : PolyMachine :=
  concatenateOutputsMachine boxedSlackLPHeaderMachine (boxedSlackLPRowsMachine pairs)

set_option maxHeartbeats 800000 in
/-- Combining an encoder for the pair-specific constraints with the header, potential,
balance, and coordinate-bound encoders yields the full boxed LP in its prescribed order. -/
private theorem boxed_slack_lp_preparer_computes (pairs : PolyMachine) (G : Instance) (x : Point G) (Z : Shore G)
    (hPairs : pairs.computes (graphWord G ++ pointWord x ++ shoreWord Z)
      ((slackPairRows G).flatMap (boxedSlackRowWord G x))) :
    (boxedSlackLPPreparer pairs).computes (graphWord G ++ pointWord x ++ shoreWord Z) (boxedSlackLPWord G x Z) := by
  have hDims := compose_poly_machines_computes _ _ _ _ _ (slack_input_graph_machine_computes G (pointWord x ++ shoreWord Z))
    (graph_unary_dimensions_machine_computes G)
  rw [← List.append_assoc] at hDims
  have hPrefix := compose_poly_machines_computes _ _ _ _ _ hDims
    (concatenate_outputs_machine_computes (boxed_slack_potential_rows_machine_computes G x)
      (boxed_slack_balance_rows_machine_computes G x))
  have hSuffix := compose_poly_machines_computes _ _ _ _ _ hDims (boxed_slack_box_rows_machine_computes G x)
  have hRows := concatenate_outputs_machine_computes (concatenate_outputs_machine_computes hPrefix hPairs) hSuffix
  rw [boxed_slack_lp_word_split]
  simp only [listedBoxedSlackLP, List.flatMap_map]
  change (boxedSlackLPPreparer pairs).computes _ (boxedSlackLPHeaderWord G Z ++
    (slackLPRowOrder G).flatMap (boxedSlackRowWord G x))
  rw [slack_lp_row_order_blocks, List.flatMap_append, List.flatMap_append, List.flatMap_append]
  exact concatenate_outputs_machine_computes (boxed_slack_lp_header_machine_computes G x Z) hRows

end BoundedWeights.ExactLP
