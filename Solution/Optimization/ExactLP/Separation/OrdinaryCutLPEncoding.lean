module

public import Solution.Optimization.ExactLP.Separation.OrdinaryCutRowEncoding
import all Solution.Optimization.ExactLP.Machines.BinaryIndices
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Separation.OrdinaryCutLP
import all Solution.Optimization.ExactLP.Separation.OrdinaryCutRowEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutContractionEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutSparseEncoding
import all Solution.Optimization.ExactLP.Slack.BoxedLPHeader
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Slack.LPCertificate
import all Solution.Optimization.ExactLP.Slack.ObjectiveCoordinateEncoding
import all Solution.Optimization.ExactLP.Slack.OptimizationReduction
import all Solution.Optimization.ExactLP.Slack.PotentialReport
import all Solution.Optimization.ExactLP.Slack.ResidualQueries

/-! # Binary encoding of the ordinary minimum-cut LP -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def ordinaryCutRequestWord (G : Instance) (x : Point G) (s t : Fin G.n) : Word :=
  slackContextWord (graphWord G) (slackContextWord (pointWord x) (pairedAddressWord s.val t.val))

private noncomputable def ordinary_request_dimensions_machine : PolyMachine :=
  composePolyMachines (composePolyMachines keepFrameContextMachine graphUnaryDimensionsMachine)
    ordinaryCutDimensionsMachine

private theorem ordinary_request_dimensions_machine_computes (G : Instance) (x : Point G) (s t : Fin G.n) :
    ordinary_request_dimensions_machine.computes (ordinaryCutRequestWord G x s t) (ordinaryCutDimensionsWord G) :=
  compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _
      (keep_frame_context_machine_computes (graphWord G) (slackContextWord (pointWord x) (pairedAddressWord s.val t.val)))
      (graph_unary_dimensions_machine_computes G)) (ordinary_cut_dimensions_machine_computes G)

private noncomputable def ordinaryEdgeWidthMachine : PolyMachine :=
  composePolyMachines takeFramePayloadMachine keepFrameContextMachine

private theorem ordinary_edge_width_machine_computes (G : Instance) :
    ordinaryEdgeWidthMachine.computes (ordinaryCutDimensionsWord G) (unaryNatWord (G.f + G.m)) :=
  compose_poly_machines_computes _ _ _ _ _
    (take_frame_payload_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord (G.f + G.m)) []))
    (keep_frame_context_machine_computes (unaryNatWord (G.f + G.m)) [])

private theorem two_rows_bit_length {A : Type*} (xs : List A) (first second : A → PairCutSparseAddresses) :
    (xs.flatMap fun a => [first a, second a]).length = 2 * xs.length := by
  exact (flat_map_constant_length xs (fun a => [first a, second a]) 2 (fun _ _ => rfl)).trans (Nat.mul_comm _ _)

private theorem ordinary_cut_row_order_length (G : Instance) (s t : Fin G.n) :
    (ordinaryCutRowOrder G s t).length = (2 * G.n + 4 * (G.f + G.m)) + 2 := by
  simp only [ordinaryCutRowOrder, List.length_append, two_rows_bit_length, List.length_finRange, List.length_cons,
    List.length_nil]
  omega

private noncomputable def ordinaryLPColumnCountMachine : PolyMachine :=
  unarySumMachine keepFrameContextMachine ordinaryEdgeWidthMachine

private theorem ordinary_lp_column_count_machine_computes (G : Instance) :
    ordinaryLPColumnCountMachine.computes (ordinaryCutDimensionsWord G) (unaryNatWord (G.n + (G.f + G.m))) :=
  unary_sum_machine_computes
    (keep_frame_context_machine_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord (G.f + G.m)) []))
    (ordinary_edge_width_machine_computes G)

private noncomputable def ordinaryLPRowCountMachine : PolyMachine :=
  let vertex := keepFrameContextMachine
  let edge := ordinaryEdgeWidthMachine
  let const k := mapWordMachine (fun _ => []) (unaryNatWord k)
  let boxes := unaryProductMachine (const 2) vertex
  let edgeRows := unaryProductMachine (const 4) edge
  unarySumMachine (unarySumMachine boxes edgeRows) (const 2)

private theorem ordinary_lp_row_count_machine_computes (G : Instance) (s t : Fin G.n) :
    ordinaryLPRowCountMachine.computes (ordinaryCutDimensionsWord G) (unaryNatWord (ordinaryCutRowOrder G s t).length) := by
  let input := ordinaryCutDimensionsWord G
  have hV := keep_frame_context_machine_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord (G.f + G.m)) [])
  have hE := ordinary_edge_width_machine_computes G
  have hConst (k : ℕ) := constant_word_machine_computes input (unaryNatWord k)
  rw [ordinary_cut_row_order_length]
  exact unary_sum_machine_computes
    (unary_sum_machine_computes (unary_product_machine_computes (hConst 2) hV)
      (unary_product_machine_computes (hConst 4) hE)) (hConst 2)

private noncomputable def ordinaryLPHeaderFromDimsMachine : PolyMachine :=
  concatenateOutputsMachine (composePolyMachines ordinaryLPColumnCountMachine countFlagsMachine)
    (composePolyMachines ordinaryLPRowCountMachine countFlagsMachine)

private theorem ordinary_lp_header_from_dims_machine_computes (G : Instance) (x : Point G) (s t : Fin G.n) :
    ordinaryLPHeaderFromDimsMachine.computes (ordinaryCutDimensionsWord G)
      (natWord (ordinaryCutLP G x s t).1.length ++ natWord (ordinaryCutLP G x s t).2.length) := by
  simp only [ordinaryCutLP, ordinaryCutObjective, List.length_append, List.length_replicate, List.length_ofFn, List.length_map]
  exact concatenate_outputs_machine_computes
    (compose_poly_machines_computes _ _ _ _ _ (ordinary_lp_column_count_machine_computes G)
      (count_unary_nat_word_machine_computes _))
    (compose_poly_machines_computes _ _ _ _ _ (ordinary_lp_row_count_machine_computes G s t)
      (count_unary_nat_word_machine_computes _))

private theorem ordinary_cut_objective_columns (G : Instance) (x : Point G) :
    ordinaryCutObjective G x = List.replicate G.n 0 ++
      (List.replicate G.f (-1 : ℚ) ++ (List.ofFn x).map (fun q => -q)) := by
  unfold ordinaryCutObjective
  rw [List.ofFn_add, List.map_ofFn]
  congr 1
  congr 1
  · rw [← List.ofFn_const G.f (-1 : ℚ)]
    apply congrArg List.ofFn
    funext i
    change -ordinaryCutWeight G x (ordinaryEdgeAt G (Fin.castAdd G.m i)) = -1
    rw [ordinaryEdgeAt, ← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]
    rfl
  · apply congrArg List.ofFn
    funext i
    change -ordinaryCutWeight G x (ordinaryEdgeAt G (Fin.natAdd G.f i)) = -(x i)
    rw [ordinaryEdgeAt, ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]
    rfl

private noncomputable def ordinaryLPObjectiveMachine : PolyMachine :=
  let dims := composePolyMachines keepFrameContextMachine graphUnaryDimensionsMachine
  let n := composePolyMachines dims keepFrameContextMachine
  let counts := composePolyMachines dims takeFramePayloadMachine
  let f := composePolyMachines counts keepFrameContextMachine
  let m := composePolyMachines counts takeFramePayloadMachine
  let guide := composePolyMachines takeFramePayloadMachine keepFrameContextMachine
  let zeros := composePolyMachines n zeroCoefficientsMachine
  let free := composePolyMachines f (mapWordMachine (fun _ => ratWord (-1)) [])
  let paid := composePolyMachines (pairOutputMachine m guide) (mapRationalPrefixMachine negateRationalWordMachine)
  concatenateOutputsMachine zeros (concatenateOutputsMachine free paid)

private theorem ordinary_lp_objective_machine_computes (G : Instance) (x : Point G) (s t : Fin G.n) :
    ordinaryLPObjectiveMachine.computes (ordinaryCutRequestWord G x s t) ((ordinaryCutObjective G x).flatMap ratWord) := by
  let guide := pointWord x
  let ranks := pairedAddressWord s.val t.val
  let shared := slackContextWord guide ranks
  have hGraph := keep_frame_context_machine_computes (graphWord G) shared
  have hDims := compose_poly_machines_computes _ _ _ _ _ hGraph (graph_unary_dimensions_machine_computes G)
  let counts := slackContextWord (unaryNatWord G.f) (unaryNatWord G.m)
  have hN := compose_poly_machines_computes _ _ _ _ _ hDims (keep_frame_context_machine_computes (unaryNatWord G.n) counts)
  have hCounts := compose_poly_machines_computes _ _ _ _ _ hDims (take_frame_payload_computes (unaryNatWord G.n) counts)
  have hF := compose_poly_machines_computes _ _ _ _ _ hCounts
    (keep_frame_context_machine_computes (unaryNatWord G.f) (unaryNatWord G.m))
  have hM := compose_poly_machines_computes _ _ _ _ _ hCounts
    (take_frame_payload_computes (unaryNatWord G.f) (unaryNatWord G.m))
  have hGuide := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes (graphWord G) shared)
    (keep_frame_context_machine_computes guide ranks)
  have hZero := compose_poly_machines_computes _ _ _ _ _ hN (zero_coefficients_machine_computes G.n)
  have hNegOne := map_word_machine_computes (fun _ => ratWord (-1)) [] (unaryNatWord G.f)
  have hFreeWord : ((unaryNatWord G.f).flatMap (fun _ => ratWord (-1))) ++ [] =
      (List.replicate G.f (-1 : ℚ)).flatMap ratWord := by
    simp only [unaryNatWord, List.flatMap_replicate, List.append_nil]
  rw [hFreeWord] at hNegOne
  have hFree := compose_poly_machines_computes _ _ _ _ _ hF hNegOne
  have hNeg := map_rational_prefix_machine_computes negateRationalWordMachine (fun q => ratWord (-q))
    negate_rational_word_machine_computes (List.ofFn x) []
  simp only [List.append_nil, List.length_ofFn] at hNeg
  have hPaid := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hM hGuide) hNeg
  rw [ordinary_cut_objective_columns, List.flatMap_append, List.flatMap_append, List.flatMap_map]
  exact concatenate_outputs_machine_computes hZero (concatenate_outputs_machine_computes hFree hPaid)

private noncomputable def ordinaryBoxBatchMachine (edge : Bool) : PolyMachine :=
  let width := if edge then ordinaryEdgeWidthMachine else keepFrameContextMachine
  let entry := concatenateOutputsMachine (ordinaryBoxRowMachine edge false) (ordinaryBoxRowMachine edge true)
  composePolyMachines (pairOutputMachine width (mapWordMachine (fun b => [b]) [])) (unaryIndexedBatchMachine entry)

private theorem ordinary_box_batch_machine_computes (G : Instance) (edge : Bool) :
    (ordinaryBoxBatchMachine edge).computes (ordinaryCutDimensionsWord G)
      ((if edge then (List.finRange (G.f + G.m)).flatMap fun e => [ordinaryEdgeBox G e false, ordinaryEdgeBox G e true]
        else (List.finRange G.n).flatMap fun v => [ordinaryVertexBox G v false, ordinaryVertexBox G v true]).flatMap
        fun a => encodeListedLPRow (ordinaryCutListedRow G a)) := by
  let dims := ordinaryCutDimensionsWord G
  have hCopy : (mapWordMachine (fun b => [b]) []).computes dims dims := by
    simpa using map_word_machine_computes (fun b => [b]) [] dims
  have finish (edge : Bool) (n : ℕ) (box : Fin n → Bool → PairCutSparseAddresses)
      (hWidth : (if edge then ordinaryEdgeWidthMachine else keepFrameContextMachine).computes dims (unaryNatWord n))
      (hBox : ∀ (i : Fin n) (b : Bool), (ordinaryBoxRowMachine edge b).computes
        (slackContextWord (unaryNatWord i.val) dims) (encodeListedLPRow (ordinaryCutListedRow G (box i b)))) :
      (ordinaryBoxBatchMachine edge).computes dims
        (((List.finRange n).flatMap fun i => [box i false, box i true]).flatMap fun a => encodeListedLPRow (ordinaryCutListedRow G a)) := by
    let emit := fun i : Fin n => encodeListedLPRow (ordinaryCutListedRow G (box i false)) ++
      encodeListedLPRow (ordinaryCutListedRow G (box i true))
    have hEntries := unary_indexed_batch_machine_computes _ n dims emit
      (fun i => concatenate_outputs_machine_computes (hBox i false) (hBox i true))
    have hWord : (List.finRange n).flatMap emit =
        (((List.finRange n).flatMap fun i => [box i false, box i true]).flatMap
          fun a => encodeListedLPRow (ordinaryCutListedRow G a)) := by
      simp only [List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil, emit]
    rw [hWord] at hEntries
    exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hWidth hCopy) hEntries
  cases edge
  · exact finish false G.n (ordinaryVertexBox G)
      (keep_frame_context_machine_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord (G.f + G.m)) []))
      (fun i b => ordinary_box_row_machine_core G i.val false b)
  · exact finish true (G.f + G.m) (ordinaryEdgeBox G) (ordinary_edge_width_machine_computes G)
      (fun i b => ordinary_box_row_machine_core G i.val true b)

private noncomputable def ordinaryGapBatchMachine : PolyMachine :=
  let width := composePolyMachines keepFrameContextMachine ordinaryEdgeWidthMachine
  let entry := concatenateOutputsMachine (ordinaryGapRowMachine false) (ordinaryGapRowMachine true)
  composePolyMachines (pairOutputMachine width (mapWordMachine (fun b => [b]) [])) (unaryIndexedBatchMachine entry)

private theorem ordinary_gap_batch_machine_computes (G : Instance) :
    ordinaryGapBatchMachine.computes (slackContextWord (ordinaryCutDimensionsWord G) (graphWord G))
      (((List.finRange (G.f + G.m)).flatMap fun i => [ordinaryGapRow G i false, ordinaryGapRow G i true]).flatMap
        fun a => encodeListedLPRow (ordinaryCutListedRow G a)) := by
  let dim := ordinaryCutDimensionsWord G
  let shared := slackContextWord dim (graphWord G)
  have hWidth := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes dim (graphWord G)) (ordinary_edge_width_machine_computes G)
  have hCopy : (mapWordMachine (fun b => [b]) []).computes shared shared := by
    simpa using map_word_machine_computes (fun b => [b]) [] shared
  let emit := fun i : OrdinaryEdgeIndex G => encodeListedLPRow (ordinaryCutListedRow G (ordinaryGapRow G i false)) ++
    encodeListedLPRow (ordinaryCutListedRow G (ordinaryGapRow G i true))
  have hEntries := unary_indexed_batch_machine_computes _ (G.f + G.m) shared emit
    (fun i => concatenate_outputs_machine_computes (ordinary_gap_row_machine_computes G i false)
      (ordinary_gap_row_machine_computes G i true))
  have hWord : (List.finRange (G.f + G.m)).flatMap emit =
      (((List.finRange (G.f + G.m)).flatMap fun i => [ordinaryGapRow G i false, ordinaryGapRow G i true]).flatMap
        fun a => encodeListedLPRow (ordinaryCutListedRow G a)) := by
    simp only [List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil, emit]
  rw [hWord] at hEntries
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hWidth hCopy) hEntries

private noncomputable def ordinaryLPRowsMachine : PolyMachine :=
  let dim := ordinary_request_dimensions_machine
  let boxes := composePolyMachines dim (concatenateOutputsMachine (ordinaryBoxBatchMachine false) (ordinaryBoxBatchMachine true))
  let ranks := composePolyMachines takeFramePayloadMachine takeFramePayloadMachine
  let terminals := composePolyMachines (pairOutputMachine dim ranks)
    (concatenateOutputsMachine (ordinaryTerminalRowMachine false) (ordinaryTerminalRowMachine true))
  let gaps := composePolyMachines (pairOutputMachine dim keepFrameContextMachine) ordinaryGapBatchMachine
  concatenateOutputsMachine (concatenateOutputsMachine boxes terminals) gaps

private theorem ordinary_lp_rows_machine_computes (G : Instance) (x : Point G) (s t : Fin G.n) :
    ordinaryLPRowsMachine.computes (ordinaryCutRequestWord G x s t)
      ((ordinaryCutLP G x s t).2.flatMap encodeListedLPRow) := by
  let ranks := pairedAddressWord s.val t.val
  let guide := pointWord x
  let shared := slackContextWord guide ranks
  have hDim := ordinary_request_dimensions_machine_computes G x s t
  have hGraph := keep_frame_context_machine_computes (graphWord G) shared
  have hRanks := compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes (graphWord G) shared)
    (take_frame_payload_computes guide ranks)
  have hBoxes := compose_poly_machines_computes _ _ _ _ _ hDim
    (concatenate_outputs_machine_computes (ordinary_box_batch_machine_computes G false) (ordinary_box_batch_machine_computes G true))
  have hTerminals := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hDim hRanks)
    (concatenate_outputs_machine_computes (ordinary_terminal_row_machine_computes G s t false)
      (ordinary_terminal_row_machine_computes G s t true))
  have hGaps := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hDim hGraph)
    (ordinary_gap_batch_machine_computes G)
  have hRun := concatenate_outputs_machine_computes (concatenate_outputs_machine_computes hBoxes hTerminals) hGaps
  simpa only [ordinaryLPRowsMachine, ordinaryCutLP, ordinaryCutRowOrder, List.flatMap_map, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Bool.false_eq_true, ite_false, ite_true, List.append_assoc] using hRun

private noncomputable def ordinaryCutLPEncoder : PolyMachine :=
  let header := composePolyMachines ordinary_request_dimensions_machine ordinaryLPHeaderFromDimsMachine
  concatenateOutputsMachine header (concatenateOutputsMachine ordinaryLPObjectiveMachine ordinaryLPRowsMachine)

private theorem ordinary_cut_lp_encoder_computes (G : Instance) (x : Point G) (s t : Fin G.n) :
    ordinaryCutLPEncoder.computes (ordinaryCutRequestWord G x s t) (listedLPWord (ordinaryCutLP G x s t)) := by
  have hHeader := compose_poly_machines_computes _ _ _ _ _
    (ordinary_request_dimensions_machine_computes G x s t) (ordinary_lp_header_from_dims_machine_computes G x s t)
  have hRun := concatenate_outputs_machine_computes hHeader
    (concatenate_outputs_machine_computes (ordinary_lp_objective_machine_computes G x s t)
      (ordinary_lp_rows_machine_computes G x s t))
  simpa only [listedLPWord, ordinaryCutLPEncoder, ordinaryCutLP, List.append_assoc] using hRun

end BoundedWeights.ExactLP
