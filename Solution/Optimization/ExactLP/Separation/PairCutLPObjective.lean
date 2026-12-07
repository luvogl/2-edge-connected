module

public import Solution.Optimization.ExactLP.Separation.PairCutLPDualFields
public import Solution.Optimization.ExactLP.Separation.PairCutObjectiveArithmetic
public import Solution.Optimization.ExactLP.Separation.PairCutSparseLPEncoding
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Separation.GadgetCutDual
import all Solution.Optimization.ExactLP.Separation.LPColumnEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutContractionEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutDimensionEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutLPDualFields
import all Solution.Optimization.ExactLP.Separation.PairCutLPOrder
import all Solution.Optimization.ExactLP.Separation.PairCutLPSolver
import all Solution.Optimization.ExactLP.Separation.PairCutObjectiveArithmetic
import all Solution.Optimization.ExactLP.Separation.PairCutSparseEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutSparseLPEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutTerminalEncoding
import all Solution.Optimization.ExactLP.Slack.BoxedLPDivergenceRows
import all Solution.Optimization.ExactLP.Slack.FlowLP
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Slack.LPCertificate
import all Solution.Optimization.ExactLP.Slack.NormalizationEncoding
import all Solution.Optimization.ExactLP.Slack.ObjectiveCoordinateEncoding
import all Solution.Optimization.ExactLP.Slack.OperandLookup
import all Solution.Optimization.ExactLP.Slack.OptimizationReduction
import all Solution.Optimization.ExactLP.Slack.PotentialReport
import all Solution.Optimization.ExactLP.Slack.ResidualQueries

/-! # Objective word for the pair-cut LP -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private noncomputable def pairCutRequestGuideMachine : PolyMachine :=
  composePolyMachines takeFramePayloadMachine keepFrameContextMachine

private theorem pair_cut_request_input_fields (G : Instance) (x : Point G) (s t : G.GadgetVertex)
    (blocks : List (Finset G.GadgetVertex)) :
    keepFrameContextMachine.computes (pairCutRequestWord G x s t blocks) (graphWord G) ∧
      pairCutRequestGuideMachine.computes (pairCutRequestWord G x s t blocks) (pointWord x) := by
  let query := slackContextWord (pairCutTerminalRanksWord G s t) (wordBatch (blocks.map (pairCutBlockMaskWord G)))
  let front := slackContextWord (pointWord x) query
  exact ⟨keep_frame_context_machine_computes (graphWord G) front,
    compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes (graphWord G) front)
      (keep_frame_context_machine_computes (pointWord x) query)⟩

private noncomputable def pairCutRequestDimensionsMachine : PolyMachine :=
  composePolyMachines keepFrameContextMachine graphUnaryDimensionsMachine

private theorem pair_cut_request_dimensions_machine_computes (G : Instance) (x : Point G) (s t : G.GadgetVertex)
    (blocks : List (Finset G.GadgetVertex)) :
    pairCutRequestDimensionsMachine.computes (pairCutRequestWord G x s t blocks)
      (slackUnaryDimensionsWord G.n G.f G.m) :=
  compose_poly_machines_computes _ _ _ _ _ (pair_cut_request_input_fields G x s t blocks).1
    (graph_unary_dimensions_machine_computes G)

private noncomputable def pairCutSlackLPFieldsMachine : PolyMachine :=
  let n := composePolyMachines pairCutRequestDimensionsMachine keepFrameContextMachine
  let zeroShore := composePolyMachines n (mapWordMachine (fun _ => [false]) [])
  let input := concatenateOutputsMachine keepFrameContextMachine
    (concatenateOutputsMachine pairCutRequestGuideMachine zeroShore)
  composePolyMachines (composePolyMachines input boxedSlackLPEncoder) listedLPFieldsMachine

private theorem pair_cut_slack_lp_fields_machine_computes (G : Instance) (x : Point G) (s t : G.GadgetVertex)
    (blocks : List (Finset G.GadgetVertex)) :
    pairCutSlackLPFieldsMachine.computes (pairCutRequestWord G x s t blocks)
      (listedLPFieldsWord (listedBoxedSlackLP G x ∅)) := by
  obtain ⟨hGraph, hPoint⟩ := pair_cut_request_input_fields G x s t blocks
  have hN := compose_poly_machines_computes _ _ _ _ _ (pair_cut_request_dimensions_machine_computes G x s t blocks)
    (keep_frame_context_machine_computes (unaryNatWord G.n)
      (slackContextWord (unaryNatWord G.f) (unaryNatWord G.m)))
  have hMask := map_word_machine_computes (fun _ => [false]) [] (unaryNatWord G.n)
  have hWord : (unaryNatWord G.n).flatMap (fun _ => [false]) ++ [] = shoreWord (G := G) ∅ := by
    simp only [unaryNatWord, List.flatMap_replicate, List.flatten_replicate_singleton, List.append_nil,
      shoreWord, Finset.notMem_empty, decide_false, List.ofFn_const]
  rw [hWord] at hMask
  have hInput := concatenate_outputs_machine_computes hGraph
    (concatenate_outputs_machine_computes hPoint (compose_poly_machines_computes _ _ _ _ _ hN hMask))
  have hLP := boxed_slack_lp_encoder_computes G x (∅ : Shore G)
  rw [List.append_assoc, boxed_slack_lp_word_eq_listed] at hLP
  exact compose_poly_machines_computes _ _ _ _ _ (compose_poly_machines_computes _ _ _ _ _ hInput hLP)
    (listed_lp_fields_machine_computes (listedBoxedSlackLP G x ∅))

private noncomputable def pathObjectiveEntryMachine : PolyMachine :=
  let index := composePolyMachines keepFrameContextMachine countFlagsMachine
  let atIndex := composePolyMachines (concatenateOutputsMachine index takeFramePayloadMachine) rationalLookupMachine
  composePolyMachines atIndex (concatenateOutputsMachine ratWordMinusOneMachine negateRationalWordMachine)

private theorem path_objective_entry_machine_computes (G : Instance) (x : Point G) (e : Fin G.m) :
    pathObjectiveEntryMachine.computes (slackContextWord (unaryNatWord e.val) (pointWord x))
      (ratWord (x e - 1) ++ ratWord (-x e)) := by
  have hIdx := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (unaryNatWord e.val) (pointWord x))
    (count_unary_nat_word_machine_computes e.val)
  have hRead := compose_poly_machines_computes _ _ _ _ _
    (concatenate_outputs_machine_computes hIdx (take_frame_payload_computes (unaryNatWord e.val) (pointWord x)))
    (guide_coordinate_lookup_machine_computes G x e)
  exact compose_poly_machines_computes _ _ _ _ _ hRead
    (concatenate_outputs_machine_computes (rat_word_minus_one_machine_computes (x e))
      (negate_rational_word_machine_computes (x e)))

private noncomputable def pathObjectiveMachine : PolyMachine :=
  let count := composePolyMachines pairCutRequestDimensionsMachine pairCutPaidCountMachine
  composePolyMachines (pairOutputMachine count pairCutRequestGuideMachine) (unaryIndexedBatchMachine pathObjectiveEntryMachine)

private theorem path_objective_machine_computes (G : Instance) (x : Point G) (s t : G.GadgetVertex)
    (blocks : List (Finset G.GadgetVertex)) :
    pathObjectiveMachine.computes (pairCutRequestWord G x s t blocks)
      ((pairCutPaths G).flatMap fun e => ratWord (-gadgetPathWeight G x e)) := by
  have hN := compose_poly_machines_computes _ _ _ _ _ (pair_cut_request_dimensions_machine_computes G x s t blocks)
    (pair_cut_paid_count_machine_computes G)
  have hBatch := unary_indexed_batch_machine_computes pathObjectiveEntryMachine G.m (pointWord x)
    (fun e => ratWord (x e - 1) ++ ratWord (-x e)) (path_objective_entry_machine_computes G x)
  have h := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hN (pair_cut_request_input_fields G x s t blocks).2) hBatch
  simp only [pairCutPaths, listBothOrientations, List.flatMap_assoc, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, gadgetPathWeight, ite_true, ite_false, Bool.false_eq_true, neg_sub]
  exact h

private noncomputable def pairCutMultiplierObjectiveMachine : PolyMachine :=
  let zero := mapWordMachine (fun _ => []) (natWord 0)
  composePolyMachines (pairOutputMachine zero pairCutSlackLPFieldsMachine)
    (listedLPColumnMachine (mapWordMachine (fun b => [b]) []))

private theorem pair_cut_multiplier_objective_machine_computes (G : Instance) (x : Point G) (s t : G.GadgetVertex)
    (blocks : List (Finset G.GadgetVertex)) :
    pairCutMultiplierObjectiveMachine.computes (pairCutRequestWord G x s t blocks) (boxedSlackRHSCoefficientsWord G x) := by
  have hCopy (q : ℚ) : (mapWordMachine (fun b => [b]) []).computes (ratWord q) (ratWord q) := by
    simpa using map_word_machine_computes (fun b => [b]) [] (ratWord q)
  have hColumn := listed_lp_column_machine_computes _ ratWord hCopy (listedBoxedSlackLP G x ∅)
    (boxed_slack_lp_rectangular G x ∅) 0 (Nat.zero_le _)
  rw [boxed_slack_lp_rhs_column] at hColumn
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (constant_word_machine_computes _ (natWord 0))
      (pair_cut_slack_lp_fields_machine_computes G x s t blocks)) hColumn

private noncomputable def pairCutLPObjectiveMachine : PolyMachine :=
  let widths := composePolyMachines pairCutRequestDimensionsMachine pairCutVertexCountMachine
  let zeros := composePolyMachines widths zeroCoefficientsMachine
  concatenateOutputsMachine zeros (concatenateOutputsMachine pathObjectiveMachine pairCutMultiplierObjectiveMachine)

private theorem pair_cut_lp_objective_machine_computes (G : Instance) (x : Point G) (s t : G.GadgetVertex)
    (blocks : List (Finset G.GadgetVertex)) :
    pairCutLPObjectiveMachine.computes (pairCutRequestWord G x s t blocks)
      ((listedPairCutLP G x blocks s t).1.flatMap ratWord) := by
  have hWidth := compose_poly_machines_computes _ _ _ _ _ (pair_cut_request_dimensions_machine_computes G x s t blocks)
    (pair_cut_vertex_count_machine_computes G)
  have hZero := compose_poly_machines_computes _ _ _ _ _ hWidth
    (zero_coefficients_machine_computes (pairCutVertices G).length)
  have hEq : (List.replicate (pairCutVertices G).length (0 : ℚ)).flatMap ratWord =
      (pairCutVertices G).flatMap (fun _ => ratWord 0) := by
    simp only [List.flatMap_def, List.map_replicate, List.map_const']
  rw [hEq] at hZero
  rw [pair_cut_objective_word_split, List.append_assoc]
  exact concatenate_outputs_machine_computes hZero
    (concatenate_outputs_machine_computes (path_objective_machine_computes G x s t blocks)
      (pair_cut_multiplier_objective_machine_computes G x s t blocks))

end BoundedWeights.ExactLP
