module

public import Solution.Optimization.ExactLP.Separation.PairCutRowLayout
public import Solution.Optimization.ExactLP.Slack.BoxedLPCapacityRows
public import Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Machines.BinaryIndices
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Separation.PairCutLPMatrix
import all Solution.Optimization.ExactLP.Separation.PairCutLPOrder
import all Solution.Optimization.ExactLP.Separation.PairCutLPSolver
import all Solution.Optimization.ExactLP.Separation.PairCutRowLayout
import all Solution.Optimization.ExactLP.Slack.BoxedLPCapacityRows
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Slack.LPCertificate

/-! # Dense words for the sparse pair-cut rows -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def differenceCoefficients (width positive negative : ℕ) : List ℚ :=
  List.ofFn fun j : Fin width => addressCoefficient j.val positive - addressCoefficient j.val negative

private def differenceFieldsWord (width positive negative : ℕ) : Word :=
  slackContextWord (unaryNatWord width) (slackContextWord (natWord negative) (natWord positive))

private noncomputable def differenceCoefficientEntryMachine : PolyMachine :=
  let rank := composePolyMachines keepFrameContextMachine countFlagsMachine
  composePolyMachines (pairOutputMachine takeFramePayloadMachine rank) arcUpperCoefficientMachine

private theorem difference_coefficient_entry_machine_computes (positive negative : ℕ)
    {width : ℕ} (i : Fin width) :
    differenceCoefficientEntryMachine.computes
      (slackContextWord (unaryNatWord i.val) (slackContextWord (natWord negative) (natWord positive)))
      (ratWord (addressCoefficient i.val positive - addressCoefficient i.val negative)) := by
  let ends := slackContextWord (natWord negative) (natWord positive)
  have hRank := compose_poly_machines_computes _ _ _ _ _
    (keep_frame_context_machine_computes (unaryNatWord i.val) ends)
    (count_unary_nat_word_machine_computes i.val)
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (take_frame_payload_computes (unaryNatWord i.val) ends) hRank)
    (arc_upper_coefficient_machine_computes negative positive i.val)

private noncomputable def differenceCoefficientsMachine : PolyMachine :=
  unaryIndexedBatchMachine differenceCoefficientEntryMachine

private theorem difference_coefficients_machine_computes (width positive negative : ℕ) :
    differenceCoefficientsMachine.computes (differenceFieldsWord width positive negative)
      ((differenceCoefficients width positive negative).flatMap ratWord) := by
  have h := unary_indexed_batch_machine_computes differenceCoefficientEntryMachine width
    (slackContextWord (natWord negative) (natWord positive))
    (fun i => ratWord (addressCoefficient i.val positive - addressCoefficient i.val negative))
    (difference_coefficient_entry_machine_computes positive negative)
  simpa only [differenceCoefficientsMachine, differenceFieldsWord, differenceCoefficients, List.ofFn_eq_map,
    List.flatMap_map, Function.comp_def] using h

private noncomputable def zeroCoefficientsMachine : PolyMachine :=
  mapWordMachine (fun _ => ratWord 0) []

private theorem zero_coefficients_machine_computes (width : ℕ) :
    zeroCoefficientsMachine.computes (unaryNatWord width)
      ((List.replicate width (0 : ℚ)).flatMap ratWord) := by
  simpa only [zeroCoefficientsMachine, unaryNatWord, List.flatMap_replicate, List.append_nil] using
    map_word_machine_computes (fun _ => ratWord 0) [] (unaryNatWord width)

private structure PairCutSparseAddresses where
  rhs : ℚ
  vertexPositive : ℕ
  vertexNegative : ℕ
  pathPositive : ℕ
  pathNegative : ℕ

private def pairCutSparseFieldsWord (G : Instance) (a : PairCutSparseAddresses) : Word :=
  slackContextWord (ratWord a.rhs)
    (slackContextWord (differenceFieldsWord (pairCutVertices G).length a.vertexPositive a.vertexNegative)
      (slackContextWord (differenceFieldsWord (pairCutPaths G).length a.pathPositive a.pathNegative)
        (unaryNatWord (slackLPRowOrder G).length)))

private def pairCutSparseListedRow (G : Instance) (a : PairCutSparseAddresses) : ℚ × List ℚ :=
  (a.rhs, differenceCoefficients (pairCutVertices G).length a.vertexPositive a.vertexNegative ++
    (differenceCoefficients (pairCutPaths G).length a.pathPositive a.pathNegative ++
      List.replicate (slackLPRowOrder G).length 0))

private noncomputable def pairCutSparseRowMachine : PolyMachine :=
  let front := takeFramePayloadMachine
  let middle := composePolyMachines front takeFramePayloadMachine
  let vertices := composePolyMachines (composePolyMachines front keepFrameContextMachine) differenceCoefficientsMachine
  let paths := composePolyMachines (composePolyMachines middle keepFrameContextMachine) differenceCoefficientsMachine
  let multipliers := composePolyMachines (composePolyMachines middle takeFramePayloadMachine) zeroCoefficientsMachine
  concatenateOutputsMachine keepFrameContextMachine
    (concatenateOutputsMachine vertices (concatenateOutputsMachine paths multipliers))

private theorem pair_cut_sparse_row_machine_computes (G : Instance) (a : PairCutSparseAddresses) :
    pairCutSparseRowMachine.computes (pairCutSparseFieldsWord G a)
      (encodeListedLPRow (pairCutSparseListedRow G a)) := by
  let v := differenceFieldsWord (pairCutVertices G).length a.vertexPositive a.vertexNegative
  let p := differenceFieldsWord (pairCutPaths G).length a.pathPositive a.pathNegative
  let m := unaryNatWord (slackLPRowOrder G).length
  let tail := slackContextWord p m
  let front := slackContextWord v tail
  have hRhs := keep_frame_context_machine_computes (ratWord a.rhs) front
  have hFront := take_frame_payload_computes (ratWord a.rhs) front
  have hMiddle := compose_poly_machines_computes _ _ _ _ _ hFront (take_frame_payload_computes v tail)
  have hV := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hFront (keep_frame_context_machine_computes v tail))
    (difference_coefficients_machine_computes (pairCutVertices G).length a.vertexPositive a.vertexNegative)
  have hP := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hMiddle (keep_frame_context_machine_computes p m))
    (difference_coefficients_machine_computes (pairCutPaths G).length a.pathPositive a.pathNegative)
  have hM := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hMiddle (take_frame_payload_computes p m))
    (zero_coefficients_machine_computes (slackLPRowOrder G).length)
  simpa only [pairCutSparseRowMachine, pairCutSparseFieldsWord, front, tail, v, p, m,
    encodeListedLPRow, pairCutSparseListedRow, List.flatMap_append] using
    concatenate_outputs_machine_computes hRhs
      (concatenate_outputs_machine_computes hV (concatenate_outputs_machine_computes hP hM))

end BoundedWeights.ExactLP
