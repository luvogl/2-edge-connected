module

public import Solution.Optimization.ExactLP.Separation.PairCutBoxEncoding
import all Solution.Optimization.ExactLP.Machines.BinaryIndices
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Separation.PairCutBoxEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutLPMatrix
import all Solution.Optimization.ExactLP.Separation.PairCutLPOrder
import all Solution.Optimization.ExactLP.Separation.PairCutLPSolver
import all Solution.Optimization.ExactLP.Separation.PairCutRowLayout
import all Solution.Optimization.ExactLP.Separation.SlackDualMultipliers
import all Solution.Optimization.ExactLP.Slack.BoxedLPHeader
import all Solution.Optimization.ExactLP.Slack.FlowLP
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.LPCertificate
import all Solution.Optimization.ExactLP.Slack.ResidualQueries

/-! # Reading dimensions and the multiplier bound from a graph word -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private noncomputable def pairCutPaidCountMachine : PolyMachine :=
  composePolyMachines takeFramePayloadMachine takeFramePayloadMachine

private theorem pair_cut_paid_count_machine_computes (G : Instance) :
    pairCutPaidCountMachine.computes (slackUnaryDimensionsWord G.n G.f G.m) (unaryNatWord G.m) :=
  compose_poly_machines_computes _ _ _ _ _
    (take_frame_payload_computes (unaryNatWord G.n)
      (slackContextWord (unaryNatWord G.f) (unaryNatWord G.m)))
    (take_frame_payload_computes (unaryNatWord G.f) (unaryNatWord G.m))

private noncomputable def pairCutVertexCountMachine : PolyMachine :=
  unarySumMachine keepFrameContextMachine pairCutPaidCountMachine

private theorem pair_cut_vertex_count_machine_computes (G : Instance) :
    pairCutVertexCountMachine.computes (slackUnaryDimensionsWord G.n G.f G.m)
      (unaryNatWord (pairCutVertices G).length) := by
  rw [pair_cut_vertices_length]
  exact unary_sum_machine_computes (keep_frame_context_machine_computes (unaryNatWord G.n)
    (slackContextWord (unaryNatWord G.f) (unaryNatWord G.m))) (pair_cut_paid_count_machine_computes G)

private noncomputable def pairCutPathCountMachine : PolyMachine :=
  unarySumMachine pairCutPaidCountMachine pairCutPaidCountMachine

private theorem pair_cut_path_count_machine_computes (G : Instance) :
    pairCutPathCountMachine.computes (slackUnaryDimensionsWord G.n G.f G.m)
      (unaryNatWord (pairCutPaths G).length) := by
  rw [pair_cut_paths_length, two_mul]
  exact unary_sum_machine_computes (pair_cut_paid_count_machine_computes G)
    (pair_cut_paid_count_machine_computes G)

private noncomputable def pairCutFrontCountMachine : PolyMachine :=
  unarySumMachine pairCutVertexCountMachine pairCutPathCountMachine

private theorem pair_cut_front_count_machine_computes (G : Instance) :
    pairCutFrontCountMachine.computes (slackUnaryDimensionsWord G.n G.f G.m)
      (unaryNatWord (pairCutFrontOrder G).length) := by
  rw [pair_cut_front_order_length, ← pair_cut_vertices_length, ← pair_cut_paths_length]
  exact unary_sum_machine_computes (pair_cut_vertex_count_machine_computes G)
    (pair_cut_path_count_machine_computes G)

private noncomputable def unarySlackMultiplierBoundMachine : PolyMachine :=
  let verts := keepFrameContextMachine
  let arcs := unaryFlowArcCountMachine
  let one := mapWordMachine (fun _ => []) (unaryNatWord 1)
  let perShore := unarySumMachine (unarySumMachine verts (unarySumMachine arcs arcs)) one
  unarySumMachine (unaryProductMachine (unaryProductMachine verts verts) perShore) one

private theorem unary_slack_multiplier_bound_machine_computes (G : Instance) :
    unarySlackMultiplierBoundMachine.computes (slackUnaryDimensionsWord G.n G.f G.m)
      (unaryNatWord (slackDualMultiplierBound G)) := by
  let dims := slackUnaryDimensionsWord G.n G.f G.m
  have hv := keep_frame_context_machine_computes (unaryNatWord G.n)
    (slackContextWord (unaryNatWord G.f) (unaryNatWord G.m))
  have ha := unary_flow_arc_count_machine_computes G.n G.f G.m
  have hArc : Fintype.card (SlackNetworkArc G) = 2 * (G.f + G.m) + 2 * G.n := by
    simp only [SlackNetworkArc, Arc, Edge, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, Nat.mul_comm]
  rw [← hArc] at ha
  have hOne := constant_word_machine_computes dims (unaryNatWord 1)
  have hp := unary_sum_machine_computes (unary_sum_machine_computes hv (unary_sum_machine_computes ha ha)) hOne
  have h := unary_sum_machine_computes (unary_product_machine_computes
    (unary_product_machine_computes hv hv) hp) hOne
  simpa only [unarySlackMultiplierBoundMachine, slackDualMultiplierBound, slackShoreRowBound,
    two_mul, pow_two, dims, slackUnaryDimensionsWord] using h

private noncomputable def negativeSlackMultiplierCapMachine : PolyMachine :=
  let magnitude := composePolyMachines unarySlackMultiplierBoundMachine countFlagsMachine
  let numerator := composePolyMachines magnitude (addWordPrefixMachine [true])
  concatenateOutputsMachine numerator (mapWordMachine (fun _ => []) (natWord 1))

private theorem negative_slack_multiplier_cap_machine_computes (G : Instance) :
    negativeSlackMultiplierCapMachine.computes (slackUnaryDimensionsWord G.n G.f G.m)
      (ratWord (-(slackDualMultiplierBound G : ℚ))) := by
  let dims := slackUnaryDimensionsWord G.n G.f G.m
  let cap := slackDualMultiplierBound G
  have hPositive : 0 < cap := Nat.succ_pos _
  have hInt : (0 : ℤ) < (cap : ℤ) := by exact_mod_cast hPositive
  have hWire : ratWord (-(cap : ℚ)) = ([true] ++ natWord cap) ++ natWord 1 := by
    simp only [ratWord, intWord, Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den, Rat.num_natCast,
      Rat.den_natCast, Int.natAbs_neg, Int.natAbs_natCast, neg_lt_zero, hInt, decide_true,
      List.singleton_append]
  rw [hWire]
  have hMagnitude := compose_poly_machines_computes _ _ _ _ _
    (unary_slack_multiplier_bound_machine_computes G) (count_unary_nat_word_machine_computes cap)
  exact concatenate_outputs_machine_computes
    (compose_poly_machines_computes _ _ _ _ _ hMagnitude (add_word_prefix_machine_computes [true] (natWord cap)))
    (constant_word_machine_computes dims (natWord 1))

private noncomputable def pairCutBoxFieldsMachine : PolyMachine :=
  composePolyMachines graphUnaryDimensionsMachine
    (pairOutputMachine pairCutFrontCountMachine
      (pairOutputMachine slackLPRowCountMachine negativeSlackMultiplierCapMachine))

private theorem pair_cut_box_fields_machine_computes (G : Instance) :
    pairCutBoxFieldsMachine.computes (graphWord G) (pairCutBoxFieldsWord G) := by
  have hBack := slack_lp_row_count_machine_computes G
  have he : (pairCutMultiplierOrder G).length = (slackLPRowOrder G).length := List.length_map _
  rw [← he] at hBack
  exact compose_poly_machines_computes _ _ _ _ _ (graph_unary_dimensions_machine_computes G)
    (pair_output_machine_computes _ _ _ _ _ (pair_cut_front_count_machine_computes G)
      (pair_output_machine_computes _ _ _ _ _ hBack (negative_slack_multiplier_cap_machine_computes G)))

private noncomputable def pairCutGraphBoxRowsMachine : PolyMachine :=
  composePolyMachines pairCutBoxFieldsMachine pairCutBoxRowsMachine

/-- The complete block of coordinate bounds is computed from the graph. -/
private theorem pair_cut_graph_box_rows_machine_computes (G : Instance) (x : Point G) (s t : G.GadgetVertex) :
    pairCutGraphBoxRowsMachine.computes (graphWord G)
      (((listBothOrientations (pairCutColumnOrder G)).map (fun (a, b) => PairCutRow.box a b)).flatMap
        (fun r => encodeListedLPRow (pairCutListedRow G x s t r))) :=
  compose_poly_machines_computes _ _ _ _ _ (pair_cut_box_fields_machine_computes G)
    (pair_cut_box_rows_machine_computes G x s t)

end BoundedWeights.ExactLP
