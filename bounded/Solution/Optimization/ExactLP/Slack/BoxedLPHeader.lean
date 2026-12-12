module

public import Solution.Optimization.ExactLP.Slack.NormalizationEncoding
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Slack.NormalizationEncoding

/-! # Dimensions and objective of the initial boxed least-slack LP -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private theorem flat_map_constant_length {α β : Type*} (xs : List α) (block : α → List β) (width : ℕ)
    (h : ∀ a ∈ xs, (block a).length = width) : (xs.flatMap block).length = xs.length * width := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul,
      h a List.mem_cons_self, ih (fun a ha => h a (List.mem_cons_of_mem _ ha)), Nat.add_comm]

private theorem slack_lp_pair_order_length (G : Instance) : (slackLPPairOrder G).length = G.n * (G.n - 1) := by
  let vertices := List.finRange G.n
  let includePair (p : Fin G.n × Fin G.n) : Option (SlackFlowPair G) :=
    if h : p.2 ≠ p.1 then some ⟨p, h⟩ else none
  let block (z : Fin G.n) := (vertices.map (fun s => (z, s))).filterMap includePair
  have hWidth (z : Fin G.n) : (block z).length = G.n - 1 := by
    let others := vertices.filter fun s => decide (s ≠ z)
    have hCard : others.toFinset = (univ : Finset (Fin G.n)).erase z := by
      ext v
      simp [others, vertices]
    have hLen := congrArg Finset.card hCard
    have hNodup : others.Nodup := (List.nodup_finRange _).filter _
    rw [List.toFinset_card_of_nodup hNodup, Finset.card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin] at hLen
    have h (vs : List (Fin G.n)) :
        ((vs.map (fun s => (z, s))).filterMap includePair).length =
          (vs.filter (fun s => decide (s ≠ z))).length := by
      induction vs with
      | nil => rfl
      | cons s vs ih =>
        by_cases h : s = z <;> simp [includePair, h] at ih ⊢ <;> exact ih
    change ((vertices.map _).filterMap includePair).length = _
    exact (h vertices).trans hLen
  change ((listCartesian vertices vertices).filterMap includePair).length = _
  rw [listCartesian, List.filterMap_flatMap]
  change (vertices.flatMap block).length = _
  rw [flat_map_constant_length vertices block _ (fun z _ => hWidth z), List.length_finRange]

private theorem slack_lp_columns_length (G : Instance) :
    (slackLPColumnOrder G).length = 2 * G.n + (G.n * G.n) * (slackFlowArcOrder G).length := by
  rw [slack_column_order_eq]
  simp only [List.length_map, List.length_append, list_orientations_length, List.length_finRange, list_cartesian_length]

private theorem slack_lp_rows_length (G : Instance) :
    (slackLPRowOrder G).length = 2 * G.n + 2 +
      G.n * (G.n - 1) * (2 * (slackFlowArcOrder G).length + 2 * G.n + 1) + 2 * (slackLPColumnOrder G).length := by
  let width := 2 * (slackFlowArcOrder G).length + 2 * G.n + 1
  let block (p : SlackFlowPair G) : List (SlackFlowPair G ×
        ((SlackNetworkArc G × Bool) ⊕ ((Fin G.n × Bool) ⊕ Unit))) :=
    (listBothOrientations (slackFlowArcOrder G)).map (fun a => (p, .inl a)) ++
      (listBothOrientations (List.finRange G.n)).map (fun v => (p, .inr (.inl v))) ++ [(p, .inr (.inr ()))]
  have hBlock (p : SlackFlowPair G) : (block p).length = width := by
    simp only [block, List.length_append, List.length_map, list_orientations_length,
      List.length_finRange, List.length_singleton, width]
  have h := flat_map_constant_length (slackLPPairOrder G) block width (fun p _ => hBlock p)
  unfold slackLPRowOrder
  simp only [List.length_append, List.length_map, list_orientations_length, List.length_finRange,
    List.length_cons, List.length_nil]
  change 2 * G.n + 2 + ((slackLPPairOrder G).flatMap block).length + 2 * (slackLPColumnOrder G).length = _
  rw [h, slack_lp_pair_order_length]

private noncomputable def slackFlowColumnCountMachine : PolyMachine :=
  let width := keepFrameContextMachine
  let pairs := unaryProductMachine width width
  unaryProductMachine pairs unaryFlowArcCountMachine

private theorem slack_flow_column_count_machine_computes (G : Instance) :
    slackFlowColumnCountMachine.computes (slackUnaryDimensionsWord G.n G.f G.m)
      (unaryNatWord ((G.n * G.n) * (slackFlowArcOrder G).length)) := by
  have hWidth := keep_frame_context_machine_computes (unaryNatWord G.n)
    (slackContextWord (unaryNatWord G.f) (unaryNatWord G.m))
  have hArcs := unary_flow_arc_count_machine_computes G.n G.f G.m
  rw [← slack_flow_arc_order_length G] at hArcs
  exact unary_product_machine_computes (unary_product_machine_computes hWidth hWidth) hArcs

private noncomputable def slackLPColumnCountMachine : PolyMachine :=
  let width := keepFrameContextMachine
  unarySumMachine (unarySumMachine width width) slackFlowColumnCountMachine

private theorem slack_lp_column_count_machine_computes (G : Instance) :
    slackLPColumnCountMachine.computes (slackUnaryDimensionsWord G.n G.f G.m) (unaryNatWord (slackLPColumnOrder G).length) := by
  have hWidth := keep_frame_context_machine_computes (unaryNatWord G.n)
    (slackContextWord (unaryNatWord G.f) (unaryNatWord G.m))
  rw [slack_lp_columns_length, two_mul]
  exact unary_sum_machine_computes (unary_sum_machine_computes hWidth hWidth) (slack_flow_column_count_machine_computes G)

private noncomputable def slackLPRowCountMachine : PolyMachine :=
  let width := keepFrameContextMachine
  let smaller := composePolyMachines width dropHeadMachine
  let pairs := unaryProductMachine width smaller
  let potential := unarySumMachine width width
  let arcRows := unarySumMachine unaryFlowArcCountMachine unaryFlowArcCountMachine
  let two := mapWordMachine (fun _ => []) (unaryNatWord 2)
  let one := mapWordMachine (fun _ => []) (unaryNatWord 1)
  let perPair := unarySumMachine (unarySumMachine arcRows potential) one
  let base := unarySumMachine (unarySumMachine potential two) (unaryProductMachine pairs perPair)
  let boxes := unarySumMachine slackLPColumnCountMachine slackLPColumnCountMachine
  unarySumMachine base boxes

private theorem slack_lp_row_count_machine_computes (G : Instance) :
    slackLPRowCountMachine.computes (slackUnaryDimensionsWord G.n G.f G.m) (unaryNatWord (slackLPRowOrder G).length) := by
  let dims := slackUnaryDimensionsWord G.n G.f G.m
  have hWidth := keep_frame_context_machine_computes (unaryNatWord G.n)
    (slackContextWord (unaryNatWord G.f) (unaryNatWord G.m))
  have hTail := drop_head_machine_computes (unaryNatWord G.n)
  have hSmall : (unaryNatWord G.n).tail = unaryNatWord (G.n - 1) := by
    cases hN : G.n with
    | zero => rfl
    | succ n => simp only [unaryNatWord, List.replicate_succ, List.tail_cons, Nat.add_sub_cancel]
  rw [hSmall] at hTail
  have hPairs := unary_product_machine_computes hWidth (compose_poly_machines_computes _ _ _ _ _ hWidth hTail)
  have hPotential := unary_sum_machine_computes hWidth hWidth
  have hArcs := unary_flow_arc_count_machine_computes G.n G.f G.m
  rw [← slack_flow_arc_order_length G] at hArcs
  have hArcRows := unary_sum_machine_computes hArcs hArcs
  have hPer := unary_sum_machine_computes (unary_sum_machine_computes hArcRows hPotential)
    (constant_word_machine_computes dims (unaryNatWord 1))
  have hBase := unary_sum_machine_computes
    (unary_sum_machine_computes hPotential (constant_word_machine_computes dims (unaryNatWord 2)))
    (unary_product_machine_computes hPairs hPer)
  have hBox := slack_lp_column_count_machine_computes G
  have h := unary_sum_machine_computes hBase (unary_sum_machine_computes hBox hBox)
  simpa only [slackLPRowCountMachine, slack_lp_rows_length, two_mul, slackUnaryDimensionsWord] using h

private theorem slack_lp_objective_potential_coefficient (G : Instance) (Z : Shore G)
    (v : Fin G.n) (sign : Bool) :
    slackLPObjectiveVector G Z (.inl (v, sign)) = if v ∈ Z then (if sign then -1 else 1) else 0 := by
  let a : SlackFlowColumn G := .inl (v, sign)
  let unit : SlackFlowColumn G → ℚ := Pi.single a 1
  have hProj (w : Fin G.n) (b : Bool) :
      unit (.inl (w, b)) = if w = v ∧ b = sign then 1 else 0 := by
    by_cases he : w = v ∧ b = sign
    · rw [ite_eq_left he]
      obtain ⟨rfl, rfl⟩ := he
      exact Pi.single_eq_same _ _
    · have hNe : (Sum.inl (w, b) : SlackFlowColumn G) ≠ a := by
        intro h
        exact he (Prod.mk.inj (Sum.inl.inj h))
      rw [ite_eq_right he]
      exact Pi.single_eq_of_ne hNe _
  change slackLPObjective G Z unit = _
  simp only [slackLPObjective, slackLPPotential, LinearMap.sum_apply, LinearMap.sub_apply, slackLPPrice, LinearMap.proj_apply, hProj]
  rw [sum_sub_distrib]
  cases sign <;> by_cases hv : v ∈ Z <;> simp [hv, sum_ite_eq']

private theorem slack_lp_objective_flow_coefficient (G : Instance) (Z : Shore G) (a : (Fin G.n × Fin G.n) × SlackNetworkArc G) :
    slackLPObjectiveVector G Z (.inr a) = 0 := by
  have h (v : Fin G.n) (b : Bool) :
      (Pi.single (Sum.inr a) (1 : ℚ) : SlackFlowColumn G → ℚ) (.inl (v, b)) = 0 :=
    Pi.single_eq_of_ne Sum.inl_ne_inr _
  simp only [slackLPObjectiveVector, slackLPObjective, slackLPPotential, LinearMap.sum_apply, LinearMap.sub_apply,
    slackLPPrice, LinearMap.proj_apply, h, sub_self, sum_const_zero]

private def potentialObjectiveWord (inside : Bool) : Word :=
  if inside then ratWord 1 ++ ratWord (-1) else ratWord 0 ++ ratWord 0

private theorem slack_lp_objective_word (G : Instance) (Z : Shore G) :
    (slackLPColumnOrder G).flatMap (fun a => ratWord (slackLPObjectiveVector G Z a)) =
      (shoreWord Z).flatMap potentialObjectiveWord ++
        (List.replicate ((G.n * G.n) * (slackFlowArcOrder G).length) (0 : ℚ)).flatMap ratWord := by
  let vertices := List.finRange G.n
  let arcs := slackFlowArcOrder G
  let flows := listCartesian (listCartesian vertices vertices) arcs
  have hFlowLength : flows.length = (G.n * G.n) * arcs.length := by
    simp only [flows, vertices, list_cartesian_length, List.length_finRange]
  rw [slack_column_order_eq, List.flatMap_append, List.flatMap_map, List.flatMap_map]
  have hPotential (v : Fin G.n) :
      ratWord (slackLPObjectiveVector G Z (.inl (v, false))) ++ ratWord (slackLPObjectiveVector G Z (.inl (v, true))) =
        potentialObjectiveWord (decide (v ∈ Z)) := by
    by_cases h : v ∈ Z <;> simp [slack_lp_objective_potential_coefficient, potentialObjectiveWord, h]
  have hPotentials : ((listBothOrientations vertices).flatMap
      (fun a => ratWord (slackLPObjectiveVector G Z (.inl a)))) = (shoreWord Z).flatMap potentialObjectiveWord := by
    simp only [listBothOrientations, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hPotential, shoreWord, List.ofFn_eq_map, List.flatMap_map, vertices]
  have hFlows : (flows.flatMap (fun a => ratWord (slackLPObjectiveVector G Z (.inr a)))) =
      (List.replicate ((G.n * G.n) * arcs.length) (0 : ℚ)).flatMap ratWord := by
    have he : (flows.map fun a => slackLPObjectiveVector G Z (.inr a)) = List.replicate flows.length (0 : ℚ) := by
      simp only [slack_lp_objective_flow_coefficient, List.map_const']
    rw [← hFlowLength, ← he, List.flatMap_map]
  change (listBothOrientations vertices).flatMap (fun a => ratWord (slackLPObjectiveVector G Z (.inl a))) ++
    flows.flatMap (fun a => ratWord (slackLPObjectiveVector G Z (.inr a))) = _
  rw [hPotentials, hFlows]

private def boxedSlackLPHeaderWord (G : Instance) (Z : Shore G) : Word :=
  natWord (slackLPColumnOrder G).length ++ natWord (slackLPRowOrder G).length ++
    (slackLPColumnOrder G).flatMap fun a => ratWord (slackLPObjectiveVector G Z a)

private noncomputable def boxedSlackLPHeaderFromFieldsMachine : PolyMachine :=
  let dims := keepFrameContextMachine
  let colCount := composePolyMachines dims (composePolyMachines slackLPColumnCountMachine countFlagsMachine)
  let rowCount := composePolyMachines dims (composePolyMachines slackLPRowCountMachine countFlagsMachine)
  let potential := composePolyMachines takeFramePayloadMachine (mapWordMachine potentialObjectiveWord [])
  let flow := composePolyMachines dims
    (composePolyMachines slackFlowColumnCountMachine (mapWordMachine (fun _ => ratWord 0) []))
  concatenateOutputsMachine (concatenateOutputsMachine colCount rowCount) (concatenateOutputsMachine potential flow)

private theorem boxed_slack_lp_header_from_fields_machine_computes (G : Instance) (Z : Shore G) :
    boxedSlackLPHeaderFromFieldsMachine.computes
      (slackContextWord (slackUnaryDimensionsWord G.n G.f G.m) (shoreWord Z)) (boxedSlackLPHeaderWord G Z) := by
  let dims := slackUnaryDimensionsWord G.n G.f G.m
  let shore := shoreWord Z
  have hDims := keep_frame_context_machine_computes dims shore
  have hCols := compose_poly_machines_computes _ _ _ _ _ hDims (compose_poly_machines_computes _ _ _ _ _
    (slack_lp_column_count_machine_computes G) (count_unary_nat_word_machine_computes _))
  have hRows := compose_poly_machines_computes _ _ _ _ _ hDims (compose_poly_machines_computes _ _ _ _ _
    (slack_lp_row_count_machine_computes G) (count_unary_nat_word_machine_computes _))
  have hPotential := map_word_machine_computes potentialObjectiveWord [] shore
  rw [List.append_nil] at hPotential
  have hFlows := compose_poly_machines_computes _ _ _ _ _ hDims (compose_poly_machines_computes _ _ _ _ _
    (slack_flow_column_count_machine_computes G) (constant_rational_encoding_from_ticks _ 0))
  have h := concatenate_outputs_machine_computes (concatenate_outputs_machine_computes hCols hRows)
    (concatenate_outputs_machine_computes
      (compose_poly_machines_computes _ _ _ _ _ (take_frame_payload_computes dims shore) hPotential) hFlows)
  simpa only [boxedSlackLPHeaderFromFieldsMachine, boxedSlackLPHeaderWord, slack_lp_objective_word, dims, shore] using h

private noncomputable def boxedSlackLPHeaderMachine : PolyMachine :=
  let dims := composePolyMachines slackInputGraphMachine graphUnaryDimensionsMachine
  let fields := pairOutputMachine dims slackInputAfterGuideMachine
  composePolyMachines fields boxedSlackLPHeaderFromFieldsMachine

/-- Emit both dimensions and the full objective in the specified column order. -/
private theorem boxed_slack_lp_header_machine_computes (G : Instance) (x : Point G) (Z : Shore G) :
    boxedSlackLPHeaderMachine.computes (graphWord G ++ pointWord x ++ shoreWord Z) (boxedSlackLPHeaderWord G Z) := by
  rw [List.append_assoc]
  have hDims := compose_poly_machines_computes _ _ _ _ _ (slack_input_graph_machine_computes G (pointWord x ++ shoreWord Z))
    (graph_unary_dimensions_machine_computes G)
  have hShore := slack_input_after_guide_machine_computes G x (shoreWord Z)
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hDims hShore)
    (boxed_slack_lp_header_from_fields_machine_computes G Z)

private theorem boxed_slack_lp_word_split (G : Instance) (x : Point G) (Z : Shore G) :
    boxedSlackLPWord G x Z = boxedSlackLPHeaderWord G Z ++ (listedBoxedSlackLP G x Z).2.flatMap encodeListedLPRow := by
  simp only [boxedSlackLPWord, boxedSlackLPHeaderWord, listedBoxedSlackLP, List.flatMap_map, encodeListedLPRow]

end BoundedWeights.ExactLP
