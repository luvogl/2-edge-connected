module

public import Solution.Optimization.ExactLP.Separation.PairCutRowLayout
public import Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Separation.PairCutLPMatrix
import all Solution.Optimization.ExactLP.Separation.PairCutLPOrder
import all Solution.Optimization.ExactLP.Separation.PairCutLPSolver
import all Solution.Optimization.ExactLP.Separation.PairCutRowLayout
import all Solution.Optimization.ExactLP.Separation.SlackDualMultipliers
import all Solution.Optimization.ExactLP.Slack.BoxedLPBasicRows
import all Solution.Optimization.ExactLP.Slack.BoxedLPHeader
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.IndexedWordBatch
import all Solution.Optimization.ExactLP.Slack.LPCertificate
import all Solution.Optimization.ExactLP.Slack.ResidualQueries

/-! # Encoding the pair-cut coordinate bounds -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def pairCutBoxColumnWord (G : Instance) (x : Point G) (s t : G.GadgetVertex)
    (a : PairCutVariable G) : Word :=
  encodeListedLPRow (pairCutListedRow G x s t (.box a false)) ++
    encodeListedLPRow (pairCutListedRow G x s t (.box a true))

private theorem pair_cut_box_column_machine_computes (G : Instance) (x : Point G)
    (s t : G.GadgetVertex) (i : Fin (pairCutColumnOrder G).length) (sizing : Word)
    (hWidth : sizing.length = (pairCutColumnOrder G).length) (cap : ℚ)
    (hCap : pairCutVariableCap G (pairCutColumnOrder G)[i.val] = cap) :
    boxCoordinateEntryMachine.computes (slackContextWord (ratWord (-cap)) (shoreSelectorIndex i.val ++ sizing))
      (pairCutBoxColumnWord G x s t (pairCutColumnOrder G)[i.val]) := by
  let query := shoreSelectorIndex i.val ++ sizing
  have hQuery := take_frame_payload_computes (ratWord (-cap)) query
  have hLower := compose_poly_machines_computes _ _ _ _ _ hQuery
    (lower_coordinate_entry_machine_computes sizing hWidth i)
  have hUpper := concatenate_outputs_machine_computes (keep_frame_context_machine_computes (ratWord (-cap)) query)
    (compose_poly_machines_computes _ _ _ _ _ hQuery (coordinate_coefficients_machine_computes sizing hWidth i (-1)))
  have h := concatenate_outputs_machine_computes hLower hUpper
  unfold pairCutBoxColumnWord
  have hLo : pairCutListedRow G x s t (.box (pairCutColumnOrder G)[i.val] false) =
      (0, coordinateCoefficients i 1) := by
    apply Prod.ext
    · rfl
    · exact pair_cut_box_row_coefficients G x s t i false
  have hHi : pairCutListedRow G x s t (.box (pairCutColumnOrder G)[i.val] true) =
      (-cap, coordinateCoefficients i (-1)) := by
    apply Prod.ext
    · change -pairCutVariableCap G (pairCutColumnOrder G)[i.val] = -cap
      rw [hCap]
    · exact pair_cut_box_row_coefficients G x s t i true
  rw [hLo, hHi]
  exact h

private noncomputable def pairCutBoxAtOffsetMachine : PolyMachine :=
  let rank := keepFrameContextMachine
  let shared := takeFramePayloadMachine
  let offset := composePolyMachines shared keepFrameContextMachine
  let data := composePolyMachines shared takeFramePayloadMachine
  let cap := composePolyMachines data keepFrameContextMachine
  let sizing := composePolyMachines data takeFramePayloadMachine
  let query := composePolyMachines (pairOutputMachine (unarySumMachine offset rank) sizing)
    unframeUnarySelectorMachine
  composePolyMachines (pairOutputMachine cap query) boxCoordinateEntryMachine

private theorem pair_cut_box_at_offset_machine_computes (G : Instance) (x : Point G)
    (s t : G.GadgetVertex) (offset i : ℕ) (hi : offset + i < (pairCutColumnOrder G).length)
    (cap : ℚ) (hCap : pairCutVariableCap G (pairCutColumnOrder G)[offset + i] = cap) :
    let width := (pairCutColumnOrder G).length
    pairCutBoxAtOffsetMachine.computes
      (slackContextWord (unaryNatWord i)
        (slackContextWord (unaryNatWord offset) (slackContextWord (ratWord (-cap)) (unaryNatWord width))))
      (pairCutBoxColumnWord G x s t (pairCutColumnOrder G)[offset + i]) := by
  let width := (pairCutColumnOrder G).length
  let data := slackContextWord (ratWord (-cap)) (unaryNatWord width)
  let shared := slackContextWord (unaryNatWord offset) data
  have hRank := keep_frame_context_machine_computes (unaryNatWord i) shared
  have hShared := take_frame_payload_computes (unaryNatWord i) shared
  have hOffset := compose_poly_machines_computes _ _ _ _ _ hShared
    (keep_frame_context_machine_computes (unaryNatWord offset) data)
  have hData := compose_poly_machines_computes _ _ _ _ _ hShared
    (take_frame_payload_computes (unaryNatWord offset) data)
  have hCapOut := compose_poly_machines_computes _ _ _ _ _ hData
    (keep_frame_context_machine_computes (ratWord (-cap)) (unaryNatWord width))
  have hSizing := compose_poly_machines_computes _ _ _ _ _ hData
    (take_frame_payload_computes (ratWord (-cap)) (unaryNatWord width))
  have hQuery := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (unary_sum_machine_computes hOffset hRank) hSizing)
    (unframe_unary_selector_machine_computes (offset + i) (unaryNatWord width))
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hCapOut hQuery)
    (pair_cut_box_column_machine_computes G x s t ⟨offset + i, hi⟩ (unaryNatWord width)
      (List.length_replicate ..) cap hCap)

private theorem pair_cut_box_group_computes (G : Instance) (x : Point G) (s t : G.GadgetVertex)
    (pre group post : List (PairCutVariable G))
    (hCols : pairCutColumnOrder G = pre ++ (group ++ post))
    (cap : ℚ) (hCap : ∀ a ∈ group, pairCutVariableCap G a = cap) :
    (unaryIndexedBatchMachine pairCutBoxAtOffsetMachine).computes
      (slackContextWord (unaryNatWord group.length)
        (slackContextWord (unaryNatWord pre.length)
          (slackContextWord (ratWord (-cap)) (unaryNatWord (pairCutColumnOrder G).length))))
      (group.flatMap (pairCutBoxColumnWord G x s t)) := by
  let shared := slackContextWord (unaryNatWord pre.length)
    (slackContextWord (ratWord (-cap)) (unaryNatWord (pairCutColumnOrder G).length))
  let out := fun i : Fin group.length => pairCutBoxColumnWord G x s t group[i.val]
  have hEntry (i : Fin group.length) :
      pairCutBoxAtOffsetMachine.computes (slackContextWord (unaryNatWord i.val) shared) (out i) := by
    have hi : pre.length + i.val < (pairCutColumnOrder G).length := by
      simp only [hCols, List.length_append]
      omega
    have he : (pairCutColumnOrder G)[pre.length + i.val] = group[i.val] := by
      simp only [hCols, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem_append_left i.isLt]
    have h := pair_cut_box_at_offset_machine_computes G x s t pre.length i.val hi cap
      (he.symm ▸ hCap group[i.val] (List.getElem_mem _))
    simpa only [shared, out, he] using h
  have hBatch := unary_indexed_batch_machine_computes pairCutBoxAtOffsetMachine group.length shared out hEntry
  have he := List.ofFn_getElem_eq_map group (pairCutBoxColumnWord G x s t)
  rw [List.ofFn_eq_map] at he
  have hOut : (List.finRange group.length).flatMap out = group.flatMap (pairCutBoxColumnWord G x s t) :=
    congrArg List.flatten he
  rw [hOut] at hBatch
  exact hBatch

private def pairCutBoxFieldsWord (G : Instance) : Word :=
  slackContextWord (unaryNatWord (pairCutFrontOrder G).length)
    (slackContextWord (unaryNatWord (pairCutMultiplierOrder G).length)
      (ratWord (-(slackDualMultiplierBound G : ℚ))))

private noncomputable def pairCutBoxGroupMachine (multipliers : Bool) : PolyMachine :=
  let front := keepFrameContextMachine
  let tail := takeFramePayloadMachine
  let back := composePolyMachines tail keepFrameContextMachine
  let sizing := unarySumMachine front back
  let count := if multipliers then back else front
  let offset := if multipliers then front else mapWordMachine (fun _ => []) []
  let cap := if multipliers then composePolyMachines tail takeFramePayloadMachine
    else mapWordMachine (fun _ => []) (ratWord (-1))
  composePolyMachines (pairOutputMachine count (pairOutputMachine offset (pairOutputMachine cap sizing)))
    (unaryIndexedBatchMachine pairCutBoxAtOffsetMachine)

private theorem pair_cut_box_group_rows_computes (G : Instance) (x : Point G) (s t : G.GadgetVertex)
    (multipliers : Bool) :
    (pairCutBoxGroupMachine multipliers).computes (pairCutBoxFieldsWord G)
      (((if multipliers then pairCutMultiplierOrder G else pairCutFrontOrder G)).flatMap
        (pairCutBoxColumnWord G x s t)) := by
  let front := pairCutFrontOrder G
  let back := pairCutMultiplierOrder G
  let cap := ratWord (-(slackDualMultiplierBound G : ℚ))
  let remainder := slackContextWord (unaryNatWord back.length) cap
  have hFront := keep_frame_context_machine_computes (unaryNatWord front.length) remainder
  have hRest := take_frame_payload_computes (unaryNatWord front.length) remainder
  have hBack := compose_poly_machines_computes _ _ _ _ _ hRest
    (keep_frame_context_machine_computes (unaryNatWord back.length) cap)
  have hSize := unary_sum_machine_computes hFront hBack
  rw [← List.length_append, ← pair_cut_column_order_split G] at hSize
  cases multipliers
  · have hOff := constant_word_machine_computes (pairCutBoxFieldsWord G) []
    have hCap := constant_word_machine_computes (pairCutBoxFieldsWord G) (ratWord (-1))
    exact compose_poly_machines_computes _ _ _ _ _
      (pair_output_machine_computes _ _ _ _ _ hFront
        (pair_output_machine_computes _ _ _ _ _ hOff (pair_output_machine_computes _ _ _ _ _ hCap hSize)))
      (pair_cut_box_group_computes G x s t [] front back (pair_cut_column_order_split G) 1
        (fun _ h => pair_cut_front_order_cap G h))
  · have hCap := compose_poly_machines_computes _ _ _ _ _ hRest
      (take_frame_payload_computes (unaryNatWord back.length) cap)
    have hSplit : pairCutColumnOrder G = front ++ (back ++ []) := by
      simpa only [List.append_nil] using (pair_cut_column_order_split G)
    exact compose_poly_machines_computes _ _ _ _ _
      (pair_output_machine_computes _ _ _ _ _ hBack
        (pair_output_machine_computes _ _ _ _ _ hFront (pair_output_machine_computes _ _ _ _ _ hCap hSize)))
      (pair_cut_box_group_computes G x s t front back [] hSplit (slackDualMultiplierBound G : ℚ)
        (fun _ h => pair_cut_multiplier_order_cap G h))

private noncomputable def pairCutBoxRowsMachine : PolyMachine :=
  concatenateOutputsMachine (pairCutBoxGroupMachine false) (pairCutBoxGroupMachine true)

private theorem pair_cut_box_rows_machine_computes (G : Instance) (x : Point G) (s t : G.GadgetVertex) :
    pairCutBoxRowsMachine.computes (pairCutBoxFieldsWord G)
      (((listBothOrientations (pairCutColumnOrder G)).map (fun (a, b) => PairCutRow.box a b)).flatMap
        (fun row => encodeListedLPRow (pairCutListedRow G x s t row))) := by
  have h := concatenate_outputs_machine_computes
    (pair_cut_box_group_rows_computes G x s t false) (pair_cut_box_group_rows_computes G x s t true)
  simp only [pairCutBoxRowsMachine, pair_cut_column_order_split G, List.flatMap_append, List.flatMap_map,
    listBothOrientations, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  change PolyMachine.computes _ _ ((pairCutFrontOrder G).flatMap (pairCutBoxColumnWord G x s t) ++
    (pairCutMultiplierOrder G).flatMap (pairCutBoxColumnWord G x s t))
  simpa only [Bool.false_eq_true, ite_false, ite_true] using h

end BoundedWeights.ExactLP
