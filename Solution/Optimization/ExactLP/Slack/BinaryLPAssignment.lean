module

public import Solution.Optimization.ExactLP.Slack.BinaryLPAssignmentStep
import all Solution.Optimization.ExactLP.Slack.BinaryLPAssignmentStep
import Solution.Optimization.ExactLP.Imports

/-! # Exact polynomial-time recovery of a bounded LP assignment -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def assignmentAt (values : List ℚ) (index : ℕ) : ℚ :=
  values[index]?.getD 0

private theorem assignment_at_getElem (values : List ℚ) (index : ℕ) (h : index < values.length) :
    assignmentAt values index = values[index] := by
  simp only [assignmentAt, List.getElem?_eq_getElem h, Option.getD_some]

set_option maxHeartbeats 700000 in
private theorem lp_assignment_fold_trace (base : ListedRationalLP) (hrBase : ListedLPRectangular base)
    (axes : List (Fin base.1.length)) (lp : ListedRationalLP) (known : List ℚ)
    (hr : ListedLPRectangular lp) (hb : ListedLPBounded lp) (hf : ∃ values, ListedLPFeasible lp values)
    (hFace : ListedLPFaceOf lp base)
    (hBudget : (slackContextWord (lpAssignmentStateWord lp known) []).length +
      axes.length * lpAssignmentStepGrowth (listedLPWord base).length ≤ lpAssignmentFoldWidth (listedLPWord base).length) :
    let width := lpAssignmentFoldWidth (listedLPWord base).length
    ∃ (values : List ℚ) (final : ListedRationalLP), ListedLPFeasible final values ∧
      ListedLPFaceOf final lp ∧
      (∀ other, ListedLPFeasible final other →
        ∀ i ∈ axes, assignmentAt other i.val = assignmentAt values i.val) ∧
      (∀ before j after, axes = before ++ j :: after →
        ∀ other, ListedLPFeasible lp other →
          (∀ i ∈ before, assignmentAt other i.val = assignmentAt values i.val) →
          assignmentAt other j.val ≤ assignmentAt values j.val) ∧
      let result := lpAssignmentStateWord final (known ++ axes.map (fun i => assignmentAt values i.val))
      (slackContextWord result []).length ≤ width ∧
      WidthPreservingWordFold lpAssignmentStepMachine (paddedFramedWord width (lpAssignmentStateWord lp known))
        (axes.map (fun i => shoreSelectorIndex i.val)) (paddedFramedWord width result) := by
  let bits := (listedLPWord base).length
  let width := lpAssignmentFoldWidth bits
  induction axes generalizing lp known with
  | nil =>
    obtain ⟨values, hv⟩ := hf
    have hFit : (slackContextWord (lpAssignmentStateWord lp known) []).length ≤ width := by
      simpa only [List.length_nil, Nat.zero_mul, Nat.add_zero] using hBudget
    let state := paddedFramedWord width (lpAssignmentStateWord lp known)
    have hNil : WidthPreservingWordFold lpAssignmentStepMachine state [] state := .nil _
    refine ⟨values, lp, hv, ListedLPFaceOf.refl lp, by simp, by simp, ?_, ?_⟩
    · simpa only [List.map_nil, List.append_nil] using hFit
    · simpa only [List.map_nil, List.append_nil, state] using hNil
  | cons j axes ih =>
    let axis : Fin lp.1.length := ⟨j.val, hFace.sameWidth.symm ▸ j.isLt⟩
    let coordinate := listedLPCoordinateObjective lp axis
    have hFit : (slackContextWord (lpAssignmentStateWord lp known) []).length ≤ width :=
      (Nat.le_add_right _ _).trans hBudget
    obtain ⟨optimum, hOpt, hStep⟩ := lp_assignment_step_machine_computes lp axis known width hr hb hf hFit
    let t := listedDot coordinate.1 optimum
    let next := listedLPObjectiveFloor coordinate t
    have hLength : (ratWord t).length ≤ listedLPEntryLengthBound bits :=
      listed_lp_face_coordinate_value_length base lp hrBase hr hb hFace axis optimum hOpt
    have hGrowth := lp_assignment_state_growth base lp hFace axis known t hLength
    have hNextBudget : (slackContextWord (lpAssignmentStateWord next (known ++ [t])) []).length +
        axes.length * lpAssignmentStepGrowth bits ≤ width := by
      change _ + _ ≤ lpAssignmentFoldWidth bits
      change (slackContextWord (lpAssignmentStateWord lp known) []).length +
        (axes.length + 1) * lpAssignmentStepGrowth bits ≤ lpAssignmentFoldWidth bits at hBudget
      rw [Nat.add_mul, Nat.one_mul] at hBudget
      dsimp only at hGrowth
      change (slackContextWord (lpAssignmentStateWord next (known ++ [t])) []).length ≤
        (slackContextWord (lpAssignmentStateWord lp known) []).length + lpAssignmentStepGrowth bits at hGrowth
      omega
    have hCoordRect := listed_lp_coordinate_objective_rectangular lp axis hr
    have hCoordBounded := listed_lp_coordinate_objective_bounded lp axis hb
    have hNextFeas : ListedLPFeasible next optimum :=
      (listed_lp_objective_floor_feasible coordinate t optimum).mpr ⟨hOpt.1, le_rfl⟩
    have hNextFace := (listed_lp_optimal_face_is_face coordinate optimum hOpt).trans
      (listed_lp_coordinate_is_face lp axis)
    obtain ⟨values, final, hv, hFaceFinal, hFixed, hLex, hFinal, hRest⟩ := ih next (known ++ [t])
      (listed_lp_objective_floor_rectangular coordinate t hCoordRect)
      (listed_lp_objective_floor_bounded coordinate t hCoordBounded) ⟨optimum, hNextFeas⟩
      (hNextFace.trans hFace) hNextBudget
    have hCoordinate (other : List ℚ) (ho : ListedLPFeasible lp other) :
        listedDot coordinate.1 other = assignmentAt other j.val := by
      change listedDot (coordinateLPObjective axis) other = assignmentAt other axis.val
      rw [coordinate_lp_objective_list axis other ho.1, assignment_at_getElem]
    have hAt (other : List ℚ) (ho : ListedLPFeasible final other) : t = assignmentAt other j.val := by
      have hBest := (listed_lp_optimal_face_feasible coordinate optimum other hOpt).mp
        (hFaceFinal.feasible other ho)
      have hFeasible := (listed_lp_coordinate_objective_feasible lp axis other).mp hBest.1
      have hEq : t = listedDot coordinate.1 other := (hBest.2 optimum hOpt.1).antisymm (hOpt.2 other hBest.1)
      exact hEq.trans (hCoordinate other hFeasible)
    have hPrefix : known ++ (j :: axes).map (fun i => assignmentAt values i.val) =
        (known ++ [t]) ++ axes.map (fun i => assignmentAt values i.val) := by
      simp only [List.map_cons, ← hAt values hv, List.append_assoc, List.singleton_append]
    refine ⟨values, final, hv, hFaceFinal.trans hNextFace, ?_, ?_, ?_, ?_⟩
    · intro other ho i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact (hAt other ho).symm.trans (hAt values hv)
      · exact hFixed other ho i hi
    · intro before i after hAxes other ho hAgree
      cases before with
      | nil =>
        obtain ⟨rfl, _⟩ := List.cons.inj hAxes
        rw [← hCoordinate other ho, ← hAt values hv]
        exact hOpt.2 other ((listed_lp_coordinate_objective_feasible lp axis other).mpr ho)
      | cons b before =>
        obtain ⟨rfl, hTail⟩ := List.cons.inj hAxes
        have hHead : assignmentAt other j.val = t := (hAgree j (List.mem_cons_self ..)).trans (hAt values hv).symm
        have hOtherNext : ListedLPFeasible next other :=
          (listed_lp_objective_floor_feasible coordinate t other).mpr
            ⟨(listed_lp_coordinate_objective_feasible lp axis other).mpr ho, by
              rw [hCoordinate other ho, hHead]⟩
        exact hLex before i after hTail other hOtherNext (fun b hb => hAgree b (List.mem_cons_of_mem j hb))
    · rwa [hPrefix]
    · rw [hPrefix, List.map_cons]
      exact .cons hStep (by simp only [paddedFramedWord, resized_binary_word_length, width, bits]) hRest

private noncomputable def lpAssignmentFoldWidthMachine : PolyMachine :=
  let bits := unaryLengthMachine
  let const n := mapWordMachine (fun _ => []) (unaryNatWord n)
  let scale n m := unaryProductMachine (const n) m
  let entry := unarySumMachine (scale 4 lpPrecisionTicksMachine) (const 7)
  let growth := unarySumMachine (unarySumMachine (scale 56 bits) (scale 6 entry)) (const 8)
  let initial := unarySumMachine (scale 4 bits) (const 3)
  unarySumMachine initial (unaryProductMachine bits growth)

private theorem lp_assignment_fold_width_machine_computes (word : Word) :
    lpAssignmentFoldWidthMachine.computes word (unaryNatWord (lpAssignmentFoldWidth word.length)) := by
  have hBits := unary_length_machine_computes word
  have hConst (n : ℕ) := constant_word_machine_computes word (unaryNatWord n)
  have hEntry := unary_sum_machine_computes (unary_product_machine_computes (hConst 4)
    (lp_precision_ticks_machine_computes word)) (hConst 7)
  have hGrowth := unary_sum_machine_computes
    (unary_sum_machine_computes (unary_product_machine_computes (hConst 56) hBits)
      (unary_product_machine_computes (hConst 6) hEntry)) (hConst 8)
  have hInitial := unary_sum_machine_computes (unary_product_machine_computes (hConst 4) hBits) (hConst 3)
  exact unary_sum_machine_computes hInitial (unary_product_machine_computes hBits hGrowth)

private noncomputable def lpAssignmentSetupMachine : PolyMachine :=
  let input := mapWordMachine (fun b => [b]) []
  let blank := mapWordMachine (fun _ => []) []
  let framed := pairOutputMachine (pairOutputMachine input blank) blank
  let initial := composePolyMachines (pairOutputMachine lpAssignmentFoldWidthMachine framed) resizeBinaryWordMachine
  let axes := composePolyMachines listedLPDimensionTicksMachine insideIndexMachine
  pairOutputMachine initial axes

private theorem lp_assignment_setup_machine_computes (lp : ListedRationalLP) :
    let input := listedLPWord lp
    let width := lpAssignmentFoldWidth input.length
    lpAssignmentSetupMachine.computes input
      (slackContextWord (paddedFramedWord width (lpAssignmentStateWord lp []))
        (wordBatch ((List.finRange lp.1.length).map (fun j => shoreSelectorIndex j.val)))) := by
  let input := listedLPWord lp
  let width := lpAssignmentFoldWidth input.length
  have hCopy := map_word_machine_computes (fun b => [b]) [] input
  rw [List.flatMap_singleton', List.append_nil] at hCopy
  have hBlank := constant_word_machine_computes input []
  have hFramed := pair_output_machine_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hCopy hBlank) hBlank
  have hInitial := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (lp_assignment_fold_width_machine_computes input) hFramed)
    (resize_binary_word_machine_computes width (slackContextWord (lpAssignmentStateWord lp []) []))
  have hAxes := compose_poly_machines_computes _ _ _ _ _ (listed_lp_dimension_ticks_machine_computes lp)
    (unary_index_batch_machine_computes lp.1.length)
  exact pair_output_machine_computes _ _ _ _ _ hInitial hAxes

private theorem lp_assignment_initial_budget (lp : ListedRationalLP) :
    (slackContextWord (lpAssignmentStateWord lp []) []).length + lp.1.length * lpAssignmentStepGrowth (listedLPWord lp).length ≤
      lpAssignmentFoldWidth (listedLPWord lp).length := by
  have h := Nat.mul_le_mul_right (lpAssignmentStepGrowth (listedLPWord lp).length) (listed_lp_dimensions_le_wire lp).1
  simp only [lpAssignmentStateWord, slack_context_word_length, List.flatMap_nil, List.length_nil, Nat.add_zero,
    lpAssignmentFoldWidth]
  omega

private noncomputable def lpFeasibleAssignmentMachine : PolyMachine :=
  composePolyMachines (composePolyMachines lpAssignmentSetupMachine (wordFoldMachine lpAssignmentStepMachine))
    (composePolyMachines keepFrameContextMachine takeFramePayloadMachine)

private theorem lp_feasible_assignment_lex_vertex_machine_computes (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (hb : ListedLPBounded lp) (hf : ∃ values, ListedLPFeasible lp values) :
    ∃ values, ListedLPVertex lp values ∧
      (∀ other, ListedLPFeasible lp other → ∀ j : Fin lp.1.length,
        (∀ i < j.val, assignmentAt other i = assignmentAt values i) →
        assignmentAt other j.val ≤ assignmentAt values j.val) ∧
      lpFeasibleAssignmentMachine.computes (listedLPWord lp) (values.flatMap ratWord) := by
  let width := lpAssignmentFoldWidth (listedLPWord lp).length
  let axes := List.finRange lp.1.length
  have hBudget := lp_assignment_initial_budget lp
  rw [← List.length_finRange (n := lp.1.length)] at hBudget
  obtain ⟨values, final, hv, hFace, hFixed, hLex, hFit, hTrace⟩ :=
    lp_assignment_fold_trace lp hr axes lp [] hr hb hf (ListedLPFaceOf.refl lp) hBudget
  have hVertex : ListedLPVertex lp values := hFace.vertex _ ⟨hv, by
    intro a b ha _ _
    apply List.ext_getElem
    · exact ha.1.trans hv.1.symm
    · intro i hi hj
      let axis : Fin lp.1.length := ⟨i, (ha.1.trans hFace.sameWidth) ▸ hi⟩
      simpa only [axis, assignment_at_getElem a i hi, assignment_at_getElem values i hj]
        using hFixed a ha axis (List.mem_finRange axis)⟩
  have hValues : axes.map (fun j => assignmentAt values j.val) = values := by
    apply List.ext_getElem
    · simp only [axes, List.length_map, List.length_finRange]
      exact (hv.1.trans hFace.sameWidth).symm
    · intro i hi hj
      simp only [axes, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      exact assignment_at_getElem values i hj
  simp only [List.nil_append, hValues] at hFit hTrace
  have hFold := word_fold_machine_computes lpAssignmentStepMachine _ _ _ hTrace
  have hRead := compose_poly_machines_computes _ _ _ _ _
    (keep_padded_framed_word_computes width (lpAssignmentStateWord final values) hFit)
    (take_frame_payload_computes (listedLPWord final) (values.flatMap ratWord))
  refine ⟨values, hVertex, ?_, compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (lp_assignment_setup_machine_computes lp) hFold) hRead⟩
  intro other ho j hAgree
  have hj : j.val < axes.length := by simpa only [axes, List.length_finRange] using j.isLt
  have hGet : axes[j.val] = j := by simp [axes]
  have hSplit := List.take_append_drop j.val axes
  rw [List.drop_eq_getElem_cons hj, hGet] at hSplit
  apply hLex (axes.take j.val) j (axes.drop (j.val + 1)) hSplit.symm other ho
  intro i hi
  obtain ⟨k, hk, hkEq⟩ := List.mem_iff_getElem.mp hi
  have hk' : k < j.val := (by simpa only [List.length_take_of_le hj.le] using hk)
  have hiEq : i.val = k := by
    simpa only [List.getElem_take, axes, List.getElem_finRange, Fin.val_cast] using congrArg Fin.val hkEq.symm
  rw [hiEq]
  exact hAgree k hk'

private theorem lp_feasible_assignment_vertex_machine_computes (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (hb : ListedLPBounded lp) (hf : ∃ values, ListedLPFeasible lp values) :
    ∃ values, ListedLPVertex lp values ∧
      lpFeasibleAssignmentMachine.computes (listedLPWord lp) (values.flatMap ratWord) := by
  obtain ⟨values, hVertex, _, hRun⟩ := lp_feasible_assignment_lex_vertex_machine_computes lp hr hb hf
  exact ⟨values, hVertex, hRun⟩

private theorem lp_feasible_assignment_machine_computes (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (hb : ListedLPBounded lp) (hf : ∃ values, ListedLPFeasible lp values) :
    ∃ values, ListedLPFeasible lp values ∧
      lpFeasibleAssignmentMachine.computes (listedLPWord lp) (values.flatMap ratWord) := by
  obtain ⟨values, hVertex, hRun⟩ := lp_feasible_assignment_vertex_machine_computes lp hr hb hf
  exact ⟨values, hVertex.1, hRun⟩

private noncomputable def binaryBoundedLPOptimizer : PolyMachine :=
  composePolyMachines lpOptimalFaceMachine lpFeasibleAssignmentMachine

private theorem binary_bounded_lp_optimizer_lex_computes (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (hb : ListedLPBounded lp) (hf : ∃ values, ListedLPFeasible lp values) :
    ∃ values, ListedLPOptimal lp values ∧
      (∀ other, ListedLPOptimal lp other → ∀ j : Fin lp.1.length,
        (∀ i < j.val, assignmentAt other i = assignmentAt values i) →
        assignmentAt other j.val ≤ assignmentAt values j.val) ∧
      binaryBoundedLPOptimizer.computes (listedLPWord lp) (values.flatMap ratWord) := by
  obtain ⟨optimum, hOpt, hFace⟩ := lp_optimal_face_machine_computes lp hr hb hf
  let t := listedDot lp.1 optimum
  let face := listedLPObjectiveFloor lp t
  have hFeasible : ListedLPFeasible face optimum := (listed_lp_optimal_face_feasible lp optimum optimum hOpt).mpr hOpt
  obtain ⟨assignment, hVertex, hLex, hRun⟩ := lp_feasible_assignment_lex_vertex_machine_computes face
    (listed_lp_objective_floor_rectangular lp t hr) (listed_lp_objective_floor_bounded lp t hb) ⟨optimum, hFeasible⟩
  refine ⟨assignment, (listed_lp_optimal_face_feasible lp optimum assignment hOpt).mp hVertex.1,
    ?_,
    compose_poly_machines_computes _ _ _ _ _ hFace hRun⟩
  intro other hOther j hAgree
  exact hLex other ((listed_lp_optimal_face_feasible lp optimum other hOpt).mpr hOther) j hAgree

/-- Exact polynomial-time optimization returns all coordinates in order,
using the input LP to bound every later objective restriction. -/
private theorem binary_bounded_lp_optimizer_computes : ComputesBoundedListedLPs binaryBoundedLPOptimizer := by
  intro lp hr hb hf
  obtain ⟨values, hOptimal, _, hRun⟩ := binary_bounded_lp_optimizer_lex_computes lp hr hb hf
  exact ⟨values, hOptimal, hRun⟩

end BoundedWeights.ExactLP
