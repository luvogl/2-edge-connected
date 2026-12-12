module

public import Solution.Optimization.ExactLP.Separation.GadgetWorklistStep
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Separation.GadgetSearchEncoding
import all Solution.Optimization.ExactLP.Separation.GadgetWorklistStep
import all Solution.Optimization.ExactLP.Separation.OddCutWorklist
import all Solution.Optimization.ExactLP.Separation.PairCutContractionEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutLPOrder
import all Solution.Optimization.ExactLP.Separation.PairCutRowLayout
import all Solution.Optimization.ExactLP.Slack.BoxedLPHeader
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.ResidualQueries
import all Solution.Optimization.ExactLP.WordEncoding

/-! # Bounds on the encoded odd-cut worklist -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def gadgetSearchRoot (G : Instance) : OddCutTask G.GadgetVertex :=
  ⟨[], G.parityTerminals⟩

private def gadgetSearchSteps (n : ℕ) : ℕ := 2 * n + 1

private def gadgetTaskWidth (n : ℕ) : ℕ := (6 * n + 1) * (n + 1)

private def gadgetSearchWidth (n : ℕ) : ℕ :=
  2 * (1 + (2 * gadgetTaskWidth n + 1) * gadgetSearchSteps n) + 1

private theorem gadget_search_root_card_le (G : Instance) :
    (gadgetSearchRoot G).terminals.card ≤ (pairCutVertices G).length := by
  simpa only [gadgetSearchRoot, pair_cut_vertices_length, Fintype.card_sum, Fintype.card_fin] using
    Finset.card_le_univ G.parityTerminals

private theorem encoded_search_root_state_valid (G : Instance) (cost : Finset G.GadgetVertex → ℚ)
    (root : OddCutTask G.GadgetVertex) (hEmpty : root.blocks = []) (hEven : root.terminals.card % 2 = 0) :
    encodedOddCutStateValid G cost root (.inr [root]) := by
  have hRoot : OddCutTask.Valid root cost 1 root := by
    refine ⟨?_, hEven, le_rfl, fun _ h => h⟩
    intro B h
    rw [hEmpty] at h
    exact (List.not_mem_nil h).elim
  refine ⟨?_, ?_⟩
  · intro job hJob
    have hEq : job = root := List.mem_singleton.mp hJob
    subst job
    exact hRoot
  · exact ⟨fun h => ⟨root, List.mem_cons_self, h⟩,
      fun ⟨job, hJob, h⟩ => (List.mem_singleton.mp hJob) ▸ h⟩

private theorem gadget_search_root_state_valid (G : Instance) (x : Point G) :
    gadgetOddCutStateValid G x (gadgetSearchRoot G) (.inr [gadgetSearchRoot G]) :=
  encoded_search_root_state_valid G (G.gadgetObjective x) (gadgetSearchRoot G)
    rfl (gadget_capacity_and_parity G x ∅).2.2.1

private theorem pair_cut_block_mask_length (G : Instance) (Y : Finset G.GadgetVertex) :
    (pairCutBlockMaskWord G Y).length = 3 * (pairCutVertices G).length := by
  unfold pairCutBlockMaskWord pairCutBlockEntries wordBatch
  rw [List.flatMap_map]
  have h := flat_map_constant_length (pairCutVertices G)
    (fun v => batchEntryWord [decide (v ∈ Y)]) 3
    (fun v _ => by rw [batch_entry_word_length]; rfl)
  exact h.trans (Nat.mul_comm _ _)

private theorem gadget_block_list_length (G : Instance) (blocks : List (Finset G.GadgetVertex)) :
    (gadgetBlockListWord G blocks).length = (6 * (pairCutVertices G).length + 1) * blocks.length := by
  unfold gadgetBlockListWord wordBatch
  rw [List.flatMap_map]
  have h := flat_map_constant_length blocks (fun B => batchEntryWord (pairCutBlockMaskWord G B))
    (6 * (pairCutVertices G).length + 1) (fun B _ => by
      rw [batch_entry_word_length, pair_cut_block_mask_length]
      omega)
  exact h.trans (Nat.mul_comm _ _)

private theorem gadget_task_word_length (G : Instance) (task : OddCutTask G.GadgetVertex)
    (hBound : task.blocks.length ≤ (pairCutVertices G).length) :
    (gadgetOddCutTaskWord G task).length ≤ gadgetTaskWidth (pairCutVertices G).length := by
  rw [gadgetOddCutTaskWord, slack_context_word_length, pair_cut_block_mask_length,
    gadget_block_list_length, gadgetTaskWidth]
  let stride := 6 * (pairCutVertices G).length + 1
  have h := Nat.mul_le_mul_left stride (Nat.add_le_add_right hBound 1)
  rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (stride * task.blocks.length) stride] at h
  rw [show 2 * (3 * (pairCutVertices G).length) + 1 = stride by dsimp only [stride]; omega]
  exact h

private theorem gadget_task_batch_length (G : Instance) (tasks : List (OddCutTask G.GadgetVertex))
    (hBound : ∀ job ∈ tasks, job.blocks.length ≤ (pairCutVertices G).length) :
    (wordBatch (tasks.map (gadgetOddCutTaskWord G))).length ≤
      (2 * gadgetTaskWidth (pairCutVertices G).length + 1) * tasks.length := by
  induction tasks with
  | nil => exact le_rfl
  | cons job jobs ih =>
    rw [List.map_cons, word_batch_cons_eq_context, slack_context_word_length, List.length_cons, Nat.mul_add, Nat.mul_one]
    have hHead := gadget_task_word_length G job (hBound job List.mem_cons_self)
    have hRest := ih (fun t ht => hBound t (List.mem_cons_of_mem job ht))
    omega

private theorem encoded_search_state_fits (G : Instance) (cost : Finset G.GadgetVertex → ℚ)
    (root : OddCutTask G.GadgetVertex) (hEmpty : root.blocks = []) (state : OddCutDecision G.GadgetVertex)
    (hValid : encodedOddCutStateValid G cost root state)
    (hMeasure : gadgetOddCutWeight G state ≤ gadgetSearchSteps (pairCutVertices G).length) :
    (slackContextWord (gadgetOddCutDecisionWord G state) []).length ≤ gadgetSearchWidth (pairCutVertices G).length := by
  let n := (pairCutVertices G).length
  let maxBatch := (2 * gadgetTaskWidth n + 1) * gadgetSearchSteps n
  have hSize : (gadgetOddCutDecisionWord G state).length ≤ 1 + maxBatch := by
    cases state with
    | inl Y =>
      have hTask : 6 * n + 1 ≤ gadgetTaskWidth n := by
        unfold gadgetTaskWidth
        exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ n)
      have hMax : 2 * gadgetTaskWidth n + 1 ≤ maxBatch := by
        apply Nat.le_mul_of_pos_right
        simp [gadgetSearchSteps]
      simp only [gadgetOddCutDecisionWord, List.length_cons, pair_cut_block_mask_length]
      omega
    | inr tasks =>
      have hTasks : OddCutWorklist.Valid root cost 1 tasks := hValid
      have hLen : tasks.length ≤ gadgetSearchSteps n :=
        (odd_cut_worklist_length_le_weight tasks).trans hMeasure
      have hBlocks (job : OddCutTask G.GadgetVertex) (hj : job ∈ tasks) : job.blocks.length ≤ n := by
        have hBudget := (hTasks.tasks_valid job hj).block_bound
        have hLimit : root.terminals.card ≤ n := by
          simpa only [n, pair_cut_vertices_length, Fintype.card_sum, Fintype.card_fin] using
            Finset.card_le_univ root.terminals
        simp only [hEmpty, List.length_nil, Nat.zero_add] at hBudget
        omega
      have hSize' := (gadget_task_batch_length G tasks hBlocks).trans
        (Nat.mul_le_mul_left (2 * gadgetTaskWidth n + 1) hLen)
      change (wordBatch (tasks.map (gadgetOddCutTaskWord G))).length + 1 ≤ 1 + maxBatch
      rw [Nat.add_comm 1 maxBatch]
      exact Nat.add_le_add_right hSize' 1
  rw [slack_context_word_length, List.length_nil, Nat.add_zero]
  change _ ≤ 2 * (1 + maxBatch) + 1
  omega

private theorem gadget_search_state_fits (G : Instance) (x : Point G) (state : OddCutDecision G.GadgetVertex)
    (hValid : gadgetOddCutStateValid G x (gadgetSearchRoot G) state)
    (hMeasure : gadgetOddCutWeight G state ≤ gadgetSearchSteps (pairCutVertices G).length) :
    (slackContextWord (gadgetOddCutDecisionWord G state) []).length ≤ gadgetSearchWidth (pairCutVertices G).length :=
  encoded_search_state_fits G (G.gadgetObjective x) (gadgetSearchRoot G) rfl state hValid hMeasure

private noncomputable def gadgetSearchStepsMachine : PolyMachine :=
  let copy := mapWordMachine (fun b => [b]) []
  let two := mapWordMachine (fun _ => []) (unaryNatWord 2)
  let one := mapWordMachine (fun _ => []) (unaryNatWord 1)
  unarySumMachine (unaryProductMachine two copy) one

private theorem gadget_search_steps_machine_computes (n : ℕ) :
    gadgetSearchStepsMachine.computes (unaryNatWord n) (unaryNatWord (gadgetSearchSteps n)) := by
  have hCopy : (mapWordMachine (fun b => [b]) []).computes (unaryNatWord n) (unaryNatWord n) := by
    simpa using map_word_machine_computes (fun b => [b]) [] (unaryNatWord n)
  exact unary_sum_machine_computes (unary_product_machine_computes
    (constant_word_machine_computes (unaryNatWord n) (unaryNatWord 2)) hCopy)
    (constant_word_machine_computes (unaryNatWord n) (unaryNatWord 1))

private noncomputable def gadgetSearchWidthMachine : PolyMachine :=
  let copy := mapWordMachine (fun b => [b]) []
  let constant k := mapWordMachine (fun _ => []) (unaryNatWord k)
  let one := constant 1
  let twice (m : PolyMachine) := unaryProductMachine (constant 2) m
  let stride := unarySumMachine (unaryProductMachine (constant 6) copy) one
  let task := unaryProductMachine stride (unarySumMachine copy one)
  let batch := unaryProductMachine (unarySumMachine (twice task) one) gadgetSearchStepsMachine
  unarySumMachine (twice (unarySumMachine one batch)) one

private theorem gadget_search_width_machine_computes (n : ℕ) :
    gadgetSearchWidthMachine.computes (unaryNatWord n) (unaryNatWord (gadgetSearchWidth n)) := by
  let input := unaryNatWord n
  have hCopy : (mapWordMachine (fun b => [b]) []).computes input input := by
    simpa using map_word_machine_computes (fun b => [b]) [] input
  have hConst (k : ℕ) := constant_word_machine_computes input (unaryNatWord k)
  have hStride := unary_sum_machine_computes (unary_product_machine_computes (hConst 6) hCopy) (hConst 1)
  have hTask := unary_product_machine_computes hStride (unary_sum_machine_computes hCopy (hConst 1))
  have hBatch := unary_product_machine_computes
    (unary_sum_machine_computes (unary_product_machine_computes (hConst 2) hTask) (hConst 1))
    (gadget_search_steps_machine_computes n)
  exact unary_sum_machine_computes (unary_product_machine_computes (hConst 2)
    (unary_sum_machine_computes (hConst 1) hBatch)) (hConst 1)

end BoundedWeights.ExactLP
