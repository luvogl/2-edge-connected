module

public import Solution.Optimization.ExactLP.Separation.OddCutSearch
import all Solution.Optimization.ExactLP.Separation.OddCuts
import all Solution.Optimization.ExactLP.Separation.OddCutSearch

/-! # Worklist invariant and iteration bound for the odd-cut search -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private structure OddCutTask (V : Type*) where
  blocks : List (Finset V)
  terminals : Finset V

private abbrev OddCutDecision (V : Type*) := Finset V ⊕ List (OddCutTask V)

section

variable {V : Type*} [Fintype V] [DecidableEq V]

private def OddCutTask.contract (task : OddCutTask V) (B : Finset V) : OddCutTask V :=
  ⟨B :: task.blocks, task.terminals \ B⟩

private def OddCutTask.hasWitness (task : OddCutTask V) (cost : Finset V → ℚ) (threshold : ℚ) : Prop :=
  hasLowOddCut task.blocks cost task.terminals threshold

private def OddCutTask.reports (task : OddCutTask V) (cost : Finset V → ℚ) (threshold : ℚ)
    (answer : Option (Finset V)) : Prop :=
  reportsLowOddCut task.blocks cost task.terminals threshold answer

private def OddCutTask.weight (task : OddCutTask V) : ℕ :=
  max 1 (2 * task.terminals.card - 1)

private def oddCutWorklistWeight (tasks : List (OddCutTask V)) : ℕ :=
  (tasks.map OddCutTask.weight).sum

private def oddCutWorklistHasWitness (cost : Finset V → ℚ) (threshold : ℚ)
    (tasks : List (OddCutTask V)) : Prop :=
  ∃ task ∈ tasks, task.hasWitness cost threshold

private theorem odd_cut_worklist_has_witness_append (cost : Finset V → ℚ) (threshold : ℚ)
    (left right : List (OddCutTask V)) :
    oddCutWorklistHasWitness cost threshold (left ++ right) ↔
      oddCutWorklistHasWitness cost threshold left ∨ oddCutWorklistHasWitness cost threshold right := by
  constructor
  · rintro ⟨task, hMem, hWitness⟩
    exact (List.mem_append.mp hMem).imp (fun h => ⟨task, h, hWitness⟩) (fun h => ⟨task, h, hWitness⟩)
  · rintro (⟨task, hMem, hWitness⟩ | ⟨task, hMem, hWitness⟩)
    · exact ⟨task, List.mem_append_left right hMem, hWitness⟩
    · exact ⟨task, List.mem_append_right left hMem, hWitness⟩

private theorem odd_cut_worklist_has_witness_cons (cost : Finset V → ℚ) (threshold : ℚ)
    (task : OddCutTask V) (rest : List (OddCutTask V)) :
    oddCutWorklistHasWitness cost threshold (task :: rest) ↔
      task.hasWitness cost threshold ∨ oddCutWorklistHasWitness cost threshold rest := by
  constructor
  · rintro ⟨job, hMem, hWitness⟩
    rcases List.mem_cons.mp hMem with rfl | hMem
    · exact Or.inl hWitness
    · exact Or.inr ⟨job, hMem, hWitness⟩
  · rintro (hWitness | ⟨job, hMem, hWitness⟩)
    · exact ⟨task, List.mem_cons_self, hWitness⟩
    · exact ⟨job, List.mem_cons_of_mem task hMem, hWitness⟩

omit [Fintype V] [DecidableEq V] in
private theorem odd_cut_worklist_length_le_weight (tasks : List (OddCutTask V)) :
    tasks.length ≤ oddCutWorklistWeight tasks := by
  induction tasks with
  | nil => exact le_rfl
  | cons task rest ih =>
    exact Nat.add_le_add ih (le_max_left 1 (2 * task.terminals.card - 1)) |>.trans_eq
      (Nat.add_comm (oddCutWorklistWeight rest) task.weight)

private structure OddCutTask.Valid (root : OddCutTask V) (cost : Finset V → ℚ) (threshold : ℚ)
    (task : OddCutTask V) : Prop where
  active : activeAfterContractions task.blocks task.terminals
  even : task.terminals.card % 2 = 0
  block_bound : task.blocks.length + task.terminals.card ≤ root.blocks.length + root.terminals.card
  lift : ∀ Y, task.reports cost threshold (some Y) → root.reports cost threshold (some Y)

private theorem odd_cut_task_valid_contract {root task : OddCutTask V} {cost : Finset V → ℚ} {threshold : ℚ}
    (hTask : OddCutTask.Valid root cost threshold task) (B : Finset V)
    (hEven : (task.terminals ∩ B).card % 2 = 0) (hRemoves : 0 < (task.terminals ∩ B).card) :
    OddCutTask.Valid root cost threshold (task.contract B) := by
  obtain ⟨hCard, hParity⟩ := even_contraction_card hTask.even hEven
  refine ⟨active_after_contraction hTask.active B, hParity, ?_,
    fun Y hY => hTask.lift Y (contraction_lifts_low_odd_cut hEven hY)⟩
  have hBound := hTask.block_bound
  simp only [OddCutTask.contract, List.length_cons]
  omega

private def decideOddCutTask (task : OddCutTask V) (cost : Finset V → ℚ) (threshold : ℚ)
    (s t : V) (Y : Finset V) : OddCutDecision V :=
  if cost Y < threshold then
    if oddCut task.terminals Y then .inl Y
    else .inr [task.contract Y, task.contract (cutComplement Y)]
  else .inr [task.contract {s, t}]

private def OddCutDecision.Correct (root task : OddCutTask V) (cost : Finset V → ℚ)
    (threshold : ℚ) (result : OddCutDecision V) : Prop :=
  match result with
  | .inl Y => root.reports cost threshold (some Y)
  | .inr tasks =>
    (∀ t ∈ tasks, OddCutTask.Valid root cost threshold t) ∧
      (task.hasWitness cost threshold ↔ oddCutWorklistHasWitness cost threshold tasks) ∧
      oddCutWorklistWeight tasks < task.weight

private theorem decide_odd_cut_task_correct {root task : OddCutTask V} {cost : Finset V → ℚ}
    {threshold : ℚ} {s t : V} {Y : Finset V}
    (hsym : cutCostSymmetric cost) (hsub : cutCostSubmodular cost)
    (hTask : OddCutTask.Valid root cost threshold task) (hs : s ∈ task.terminals)
    (ht : t ∈ task.terminals) (hMin : MinimumPairCut task.blocks cost s t Y) :
    OddCutDecision.Correct root task cost threshold (decideOddCutTask task cost threshold s t Y) := by
  by_cases hCost : cost Y < threshold
  · by_cases hOdd : oddCut task.terminals Y
    · simpa only [decideOddCutTask, ite_eq_left hCost, ite_eq_left hOdd, OddCutDecision.Correct] using
        hTask.lift Y ⟨hMin.respects, hOdd, hCost⟩
    · have hEven : (task.terminals ∩ Y).card % 2 = 0 := by
        unfold oddCut at hOdd
        omega
      have hEven' : (task.terminals ∩ cutComplement Y).card % 2 = 0 := by
        have hPart := cut_card_partition task.terminals Y
        have hParity := hTask.even
        omega
      have hPos : 0 < (task.terminals ∩ Y).card := card_pos.mpr ⟨s, mem_inter.mpr ⟨hs, hMin.source_mem⟩⟩
      have hPos' : 0 < (task.terminals ∩ cutComplement Y).card :=
        card_pos.mpr ⟨t, mem_inter.mpr ⟨ht, mem_cutComplement.mpr hMin.sink_notMem⟩⟩
      have hLeft := odd_cut_task_valid_contract hTask Y hEven hPos
      have hRight := odd_cut_task_valid_contract hTask (cutComplement Y) hEven' hPos'
      have hSplit := low_odd_cut_split hsym hsub hMin hTask.even hEven (threshold := threshold)
      have hLeftCard := (even_contraction_card hTask.even hEven).1
      have hRightCard := (even_contraction_card hTask.even hEven').1
      have hPart := cut_card_partition task.terminals Y
      simp only [decideOddCutTask, ite_eq_left hCost, ite_eq_right hOdd, OddCutDecision.Correct]
      refine ⟨?_, ?_, ?_⟩
      · intro job hJob
        rcases List.mem_cons.mp hJob with rfl | hJob
        · exact hLeft
        · exact (List.mem_singleton.mp hJob) ▸ hRight
      · rw [odd_cut_worklist_has_witness_cons, odd_cut_worklist_has_witness_cons]
        simp only [oddCutWorklistHasWitness, List.not_mem_nil, false_and, exists_false, or_false]
        exact hSplit
      · simp only [oddCutWorklistWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Nat.add_zero, OddCutTask.weight, OddCutTask.contract]
        omega
  · have hNe : s ≠ t := fun h => hMin.sink_notMem (h ▸ hMin.source_mem)
    have hPair : (task.terminals ∩ {s, t}).card = 2 := by
      rw [inter_eq_right.mpr (show {s, t} ⊆ task.terminals by simp [insert_subset_iff, hs, ht])]
      simp [hNe]
    have hEven : (task.terminals ∩ {s, t}).card % 2 = 0 := by simp [hPair]
    have hPos : 0 < (task.terminals ∩ {s, t}).card := by simp [hPair]
    have hChild := odd_cut_task_valid_contract hTask {s, t} hEven hPos
    have hContract := low_odd_cut_contract_pair hsym hMin hs ht (le_of_not_gt hCost)
    have hCard := (even_contraction_card hTask.even hEven).1
    simp only [decideOddCutTask, ite_eq_right hCost, OddCutDecision.Correct]
    refine ⟨?_, ?_, ?_⟩
    · intro child hMem
      exact (List.mem_singleton.mp hMem) ▸ hChild
    · rw [odd_cut_worklist_has_witness_cons]
      simp only [oddCutWorklistHasWitness, List.not_mem_nil, false_and, exists_false, or_false]
      exact hContract
    · simp only [oddCutWorklistWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, OddCutTask.weight, OddCutTask.contract]
      omega

private theorem odd_cut_task_without_pair_correct {root task : OddCutTask V}
    {cost : Finset V → ℚ} {threshold : ℚ}
    (hTask : OddCutTask.Valid root cost threshold task) (hSmall : task.terminals.card < 2) :
    OddCutDecision.Correct root task cost threshold (.inr []) := by
  have hEmpty : task.terminals = ∅ := by
    apply card_eq_zero.mp
    have hEven := hTask.even
    omega
  have hNone := reports_no_odd_cut_on_empty task.blocks cost _ threshold hEmpty
  refine ⟨fun _ h => (List.not_mem_nil h).elim, ?_, ?_⟩
  · exact ⟨fun h => (hNone h).elim, fun ⟨_, h, _⟩ => (List.not_mem_nil h).elim⟩
  · exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

private structure OddCutWorklist.Valid (root : OddCutTask V) (cost : Finset V → ℚ) (threshold : ℚ)
    (tasks : List (OddCutTask V)) : Prop where
  tasks_valid : ∀ job ∈ tasks, OddCutTask.Valid root cost threshold job
  witness_iff : root.hasWitness cost threshold ↔ oddCutWorklistHasWitness cost threshold tasks

private theorem odd_cut_worklist_replace {root task : OddCutTask V} {rest next : List (OddCutTask V)}
    {cost : Finset V → ℚ} {threshold : ℚ}
    (hWorklist : OddCutWorklist.Valid root cost threshold (task :: rest))
    (hDecision : OddCutDecision.Correct root task cost threshold (.inr next)) :
    OddCutWorklist.Valid root cost threshold (next ++ rest) ∧
      oddCutWorklistWeight (next ++ rest) < oddCutWorklistWeight (task :: rest) := by
  obtain ⟨hChildren, hWitness, hWeight⟩ := hDecision
  constructor
  · refine ⟨?_, ?_⟩
    · intro job hMem
      rcases List.mem_append.mp hMem with h | h
      · exact hChildren job h
      · exact hWorklist.tasks_valid job (List.mem_cons_of_mem _ h)
    · rw [hWorklist.witness_iff, odd_cut_worklist_has_witness_cons,
        odd_cut_worklist_has_witness_append, hWitness]
  · simp only [oddCutWorklistWeight, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_lt_add_right hWeight _

end

end BoundedWeights.ExactLP
