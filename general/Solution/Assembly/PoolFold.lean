module

public import Solution.Assembly.StatePool
import Solution.Machines.WordFolds
import Solution.Machines.Composition
import Mathlib.Tactic

/-! Run the state table through all scheduled keys. Native word-fold
bounds follow from the padded key of each inserted record. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Assembly
open Graph

namespace AssemblyBase

variable (a : AssemblyBase)

@[reducible, expose] def tasksAt (k : ℕ) : List a.Task :=
  (a.atSize k).attach.map (fun x => ⟨x.val,(a.atSize_mem.mp x.property).1⟩)

lemma mem_tasksAt {k : ℕ} {t : a.Task} : t ∈ a.tasksAt k ↔ t.val ∈ a.atSize k := by
  refine ⟨?_,?_⟩
  · intro hm
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hm
    exact x.property
  · intro h
    exact List.mem_map.mpr ⟨⟨t.val,h⟩,List.mem_attach _ _,Subtype.ext rfl⟩

lemma tasksAt_values (k : ℕ) : (a.tasksAt k).map Subtype.val = a.atSize k := by
  simpa only [tasksAt,List.map_map,Function.comp_def,List.map_id,id_eq] using
    (List.attach_map_val (l := a.atSize k) (f := id))

lemma tasks_flatMap : a.tasks = (List.range (a.G.n+1)).flatMap a.tasksAt := by
  apply List.map_injective_iff.mpr Subtype.val_injective
  have h : a.tasks.map Subtype.val = a.schedule := by
    simpa only [tasks,List.map_map,Function.comp_def,List.map_id,id_eq] using
      (List.attach_map_val (l := a.schedule) (f := id))
  rw [h]
  simp only [List.map_flatMap, tasksAt_values, schedule]
  rw [← List.map_coe_finRange_eq_range,List.flatMap_map]

end AssemblyBase

namespace StatePool
variable {a : AssemblyBase} (p : StatePool a) (L : ℕ)

@[reducible, expose] def run (l : List a.Task) : StatePool a :=
  l.foldl (fun p k => p.advance L k) p

lemma run_keep (l : List a.Task) {Z : State a.G} (hZ : Z ∈ p.table) :
    Z ∈ (p.run L l).table := by
  induction l generalizing p with
  | nil => exact hZ
  | cons k l ih => exact ih _ ((p.advance_keep L k) hZ)

private theorem trace (l : List a.Task) :
    InputBoundedWordFold (stepQuery L).machine p.memory
      (l.map (fun k => AssemblyBase.paddedKey k.val)) (p.run L l).memory := by
  induction l generalizing p with
  | nil => exact .nil _
  | cons k l ih =>
    exact .cons ((stepQuery L).runs ⟨a,p,k⟩) (p.advance_length L k) (ih (p.advance L k))

def runMachine (L : ℕ) : Machine := Machine.foldWords (stepQuery L).machine

theorem runs_runMachine (l : List a.Task) :
    (runMachine L).runs (frameWord p.memory (wordBatch (l.map (fun k => AssemblyBase.paddedKey k.val))))
      (p.run L l).memory :=
  Machine.runs_foldWords_inputBounded _ _ _ _ (p.trace L l)

end StatePool

namespace AssemblyBase
variable (a : AssemblyBase) (L : ℕ)

@[reducible, expose] def complete : StatePool a := a.emptyPool.run L a.tasks

def completeQuery : WordQuery parsed (fun a => (a.complete L).memory) :=
  let raw := WordQuery.id parsed
  let initial : WordQuery parsed (fun a => a.emptyPool.memory) := raw.pair (WordQuery.const parsed [])
  (initial.pair scheduleQuery).mapOutput (StatePool.runMachine L) fun a => by
    have h := a.emptyPool.runs_runMachine L a.tasks
    rwa [a.tasks_words] at h

@[reducible, expose] def through (n : ℕ) : StatePool a :=
  (List.range n).foldl (fun p k => p.run L (a.tasksAt k)) a.emptyPool

lemma through_succ (n : ℕ) : a.through L (n+1) = (a.through L n).run L (a.tasksAt n) := by
  rw [through,List.range_succ,List.foldl_append]
  rfl

lemma complete_through : a.complete L = a.through L (a.G.n+1) := by
  rw [complete,a.tasks_flatMap]
  unfold StatePool.run through
  rw [List.foldl_flatMap]

end AssemblyBase
end WeightedECSS.Assembly
