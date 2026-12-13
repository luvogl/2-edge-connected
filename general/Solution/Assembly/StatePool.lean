module

public import Solution.Assembly.StateSchedule
public import Solution.Assembly.LocalAssembly
import Solution.Machines.WordFolds
import Solution.Machines.RecordProducts
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Mathlib.Tactic

/-! Thread the constructed states through the schedule. Each call sees
only stored states at strict descendants of the queried cluster. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Assembly
open Graph Frontier

structure StatePool (a : AssemblyBase) where
  table : List (State a.G)
  sound : ∀ t ∈ table,a.G.stateIndex a.d (realPoint a.g) t.cluster t.exits ∧ a.G.statePurchase t.cluster t.exits t.bought

namespace AssemblyBase

variable (a : AssemblyBase)

abbrev Task := {k : StateKey a.G // k.cluster ∈ a.G.clusters a.d}

@[reducible, expose] def emptyPool : StatePool a := ⟨[],fun _ h => (List.not_mem_nil h).elim⟩

@[reducible, expose] def tasks : List a.Task :=
  a.schedule.attach.map (fun k => ⟨k.val,a.schedule_cluster k.property⟩)

lemma tasks_words : a.tasks.map (fun k => paddedKey k.val) = a.schedule.map paddedKey := by
  simp only [tasks,List.map_map,Function.comp_def,List.attach_map_val]

end AssemblyBase

namespace StatePool
abbrev a {base : AssemblyBase} (_ : StatePool base) : AssemblyBase := base

variable {a : AssemblyBase} (p : StatePool a)

@[reducible, expose] def memory : Word := frameWord p.a.parsed (stateBatch p.table)

@[reducible, expose] def job (k : p.a.Task) : IndexJob := ⟨p.a,k.val,k.property⟩

@[reducible, expose] def frontier (k : p.a.Task) (h : (p.job k).valid) : FrontierInput :=
  (p.job k).frontierInput p.table p.sound h

@[expose] def appendState (k : p.a.Task) (h : (p.job k).valid) (H : Edges p.a.G)
    (ok : p.a.G.statePurchase k.val.cluster k.val.exits H) : StatePool p.a :=
  ⟨p.table ++ [k.val.state H],fun t ht => by
    rcases List.mem_append.mp ht with ht | ht
    · exact p.sound t ht
    · obtain rfl := List.mem_singleton.mp ht
      exact ⟨h,ok⟩⟩

@[expose] def advance (L : ℕ) (k : p.a.Task) : StatePool p.a :=
  if h : (p.job k).valid then
    let x := p.frontier k h
    let offer := LocalAssembly.offer x L
    if ok : offer.valid = true then p.appendState k h offer.bought (LocalAssembly.offer_valid x L ok)
    else p
  else p

lemma advance_keep (L : ℕ) (k : p.a.Task) {Z : State p.a.G} (hZ : Z ∈ p.table) :
    Z ∈ (p.advance L k).table := by
  unfold advance
  split
  · dsimp only
    split
    · exact List.mem_append_left _ hZ
    · exact hZ
  · exact hZ

abbrev Stage := (a : AssemblyBase) × StatePool a × a.Task

@[reducible, expose] def stageWord (r : Stage) : Word :=
  frameWord r.2.1.memory (AssemblyBase.paddedKey r.2.2.val)

private def stepIndex : WordQuery stageWord (fun r => [(decide (r.2.1.job r.2.2).valid)]) :=
  let raw := WordQuery.id stageWord
  (raw.right.left.pair raw.left.left).pipe (IndexJob.test.reindex (fun r : Stage => r.2.1.job r.2.2))

private abbrev ValidStage := {r : Stage // (r.2.1.job r.2.2).valid}

private abbrev FilterJob := (r : ValidStage) × State r.val.2.1.a.G

@[reducible] private def filterWord (s : FilterJob) : Word :=
  frameWord (stateEntry s.2) (setWord s.1.val.2.2.val.cluster)

private def retainChild : WordQuery filterWord (fun s =>
    if s.2.cluster ⊂ s.1.val.2.2.val.cluster then batchEntryWord (stateEntry s.2) else []) :=
  let raw := WordQuery.id filterWord
  let ok := WordQuery.strictMask raw.left.left raw.right
  (ok.choose raw.left.frame (WordQuery.const filterWord [])).castOutput
    (fun s => by simp only [decide_eq_true_eq])

private def restrictedTable : WordQuery (stageWord ∘ (Subtype.val : ValidStage → Stage))
    (fun r => stateBatch (r.val.2.1.frontier r.val.2.2 r.property).table) :=
  let raw := WordQuery.id (stageWord ∘ (Subtype.val : ValidStage → Stage))
  (raw.right.left.left.pair raw.left.right).mapOutput (Machine.mapSharedRecords retainChild.machine) fun r => by
    let table := r.val.2.1.table
    have h := Machine.runs_mapSharedRecords retainChild.machine (setWord r.val.2.2.val.cluster)
      table stateEntry (fun t => if t.cluster ⊂ r.val.2.2.val.cluster then batchEntryWord (stateEntry t) else [])
      (fun t _ => retainChild.runs ⟨r,t⟩)
    have hEq (ts : List (State r.val.2.1.a.G)) :
        ts.flatMap (fun t => if t.cluster ⊂ r.val.2.2.val.cluster then batchEntryWord (stateEntry t) else []) =
        wordBatch ((ts.filter (fun t => decide (t.cluster ⊂ r.val.2.2.val.cluster))).map stateEntry) := by
      induction ts with
      | nil => rfl
      | cons t ts ih =>
        by_cases ht : t.cluster ⊂ r.val.2.2.val.cluster <;> simp [ht,wordBatch,ih]
    rw [hEq] at h
    exact h

private def parsedStage : WordQuery (stageWord ∘ (Subtype.val : ValidStage → Stage))
    (fun r => (r.val.2.1.frontier r.val.2.2 r.property).parsed) :=
  let raw := WordQuery.id (stageWord ∘ (Subtype.val : ValidStage → Stage))
  let tbl := WordQuery.serializeStates (G := fun r : ValidStage => r.val.2.1.a.G) restrictedTable
  let graph := raw.left.left.left
  let d := raw.left.left.right.left
  let g := raw.left.left.right.right
  let C := raw.right.left.left
  let X := raw.right.left.right
  graph.pair (d.pair (g.pair (C.pair (X.pair tbl))))

private def selected (L : ℕ) (r : ValidStage) : Offer r.val.2.1.a.G :=
  LocalAssembly.offer (r.val.2.1.frontier r.val.2.2 r.property) L

private def appendWord (L : ℕ) (r : ValidStage) : Word :=
  frameWord r.val.2.1.a.parsed (stateBatch r.val.2.1.table ++
    batchEntryWord (stateEntry (r.val.2.2.val.state (selected L r).bought)))

private def appendQuery (L : ℕ) : WordQuery (stageWord ∘ (Subtype.val : ValidStage → Stage)) (appendWord L) :=
  let word := stageWord ∘ (Subtype.val : ValidStage → Stage)
  let raw := WordQuery.id word
  let offer : WordQuery word (fun r : ValidStage => (selected L r).word) :=
    parsedStage.pipe ((LocalAssembly.offerQuery L).reindex (fun r : ValidStage => r.val.2.1.frontier r.val.2.2 r.property))
  let entry := (raw.right.left.left.pair (raw.right.left.right.pair offer.right)).frame
  raw.left.left.pair (raw.left.right.append entry)

private def validStep (L : ℕ) : WordQuery (stageWord ∘ (Subtype.val : ValidStage → Stage))
    (fun r => (r.val.2.1.advance L r.val.2.2).memory) :=
  let word := stageWord ∘ (Subtype.val : ValidStage → Stage)
  let raw := WordQuery.id word
  let offer : WordQuery word (fun r : ValidStage => (selected L r).word) :=
    parsedStage.pipe ((LocalAssembly.offerQuery L).reindex (fun r : ValidStage => r.val.2.1.frontier r.val.2.2 r.property))
  (offer.left.choose (appendQuery L) raw.left).castOutput fun r => by
    unfold advance
    rw [dite_eq_left r.property]
    change (if (selected L r).valid then appendWord L r else r.val.2.1.memory) =
      (if h : (selected L r).valid = true then
        r.val.2.1.appendState r.val.2.2 r.property (selected L r).bought
          (LocalAssembly.offer_valid _ _ h) else r.val.2.1).memory
    by_cases h : (selected L r).valid = true
    · rw [ite_eq_left h,dite_eq_left h]
      simp only [appendWord,appendState,memory,stateBatch,List.map_append,List.map_singleton,wordBatch,List.flatMap_append,
        List.flatMap_cons,List.flatMap_nil,List.append_nil]
    · rw [ite_eq_right h,dite_eq_right h]

def stepQuery (L : ℕ) : WordQuery stageWord (fun r => (r.2.1.advance L r.2.2).memory) := by
  let raw := WordQuery.id stageWord
  let yes := validStep L
  let no := raw.left
  refine ⟨stepIndex.machine.chooseQuery yes.machine no.machine,fun r => ?_⟩
  apply Machine.runs_chooseQuery _ _ _ (stepIndex.runs r)
  · intro hm
    exact yes.runs ⟨r,of_decide_eq_true hm⟩
  · intro hm
    have h : ¬ (r.2.1.job r.2.2).valid := of_decide_eq_false hm
    simpa only [advance,dite_eq_right h] using no.runs r

lemma advance_length (L : ℕ) (k : p.a.Task) :
    (p.advance L k).memory.length ≤ p.memory.length + (AssemblyBase.paddedKey k.val).length := by
  unfold advance
  split
  · dsimp only
    split
    · have hEntry (B : Edges p.a.G) : (batchEntryWord (stateEntry (k.val.state B))).length =
          (batchEntryWord (stateEntry (k.val.state ∅))).length := by
        simp only [StateKey.state,stateEntry,batch_entry_word_length,frameWord_length,setWord,List.length_ofFn]
      simp only [appendState,StatePool.a,memory,stateBatch,List.map_append,List.map_singleton,wordBatch,List.flatMap_append,
        List.flatMap_cons,List.flatMap_nil,List.append_nil,frameWord_length,List.length_append,AssemblyBase.paddedKey,hEntry]
      omega
    · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _

end StatePool
end WeightedECSS.Assembly
