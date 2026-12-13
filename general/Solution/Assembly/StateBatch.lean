module

public import Solution.Frontier.FrontierInput
public import Solution.Machines.WordQueries
import Solution.Machines.RecordProducts
import Solution.Machines.WordTransforms
import Solution.Machines.FiniteLookup
import Solution.Machines.Conditional
import Solution.Machines.Composition
import Solution.Machines.QueryFields
import Mathlib.Tactic

/-! Framed states let the assembly filter the accumulated table without
reconstructing or copying individual graph headers. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Assembly
open Graph Frontier

@[reducible, expose] def stateEntry {G : Graph} (t : State G) : Word :=
  frameWord (setWord t.cluster) (frameWord (setWord t.exits) (setWord t.bought))

@[reducible, expose] def stateBatch {G : Graph} (table : List (State G)) : Word := wordBatch (table.map stateEntry)

def tableQuery : WordQuery FrontierInput.parsed (fun a => stateBatch a.table) :=
  let raw := WordQuery.id FrontierInput.parsed
  ((FrontierInput.stateTicks.pair raw).indexedFramed (dataWord := FrontierInput.parsed)
    (entry := fun a i => stateEntry (a.table.get i)) FrontierInput.stateRow).castOutput
      (fun a => by unfold stateBatch; rw [← List.ofFn_getElem_eq_map]; rfl)

private abbrev TableData := (G : Graph) × List (State G)

@[reducible] private def plainWord (r : TableData) : Word := stateBatch r.2

private abbrev RowData := (G : Graph) × State G

@[reducible] private def emptyContext (r : RowData) : Word := frameWord (stateEntry r.2) []

private def one : WordQuery emptyContext (fun _ => [true]) := WordQuery.const emptyContext [true]

private def flatRow : WordQuery emptyContext (fun r => r.1.stateWord r.2) :=
  let raw := (WordQuery.id emptyContext).left
  raw.left.append (raw.right.left.append raw.right.right) |>.castOutput (fun r => by
    simp only [Graph.stateWord,List.append_assoc])

private def toListWord : WordQuery plainWord (fun r => listWord r.1.stateWord r.2) :=
  let raw := WordQuery.id plainWord
  let args := (WordQuery.const plainWord []).pair raw
  let count : WordQuery plainWord (fun r => List.replicate r.2.length true) :=
    args.mapOutput (Machine.mapSharedRecords one.machine) fun r => by
      have h := Machine.runs_mapSharedRecords one.machine [] r.2 stateEntry (fun _ => [true])
        (fun s _ => one.runs ⟨r.1,s⟩)
      have hCount : r.2.flatMap (fun _ => [true]) = List.replicate r.2.length true := by
        induction r.2 with
        | nil => rfl
        | cons t l ih => simp only [List.flatMap_cons,List.singleton_append,List.length_cons,List.replicate_succ,ih]
      rwa [hCount] at h
  let flat := args.mapOutput (Machine.mapSharedRecords flatRow.machine) fun r =>
    Machine.runs_mapSharedRecords flatRow.machine [] r.2 stateEntry r.1.stateWord (fun s _ => flatRow.runs ⟨r.1,s⟩)
  count.natValue.append flat

namespace WordQuery

def serializeStates {T : Type} {input : T → Word} {G : T → Graph} {table : (x : T) → List (State (G x))}
    (q : WeightedECSS.WordQuery input (fun x => stateBatch (table x))) :
    WeightedECSS.WordQuery input (fun x => listWord (G x).stateWord (table x)) :=
  q.pipe (toListWord.reindex (fun x : T => ⟨G x,table x⟩))

end WordQuery

end WeightedECSS.Assembly
