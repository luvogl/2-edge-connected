module

public import Solution.Machines.FixedWidthLists
public import Solution.Ascending.Hierarchy
import Solution.Machines.CountedWords
import Solution.Machines.FrameOperations
import Mathlib.Tactic

/-! Parse one entry of the ascending trace, including its two families of marked parts. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph


@[expose] def traceEntryWord (G : Graph) (t : Trace G) (i : ℕ) : Word :=
  setWord (t.bought i) ++ setWord (t.entry i) ++ familyWord (t.flags i) ++ familyWord (t.saving i)

@[expose] def traceEntryFields (G : Graph) (t : Trace G) (i : ℕ) : Word :=
  frameWord (setWord (t.bought i)) (frameWord (setWord (t.entry i)) (frameWord (familyWord (t.flags i)) (familyWord (t.saving i))))

@[expose] def shoreRecords {n : ℕ} (S : Finset (Finset (Fin n))) : List Word := (S.val.map setWord).sort (· ≤ ·)

theorem shoreRecords_width {n : ℕ} (S : Finset (Finset (Fin n))) : ∀ w ∈ shoreRecords S, w.length = n := by
  intro w hw
  rw [shoreRecords,Multiset.mem_sort] at hw
  obtain ⟨A,_,rfl⟩ := Multiset.mem_map.mp hw
  simp [setWord]

private structure ReadEntry where
  G : Graph
  t : Trace G
  i : ℕ
  rest : Word
  positive : 0 < G.n

private def ReadEntry.input (e : ReadEntry) : Word :=
  frameWord (List.replicate e.G.m true) (frameWord (List.replicate e.G.n true) (traceEntryWord e.G e.t e.i ++ e.rest))

private def ReadEntry.output (e : ReadEntry) : Word := frameWord (traceEntryFields e.G e.t e.i) e.rest

private def readTraceEntry : WordQuery ReadEntry.input ReadEntry.output :=
  let raw := WordQuery.id ReadEntry.input
  let bought : WordQuery ReadEntry.input (fun e => frameWord (setWord (e.t.bought e.i))
      (setWord (e.t.entry e.i) ++ (familyWord (e.t.flags e.i) ++ (familyWord (e.t.saving e.i) ++ e.rest)))) :=
    (raw.left.pair raw.right.right).mapOutput Machine.frameCountedPrefix fun e => by
      simpa only [traceEntryWord,List.append_assoc,setWord,List.length_ofFn] using
        Machine.runs_frameCountedPrefix (setWord (e.t.bought e.i))
          (setWord (e.t.entry e.i) ++ (familyWord (e.t.flags e.i) ++ (familyWord (e.t.saving e.i) ++ e.rest)))
  let entry : WordQuery ReadEntry.input (fun e => frameWord (setWord (e.t.entry e.i))
      (familyWord (e.t.flags e.i) ++ (familyWord (e.t.saving e.i) ++ e.rest))) :=
    (raw.left.pair bought.right).mapOutput Machine.frameCountedPrefix fun e => by
      simpa only [setWord,List.length_ofFn] using Machine.runs_frameCountedPrefix (setWord (e.t.entry e.i))
        (familyWord (e.t.flags e.i) ++ (familyWord (e.t.saving e.i) ++ e.rest))
  let flags : WordQuery ReadEntry.input (fun e => frameWord (familyWord (e.t.flags e.i)) (familyWord (e.t.saving e.i) ++ e.rest)) :=
    (raw.right.left.pair entry.right).mapOutput Machine.frameFixedWidthList fun e =>
      Machine.runs_frameFixedWidthList e.G.n e.positive (shoreRecords (e.t.flags e.i)) _ (shoreRecords_width _)
  let saving : WordQuery ReadEntry.input (fun e => frameWord (familyWord (e.t.saving e.i)) e.rest) :=
    (raw.right.left.pair flags.right).mapOutput Machine.frameFixedWidthList fun e =>
      Machine.runs_frameFixedWidthList e.G.n e.positive (shoreRecords (e.t.saving e.i)) e.rest (shoreRecords_width _)
  (bought.left.pair (entry.left.pair (flags.left.pair saving.left))).pair saving.right

def Machine.frameTraceEntry : Machine := readTraceEntry.machine

theorem Machine.runs_frameTraceEntry (G : Graph) (t : Trace G) (i : ℕ) (rest : Word) (hG : 0 < G.n) :
    Machine.frameTraceEntry.runs (frameWord (List.replicate G.m true) (frameWord (List.replicate G.n true) (traceEntryWord G t i ++ rest)))
      (frameWord (traceEntryFields G t i) rest) := readTraceEntry.runs ⟨G,t,i,rest,hG⟩

end WeightedECSS
