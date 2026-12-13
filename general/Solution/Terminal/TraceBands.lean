module

public import Solution.Terminal.TraceEntries
import Solution.Machines.FrameOperations
import Mathlib.Tactic

/-! Parse the cluster-indexed repair lists and connector records in one trace band. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

@[expose] def traceClusterRecord (t : Trace G) (i : ℕ) (C : Shore G) : Word :=
  setWord C ++ setWord (t.stored i C) ++ setWord (t.connectors i C)

@[expose] def traceClusterRows (t : Trace G) (i : ℕ) : List Word :=
  ((a.parts (i+1)).val.map (traceClusterRecord t i)).sort (· ≤ ·)

@[expose] def traceBandWord (t : Trace G) (i : ℕ) : Word :=
  traceEntryWord G t i ++ listWord id (a.traceClusterRows t i)

@[expose] def traceBandFields (t : Trace G) (i : ℕ) : Word :=
  frameWord (traceEntryFields G t i) (listWord id (a.traceClusterRows t i))

theorem traceWord_parts (t : Trace G) (i : ℕ) :
    a.traceWord t i = natWord t.residue ++ listWord (a.traceBandWord t) (List.range i) ++ traceEntryWord G t i := rfl

theorem traceClusterRows_width (t : Trace G) (i : ℕ) : ∀ w ∈ a.traceClusterRows t i, w.length = G.n + G.m + G.m := by
  intro w hw
  rw [traceClusterRows,Multiset.mem_sort] at hw
  obtain ⟨C,_,rfl⟩ := Multiset.mem_map.mp hw
  simp only [traceClusterRecord,List.length_append,setWord,List.length_ofFn]

end WeightedECSS.Graph.Climb

namespace WeightedECSS
open Graph


private structure ReadBand where
  G : Graph
  a : Climb G
  t : Trace G
  i : ℕ
  rest : Word
  positive : 0 < G.n

private def ReadBand.input (b : ReadBand) : Word :=
  frameWord (List.replicate b.G.m true) (frameWord (List.replicate b.G.n true) (b.a.traceBandWord b.t b.i ++ b.rest))

private def ReadBand.output (b : ReadBand) : Word := frameWord (b.a.traceBandFields b.t b.i) b.rest

private def readTraceBand : WordQuery ReadBand.input ReadBand.output :=
  let raw := WordQuery.id ReadBand.input
  let entry : WordQuery ReadBand.input (fun b => frameWord (traceEntryFields b.G b.t b.i) (listWord id (b.a.traceClusterRows b.t b.i) ++ b.rest)) :=
    raw.mapOutput Machine.frameTraceEntry fun b => by
      simpa only [ReadBand.input,Graph.Climb.traceBandWord,List.append_assoc] using
        Machine.runs_frameTraceEntry b.G b.t b.i (listWord id (b.a.traceClusterRows b.t b.i) ++ b.rest) b.positive
  let width := (raw.right.left.append raw.left).append raw.left |>.castOutput
    (right := fun b => List.replicate (b.G.n+b.G.m+b.G.m) true) (fun b => by simp only [List.replicate_append_replicate])
  let records : WordQuery ReadBand.input (fun b => frameWord (listWord id (b.a.traceClusterRows b.t b.i)) b.rest) :=
    (width.pair entry.right).mapOutput Machine.frameFixedWidthList fun b =>
      Machine.runs_frameFixedWidthList _ (by have := b.positive; omega) (b.a.traceClusterRows b.t b.i) b.rest (b.a.traceClusterRows_width b.t b.i)
  (entry.left.pair records.left).pair records.right

def Machine.frameTraceBand : Machine := readTraceBand.machine

theorem Machine.runs_frameTraceBand (G : Graph) (a : Climb G) (t : Trace G) (i : ℕ) (rest : Word) (hG : 0 < G.n) :
    Machine.frameTraceBand.runs
      (frameWord (List.replicate G.m true) (frameWord (List.replicate G.n true) (a.traceBandWord t i ++ rest)))
      (frameWord (a.traceBandFields t i) rest) := readTraceBand.runs ⟨G,a,t,i,rest,hG⟩

theorem traceEntryFields_length (G : Graph) (t : Trace G) (i : ℕ) :
    (traceEntryFields G t i).length ≤ 2*(traceEntryWord G t i).length+3 := by
  simp only [traceEntryFields,traceEntryWord,frameWord_length,List.length_append]
  omega

theorem traceBandFields_length {G : Graph} (a : Climb G) (t : Trace G) (i : ℕ) :
    (a.traceBandFields t i).length ≤ 4*(a.traceBandWord t i).length+7 := by
  have h := traceEntryFields_length G t i
  simp only [Graph.Climb.traceBandFields,Graph.Climb.traceBandWord,frameWord_length,List.length_append] at *
  omega

end WeightedECSS
