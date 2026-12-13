module

public import Solution.Terminal.TraceBands
import Solution.Machines.Batch
import Solution.Machines.BinaryFields
import Solution.Machines.UnaryArithmetic
import Solution.Machines.UnaryLookups
import Solution.Machines.WordFolds
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Read the ascending history once, retaining a separately addressable record for each band. -/

public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

namespace WeightedECSS
open Graph


private structure BandStep where
  G : Graph
  a : Climb G
  t : Trace G
  j : ℕ
  tail : Word
  done : Word
  padding : Word
  positive : 0 < G.n

private def traceWidths (G : Graph) (w : Word) : Word :=
  frameWord (List.replicate G.m true) (frameWord (List.replicate G.n true) w)

private def BandStep.input (b : BandStep) : Word :=
  frameWord (frameWord (b.a.traceBandWord b.t b.j ++ b.tail) b.done) (traceWidths b.G b.padding)

private def BandStep.output (b : BandStep) : Word :=
  frameWord b.tail (b.done ++ batchEntryWord (b.a.traceBandFields b.t b.j))

private def bandStep : WordQuery BandStep.input BandStep.output :=
  let raw := WordQuery.id BandStep.input
  let parsing := raw.right.left.pair (raw.right.right.left.pair raw.left.left)
  let fields : WordQuery BandStep.input (fun b => frameWord (b.a.traceBandFields b.t b.j) b.tail) :=
    parsing.mapOutput Machine.frameTraceBand fun b => Machine.runs_frameTraceBand b.G b.a b.t b.j b.tail b.positive
  fields.right.pair (raw.left.right.append fields.left.frame)

private theorem trace_fold {G : Graph} (a : Climb G) (t : Trace G) (positive : 0 < G.n)
    (xs : List ℕ) (tail done padding : Word) (h : ∀ j ∈ xs, 8*(a.traceBandWord t j).length+15 ≤ padding.length) :
    InputBoundedWordFold bandStep.machine (frameWord (xs.flatMap (a.traceBandWord t) ++ tail) done)
      (List.replicate xs.length (traceWidths G padding))
      (frameWord tail (done ++ wordBatch (xs.map (a.traceBandFields t)))) := by
  induction xs generalizing done with
  | nil =>
    simpa [wordBatch] using (WordFoldTrace.nil (m := bandStep.machine)
      (width := fun before entry after => after ≤ before+entry) (frameWord tail done))
  | cons j xs ih =>
    have hStep := bandStep.runs ⟨G,a,t,j,xs.flatMap (a.traceBandWord t) ++ tail,done,padding,positive⟩
    let next := frameWord (xs.flatMap (a.traceBandWord t) ++ tail) (done ++ batchEntryWord (a.traceBandFields t j))
    have hWidth : next.length ≤ (frameWord ((j::xs).flatMap (a.traceBandWord t) ++ tail) done).length + (traceWidths G padding).length := by
      have hp := h j List.mem_cons_self
      have hB := traceBandFields_length a t j
      dsimp only [next,traceWidths]
      simp only [frameWord_length,List.length_append,List.flatMap_cons,List.length_replicate,batch_entry_word_length]
      omega
    have hLater := ih (done ++ batchEntryWord (a.traceBandFields t j)) (fun k hk => h k (List.mem_cons_of_mem _ hk))
    refine WordFoldTrace.cons (next := next) ?_ hWidth ?_
    · simpa only [BandStep.input,BandStep.output,List.flatMap_cons,List.append_assoc,next] using hStep
    · simpa only [List.map_cons,wordBatch,List.flatMap_cons,List.append_assoc,next] using hLater

private structure ReadTrace where
  G : Graph
  a : Climb G
  t : Trace G
  i : ℕ
  positive : 0 < G.n

private def ReadTrace.input (x : ReadTrace) : Word :=
  traceWidths x.G (frameWord (List.replicate x.i true) (x.a.traceWord x.t x.i))

@[expose] def Graph.Climb.traceFields {G : Graph} (a : Climb G) (t : Trace G) (i : ℕ) : Word :=
  frameWord (natWord t.residue) (frameWord
    (wordBatch ((List.range i).map (a.traceBandFields t))) (traceEntryFields G t i))

private theorem band_word_length {G : Graph} (a : Climb G) (t : Trace G) (i j : ℕ) (hj : j ∈ List.range i) :
    (a.traceBandWord t j).length ≤ (a.traceWord t i).length := by
  have h : ∀ xs : List ℕ, j ∈ xs → (a.traceBandWord t j).length ≤ (xs.flatMap (a.traceBandWord t)).length := by
    intro xs hx
    induction xs with
    | nil => cases hx
    | cons k ks ih =>
      simp only [List.flatMap_cons,List.length_append]
      rcases List.mem_cons.mp hx with rfl | hk
      · omega
      · have := ih hk
        omega
  have hh := h _ hj
  simp only [a.traceWord_parts,listWord,List.length_append]
  omega

private def readTrace : WordQuery ReadTrace.input (fun x => x.a.traceFields x.t x.i) :=
  let raw := WordQuery.id ReadTrace.input
  let trace := raw.right.right.right
  let residue : WordQuery ReadTrace.input (fun x => natWord x.t.residue) :=
    trace.mapOutput Machine.readNatWord fun x => by
      rw [x.a.traceWord_parts,List.append_assoc]
      exact Machine.runs_readNatWord _ _
  let bands : WordQuery ReadTrace.input (fun x => (List.range x.i).flatMap (x.a.traceBandWord x.t) ++ traceEntryWord x.G x.t x.i) :=
    (trace.mapOutput Machine.dropNatWord (fun x => by
      rw [x.a.traceWord_parts,List.append_assoc]
      exact Machine.runs_dropNatWord x.t.residue (_ ++ _))).mapOutput Machine.dropNatWord fun x => by
        simpa only [listWord,List.length_range,List.append_assoc] using
          Machine.runs_dropNatWord x.i ((List.range x.i).flatMap (x.a.traceBandWord x.t) ++ traceEntryWord x.G x.t x.i)
  let pad : WordQuery ReadTrace.input (fun x => List.replicate ((x.a.traceWord x.t x.i).length*8+15) true) :=
    trace.mapOutput (Machine.unaryLengthAffine 8 15) fun x => Machine.runs_unaryLengthAffine _ _ _
  let job := raw.left.pair (raw.right.left.pair pad)
  let jobs : WordQuery ReadTrace.input (fun x => wordBatch (List.replicate x.i (traceWidths x.G (List.replicate ((x.a.traceWord x.t x.i).length*8+15) true)))) :=
    (raw.right.right.left.pair job.frame).mapOutput Machine.repeatWord fun x => by
      simp only [wordBatch,List.flatMap_replicate]
      exact Machine.runs_repeatWord _ _
  let initial := bands.pair (WordQuery.const ReadTrace.input [])
  let steps : WordQuery ReadTrace.input (fun x => frameWord (traceEntryWord x.G x.t x.i) (wordBatch ((List.range x.i).map (x.a.traceBandFields x.t)))) :=
    (initial.pair jobs).mapOutput (Machine.foldWords bandStep.machine) fun x => by
      have h := trace_fold x.a x.t x.positive (List.range x.i) (traceEntryWord x.G x.t x.i) []
        (List.replicate ((x.a.traceWord x.t x.i).length*8+15) true) (fun j hj => by
          have := band_word_length x.a x.t x.i j hj
          simp only [List.length_replicate]
          omega)
      simpa only [List.length_range,List.nil_append] using Machine.runs_foldWords_inputBounded _ _ _ _ h
  let last : WordQuery ReadTrace.input (fun x => traceEntryFields x.G x.t x.i) :=
    ((raw.left.pair (raw.right.left.pair steps.left)).mapOutput Machine.frameTraceEntry (fun x => by
      simpa only [List.append_nil] using Machine.runs_frameTraceEntry x.G x.t x.i [] x.positive)).left
  residue.pair (steps.right.pair last)

def Machine.frameTrace : Machine := readTrace.machine

theorem Machine.runs_frameTrace (G : Graph) (a : Climb G) (t : Trace G) (i : ℕ) (positive : 0 < G.n) :
    Machine.frameTrace.runs (frameWord (List.replicate G.m true) (frameWord (List.replicate G.n true)
      (frameWord (List.replicate i true) (a.traceWord t i)))) (a.traceFields t i) :=
  readTrace.runs ⟨G,a,t,i,positive⟩

end WeightedECSS
