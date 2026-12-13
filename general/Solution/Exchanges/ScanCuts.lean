module

public import Solution.Exchanges.ScanProjection
import Solution.Graph.Connectivity
import Solution.Graph.DegreeEncoding
import Solution.Machines.BitQueries
import Solution.Machines.GraphRows
import Solution.Machines.IndexedQueries
import Mathlib.Tactic

/-! Test whether a selected edge mask has an edge crossing a supplied shore. -/

public section
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

private structure ScanCutInput where
  G : Graph
  S : Shore G
  A : Edges G

@[expose] def scanCutWord (G : Graph) (S : Shore G) (A : Edges G) : Word :=
  frameFields [graphWord G,setWord S] (setWord A)

private def ScanCutInput.word (a : ScanCutInput) : Word := scanCutWord a.G a.S a.A

private def scanCutGraph : WordQuery ScanCutInput.word (fun a => graphWord a.G) :=
  ⟨Machine.frameField 0,fun a => Machine.runs_frameField [graphWord a.G,setWord a.S] (setWord a.A) 0 (by simp)⟩

private abbrev CutSlot := (a : ScanCutInput) × E a.G

private def cutSlotWord (a : CutSlot) : Word := frameWord (List.replicate a.2.val true) a.1.word

private def cutSlot : WordQuery cutSlotWord (fun a => [decide (a.2 ∈ a.1.G.cut a.1.A a.1.S)]) :=
  let raw := WordQuery.id cutSlotWord
  let g := raw.right.pipe (scanCutGraph.reindex Sigma.fst)
  let A : WordQuery cutSlotWord (fun a => setWord a.1.A) :=
    raw.right.mapOutput (Machine.dropFrameFields 2) fun a =>
      Machine.runs_dropFrameFields [graphWord a.1.G,setWord a.1.S] (setWord a.1.A) 2 (by simp)
  let S : WordQuery cutSlotWord (fun a => setWord a.1.S) :=
    raw.right.mapOutput (Machine.frameField 1) fun a =>
      Machine.runs_frameField [graphWord a.1.G,setWord a.1.S] (setWord a.1.A) 1 (by simp)
  let endpoints : WordQuery cutSlotWord (fun a => frameWord (List.replicate (a.1.G.ends a.2).1.val true)
      (List.replicate (a.1.G.ends a.2).2.val true)) :=
    (raw.left.pair g).mapOutput Machine.edgeEndpointsAt fun a => Machine.runs_edgeEndpointsAt a.1.G a.2
  let l := endpoints.left.maskBit S
  let r := endpoints.right.maskBit S
  let inside := raw.left.maskBit A
  (inside.andBit ((l.andBit r.notBit).orBit (r.andBit l.notBit))).castOutput fun a => by
    by_cases hL : (a.1.G.ends a.2).1 ∈ a.1.S <;> by_cases hR : (a.1.G.ends a.2).2 ∈ a.1.S <;>
      simp [Graph.mem_cut_iff,hL,hR]

private def scanCutQuery : WordQuery ScanCutInput.word (fun a => [decide ((a.G.cut a.A a.S).Nonempty)]) :=
  let e : WordQuery ScanCutInput.word (fun a => List.replicate a.G.m true) :=
    scanCutGraph.mapOutput Machine.edgeCount fun a => by simpa only [List.append_nil] using Machine.runs_edgeCount a.G []
  (e.pair (WordQuery.id ScanCutInput.word)).mapOutput (Machine.indexedExists cutSlot.machine) fun a => by
    have h := Machine.runs_indexedExists cutSlot.machine a.G.m a.word (fun k => k ∈ a.G.cut a.A a.S)
      (fun i => cutSlot.runs ⟨a,i⟩)
    have he : decide (∃ i : E a.G, i ∈ a.G.cut a.A a.S) = decide ((a.G.cut a.A a.S).Nonempty) :=
      decide_eq_decide.mpr Iff.rfl
    rwa [he] at h

def Machine.scanCut : Machine := scanCutQuery.machine

theorem Machine.runs_scanCut (G : Graph) (S : Shore G) (A : Edges G) :
    Machine.scanCut.runs (scanCutWord G S A) [decide ((G.cut A S).Nonempty)] :=
  scanCutQuery.runs ⟨G,S,A⟩

private def scanCutMaskQuery : WordQuery ScanCutInput.word (fun a => setWord (a.G.cut a.A a.S)) :=
  let e : WordQuery ScanCutInput.word (fun a => List.replicate a.G.m true) :=
    scanCutGraph.mapOutput Machine.edgeCount fun a => by simpa only [List.append_nil] using Machine.runs_edgeCount a.G []
  ((e.pair (WordQuery.id ScanCutInput.word)).indexed (dataWord := ScanCutInput.word)
    (entry := fun a k => [decide (k ∈ a.G.cut a.A a.S)]) cutSlot).castOutput fun a => by
      rw [flatten_ofFn_singleton]
      rfl

def Machine.scanCutMask : Machine := scanCutMaskQuery.machine

theorem Machine.runs_scanCutMask (G : Graph) (S : Shore G) (A : Edges G) :
    Machine.scanCutMask.runs (scanCutWord G S A) (setWord (G.cut A S)) :=
  scanCutMaskQuery.runs ⟨G,S,A⟩

end WeightedECSS
