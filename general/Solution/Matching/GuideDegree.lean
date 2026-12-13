module

public import Solution.Matching.MatchRoom
import Solution.Exchanges.ScanCuts
import Solution.Machines.GraphHeader
import Solution.Machines.GraphRows
import Solution.Machines.MaskOperations
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Sum the rational guide coordinates incident with a vertex. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

private structure DegreeInput where
  G : Graph
  p : Guide G
  v : V G

private def DegreeInput.word (a : DegreeInput) : Word :=
  frameWord (List.replicate a.v.val true) (frameWord (graphWord a.G) (vectorWord a.p))

set_option maxHeartbeats 650000 in
private def degreeQuery : WordQuery DegreeInput.word (fun a => ratWord (a.G.matchMass a.p (a.G.cut univ {a.v}))) :=
  let raw := WordQuery.id DegreeInput.word
  let graph := raw.right.left
  let p := raw.right.right
  let vertices : WordQuery DegreeInput.word (fun a => List.replicate a.G.n true) :=
    graph.mapOutput Machine.takeUnaryPrefix fun a => by
      simpa only [graphWord,List.append_assoc,List.singleton_append,List.cons_append] using Machine.runs_takeUnaryPrefix a.G.n _
  let empty : WordQuery DegreeInput.word (fun a => setWord (∅ : Shore a.G)) :=
    vertices.mapOutput (Machine.mapWord (fun _ => [false]) []) fun a => by
      simpa only [← List.map_eq_flatMap,List.map_replicate,List.append_nil,setWord,notMem_empty,
        decide_false,List.ofFn_const] using Machine.runs_mapWord (fun _ => [false]) [] (List.replicate a.G.n true)
  let singleton : WordQuery DegreeInput.word (fun a => setWord ({a.v} : Shore a.G)) :=
    (raw.left.pair empty).mapOutput Machine.insertMaskBit fun a =>
      Machine.runs_insertMaskBit (∅ : Shore a.G) a.v
  let allowed : WordQuery DegreeInput.word (fun a => setWord (univ : Edges a.G)) :=
    graph.mapOutput Machine.edgeCount fun a => by simpa [setWord] using Machine.runs_edgeCount a.G []
  let cut : WordQuery DegreeInput.word (fun a => setWord (a.G.cut univ {a.v})) :=
    (graph.pair (singleton.pair allowed)).mapOutput Machine.scanCutMask fun a =>
      Machine.runs_scanCutMask a.G {a.v} univ
  cut.sumOn p

def Machine.guideDegree : Machine := degreeQuery.machine

theorem Machine.runs_guideDegree (G : Graph) (p : Guide G) (v : V G) :
    Machine.guideDegree.runs (frameWord (List.replicate v.val true) (frameWord (graphWord G) (vectorWord p)))
      (ratWord (G.matchMass p (G.cut univ {v}))) :=
  degreeQuery.runs ⟨G,p,v⟩

end WeightedECSS
