module

public import Solution.Graph.FreeDegreeEncoding
public import Solution.Machines.QueryFields
import Solution.Graph.ArcEncoding
import Solution.Graph.FreeEncoding
import Solution.Machines.FlagCounts
import Solution.Machines.GraphHeader
import Solution.Machines.GraphRows
import Solution.Machines.MaskRanks
import Solution.Machines.NaturalQueries

/-! Encode the degree-one vertices of a path forest and the free-graph terminals. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

namespace WordQuery

def countMask {A : Type} {input : A → Word} {n : A → ℕ} {mask : (a : A) → Finset (Fin (n a))}
    (q : WordQuery input (fun a => setWord (mask a))) : WordQuery input (fun a => natWord (mask a).card) :=
  q.mapOutput Machine.countFlags fun a => by
    simpa only [setWord_countP] using Machine.runs_countFlags (setWord (mask a))

end WordQuery

abbrev MarkedInput := (G : Graph) × Edges G

@[expose] def markedInput (a : MarkedInput) : Word := frameWord (graphWord a.1) (setWord a.2)

def markedVertexWidth : WordQuery markedInput (fun a => List.replicate a.1.n true) :=
  (WordQuery.id markedInput).left.mapOutput Machine.takeUnaryPrefix fun a => by
    simpa only [graphWord,List.append_assoc,List.singleton_append,List.cons_append] using Machine.runs_takeUnaryPrefix a.1.n _

def markedEdgeWidth : WordQuery markedInput (fun a => List.replicate a.1.m true) :=
  (WordQuery.id markedInput).left.mapOutput Machine.edgeCount fun a => by
    simpa only [List.append_nil] using Machine.runs_edgeCount a.1 []

private def markedDegreeFields : WordQuery markedInput (fun a => a.1.markedDegreeData a.2) :=
  let fields := WordQuery.id markedInput
  let endpoints := fields.left.mapOutput Machine.arcEndpointTable fun a => by
    simpa only [List.append_nil] using Machine.runs_arcEndpointTable a.1 []
  markedEdgeWidth.pair (fields.right.pair endpoints)

private def degreeItem (x : (a : MarkedInput) × V a.1) : Word :=
  frameWord (List.replicate x.2.val true) (x.1.1.markedDegreeData x.1.2)

private def markedDegreeAt : WordQuery degreeItem (fun x => natWord (x.1.1.degree x.1.2 x.2)) :=
  let cut : WordQuery degreeItem (fun x => setWord (x.1.1.cut x.1.2 {x.2})) :=
    ⟨Machine.markedIncidentMask,fun x => Machine.runs_markedIncidentMask x.1.1 x.1.2 x.2⟩
  cut.countMask

@[expose] def degreeOne (G : Graph) (P : Edges G) : Shore G :=
  univ.filter fun v => G.degree P v = 1

def degreeOneMask : WordQuery markedInput (fun a => setWord (degreeOne a.1 a.2)) :=
  let one := WordQuery.const degreeItem (natWord 1)
  WordQuery.writeMask (n := fun a : MarkedInput => a.1.n) (dataWord := fun a => a.1.markedDegreeData a.2)
    (p := fun a v => a.1.degree a.2 v = 1)
    (markedVertexWidth.pair markedDegreeFields) (markedDegreeAt.eqNat one)

def oddDegreeMask : WordQuery markedInput (fun a => setWord (a.1.odd a.2)) :=
  let test : WordQuery degreeItem (fun x => [decide (Odd (x.1.1.degree x.1.2 x.2))]) :=
    (markedDegreeAt.dividesConst 2 (by decide)).notBit.castOutput fun x => by
      apply congrArg (fun b : Bool => [b])
      apply Bool.eq_iff_iff.mpr
      rw [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,Nat.odd_iff]
      have h := Nat.mod_lt (x.1.1.degree x.1.2 x.2) (by decide : 0 < 2)
      omega
  WordQuery.writeMask (n := fun a : MarkedInput => a.1.n) (dataWord := fun a => a.1.markedDegreeData a.2)
    (p := fun a v => Odd (a.1.degree a.2 v)) (markedVertexWidth.pair markedDegreeFields) test

@[expose] def touchingVertices (G : Graph) (A : Edges G) : Shore G :=
  univ.filter fun v => 0 < G.degree A v

def touchingMask : WordQuery markedInput (fun a => setWord (touchingVertices a.1 a.2)) :=
  let zero := WordQuery.const degreeItem (natWord 0)
  WordQuery.writeMask (n := fun a : MarkedInput => a.1.n) (dataWord := fun a => a.1.markedDegreeData a.2)
    (p := fun a v => 0 < a.1.degree a.2 v)
    (markedVertexWidth.pair markedDegreeFields) (zero.compareNat markedDegreeAt)

private def graphFreeInput : WordQuery graphWord (fun G => markedInput ⟨G,G.free⟩) :=
  let free : WordQuery graphWord (fun G => setWord G.free) := ⟨Machine.graphFreeMask,fun G => by
    simpa only [List.append_nil] using Machine.runs_graphFreeMask G []⟩
  (WordQuery.id graphWord).pair free

def terminalMask : WordQuery graphWord (fun G => setWord (G.terminals univ)) :=
  let two := WordQuery.const degreeItem (natWord 2)
  let args := graphFreeInput.pipe ((markedVertexWidth.pair markedDegreeFields).reindex (fun G => (⟨G,G.free⟩ : MarkedInput)))
  let entry := (markedDegreeAt.compareNat two).reindex (fun x : (G : Graph) × V G =>
    (⟨⟨x.1,x.1.free⟩,x.2⟩ : (a : MarkedInput) × V a.1))
  (WordQuery.writeMask (n := Graph.n) (dataWord := fun G => G.markedDegreeData G.free)
    (p := fun G v => G.degree G.free v < 2) args entry).castOutput fun G => by
    congr 1
    ext v
    simp only [Graph.terminals,Graph.terminal,Graph.demand,mem_filter,mem_univ,true_and]
    omega

end BoundedWeights
