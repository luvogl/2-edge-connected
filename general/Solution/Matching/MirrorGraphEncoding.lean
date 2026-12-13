module

public import Solution.Matching.MirrorIndex
public import Solution.Optimization.RationalQueries
import Solution.Graph.DegreeEncoding
import Solution.Machines.GraphHeader
import Solution.Machines.GraphRows
import all Solution.Optimization.ExactLP.Model
import Mathlib.Tactic

/-! Write the two layers of the mirrored graph followed by its slack links. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

@[expose] def mirrorGraphWord (G : Graph) : Word :=
  List.replicate (G.n+G.n) true ++ [false] ++ natWord 0 ++ natWord (G.m+G.m+G.n) ++
    (List.ofFn (indexedMirrorEnds G)).flatMap (fun p => natWord p.1.val ++ natWord p.2.val)

theorem mirrorGraphWord_eq (G : Graph) (hn : 0 < G.n) (h : ∀ e, (G.ends e).1 ≠ (G.ends e).2) :
    mirrorGraphWord G = ExactLP.graphWord (mirrorInstance G hn h) := by
  simp only [mirrorGraphWord,ExactLP.graphWord,mirrorInstance,List.ofFn_zero,List.flatMap_nil,List.append_nil]
  rfl

private def graphVertices : WordQuery graphWord (fun G => List.replicate G.n true) :=
  (WordQuery.id graphWord).mapOutput Machine.takeUnaryPrefix fun G => by
    simpa only [graphWord,List.append_assoc,List.singleton_append,List.cons_append] using Machine.runs_takeUnaryPrefix G.n _

private def graphEdges : WordQuery graphWord (fun G => List.replicate G.m true) :=
  (WordQuery.id graphWord).mapOutput Machine.edgeCount fun G => by
    simpa only [List.append_nil] using Machine.runs_edgeCount G []

private def layerNumber (G : Graph) (v : V G) (b : Bool) : ℕ := if b then G.n+v.val else v.val

private def layerIndex {α : Type} {word : α → Word} {G : α → Graph} {v : (a : α) → V (G a)}
    (b : Bool) (n : WordQuery word (fun a => List.replicate (G a).n true))
    (i : WordQuery word (fun a => List.replicate (v a).val true)) :
    WordQuery word (fun a => natWord (layerNumber (G a) (v a) b)) :=
  match b with
  | false => i.natValue
  | true => ((n.append i).castOutput fun a => by rw [List.replicate_append_replicate]; rfl).natValue

private abbrev LabelSlot := (G : Graph) × E G

private def labelSlotWord (a : LabelSlot) : Word := frameWord (List.replicate a.2.val true) (graphWord a.1)

private def mirrorEdge (b : Bool) :
    WordQuery labelSlotWord (fun a => natWord (layerNumber a.1 (a.1.ends a.2).1 b) ++
      natWord (layerNumber a.1 (a.1.ends a.2).2 b)) :=
  let raw := WordQuery.id labelSlotWord
  let n := raw.right.pipe (graphVertices.reindex Sigma.fst)
  let ends : WordQuery labelSlotWord (fun a => frameWord (List.replicate (a.1.ends a.2).1.val true)
      (List.replicate (a.1.ends a.2).2.val true)) :=
    raw.mapOutput Machine.edgeEndpointsAt fun a => Machine.runs_edgeEndpointsAt a.1 a.2
  (layerIndex b n ends.left).append (layerIndex b n ends.right)

private abbrev VertexSlot := (G : Graph) × V G

private def vertexSlotWord (a : VertexSlot) : Word := frameWord (List.replicate a.2.val true) (graphWord a.1)

private def mirrorLink :
    WordQuery vertexSlotWord (fun a => natWord a.2.val ++ natWord (a.1.n+a.2.val)) :=
  let raw := WordQuery.id vertexSlotWord
  let n := raw.right.pipe (graphVertices.reindex Sigma.fst)
  raw.left.natValue.append (layerIndex true n raw.left)

private def mirrorGeometry : WordQuery graphWord mirrorGraphWord :=
  let n : WordQuery graphWord (fun G => List.replicate (G.n+G.n) true) :=
    (graphVertices.append graphVertices).castOutput fun G => List.replicate_append_replicate
  let m : WordQuery graphWord (fun G => List.replicate (G.m+G.m+G.n) true) :=
    ((graphEdges.append graphEdges).append graphVertices).castOutput fun G => by
      simp only [List.replicate_append_replicate]
  let header := (((n.append (WordQuery.const graphWord [false])).append (WordQuery.const graphWord (natWord 0))).append m.natValue)
  let orig := WordQuery.id graphWord
  let labels := graphEdges.pair orig
  let left := labels.indexed (dataWord := graphWord)
    (entry := fun G e => natWord (layerNumber G (G.ends e).1 false) ++ natWord (layerNumber G (G.ends e).2 false))
    (mirrorEdge false)
  let right := labels.indexed (dataWord := graphWord)
    (entry := fun G e => natWord (layerNumber G (G.ends e).1 true) ++ natWord (layerNumber G (G.ends e).2 true))
    (mirrorEdge true)
  let cross := (graphVertices.pair orig).indexed (dataWord := graphWord)
    (entry := fun G v => natWord v.val ++ natWord (G.n+v.val)) mirrorLink
  (header.append ((left.append right).append cross)).castOutput fun G => by
    have h := indexedMirrorEnds_ofFn G (fun p => natWord p.1.val ++ natWord p.2.val)
    unfold mirrorGraphWord
    rw [List.flatMap_def,List.map_ofFn,h]
    simp only [List.append_assoc,List.flatten_append,layerNumber,Bool.false_eq_true,ite_true,ite_false,
      Fin.val_castAdd,Fin.val_natAdd]

def Machine.mirrorGraph : Machine := mirrorGeometry.machine

theorem Machine.runs_mirrorGraph (G : Graph) :
    Machine.mirrorGraph.runs (graphWord G) (mirrorGraphWord G) :=
  mirrorGeometry.runs G

end WeightedECSS
