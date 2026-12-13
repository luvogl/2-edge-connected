module

public import Solution.Terminal.RootGadget
import all Solution.Optimization.ExactLP.TerminalCover.MatchingOddCutSearch
import all Solution.Optimization.ExactLP.WordEncoding
import Solution.Optimization.ExactLPBridge
import Solution.Graph.DegreeEncoding
import Solution.Machines.GraphHeader
import Solution.Machines.GraphRows
import Solution.Machines.QueryFields
import Solution.Optimization.VectorArithmetic
import Mathlib.Tactic

/-! Encode the augmented weighted graph for the exact odd-cut routine. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph

namespace WeightedECSS

private structure RootInput where
  graph : Graph
  weight : Guide graph
  err : V graph → ℚ
  loopless : ∀ i, (graph.ends i).1 ≠ (graph.ends i).2

private def RootInput.word (a : RootInput) : Word :=
  frameWord (graphWord a.graph) (frameWord (vectorWord a.weight) (vectorWord a.err))

private def RootInput.packet (a : RootInput) : Word :=
  ExactLP.matchingOddCutParameters (a.graph.rootGadgetInstance a.loopless) (a.graph.rootGadgetWeight a.weight a.err)

private def rootInputVertices : WordQuery RootInput.word (fun a => List.replicate a.graph.n true) :=
  ((WordQuery.id RootInput.word).left).mapOutput Machine.takeUnaryPrefix fun a => by
    simpa only [graphWord,List.append_assoc,List.singleton_append,List.cons_append] using Machine.runs_takeUnaryPrefix a.graph.n _

private def rootInputEdges : WordQuery RootInput.word (fun a => List.replicate a.graph.m true) :=
  ((WordQuery.id RootInput.word).left).mapOutput Machine.edgeCount fun a => by
    simpa only [List.append_nil] using Machine.runs_edgeCount a.graph []

private abbrev RootOldEdge := (a : RootInput) × E a.graph

private def rootOldEdgeWord (a : RootOldEdge) : Word :=
  frameWord (List.replicate a.2.val true) (graphWord a.1.graph)

private def rootOldEdgeEncoding : WordQuery rootOldEdgeWord
    (fun a => natWord (a.1.graph.ends a.2).1.val ++ natWord (a.1.graph.ends a.2).2.val) :=
  let raw := (WordQuery.id rootOldEdgeWord).mapOutput Machine.edgeEndpointsAt fun a =>
    Machine.runs_edgeEndpointsAt a.1.graph a.2
  raw.left.natValue.append raw.right.natValue

private abbrev RootSpoke := (a : RootInput) × V a.graph

private def rootSpokeWord (a : RootSpoke) : Word :=
  frameWord (List.replicate a.2.val true) (List.replicate a.1.graph.n true)

private def rootSpokeEncoding : WordQuery rootSpokeWord (fun a => natWord a.1.graph.n ++ natWord a.2.val) :=
  let raw := WordQuery.id rootSpokeWord
  raw.right.natValue.append raw.left.natValue

private def rootEndEncoding : WordQuery RootInput.word
    (fun a => (List.ofFn fun e => natWord (a.graph.rootGadgetEnds e).1.val ++ natWord (a.graph.rootGadgetEnds e).2.val).flatten) :=
  let raw := WordQuery.id RootInput.word
  let old := (rootInputEdges.pair raw.left).indexed (n := fun a => a.graph.m)
    (dataWord := fun a => graphWord a.graph) (entry := fun a i =>
      natWord (a.graph.ends i).1.val ++ natWord (a.graph.ends i).2.val) rootOldEdgeEncoding
  let spokes := (rootInputVertices.pair rootInputVertices).indexed (n := fun a => a.graph.n)
    (dataWord := fun a => List.replicate a.graph.n true) (entry := fun a i => natWord a.graph.n ++ natWord i.val) rootSpokeEncoding
  let mate := (rootInputVertices.append (WordQuery.const RootInput.word [true])).castOutput
    (right := fun a => List.replicate (a.graph.n+1) true) fun a => by
      change List.replicate _ true ++ List.replicate 1 true = _
      rw [List.replicate_append_replicate]
  ((old.append spokes).append (rootInputVertices.natValue.append mate.natValue)).castOutput fun a => by
    let Q := a.graph
    let f (e : Fin (Q.m+Q.n+1)) := natWord (Q.rootGadgetEnds e).1.val ++ natWord (Q.rootGadgetEnds e).2.val
    let F (e : E Q) := natWord (Q.ends e).1.val ++ natWord (Q.ends e).2.val
    let P (v : V Q) := natWord Q.n ++ natWord v.val
    let M (_ : Fin 1) := natWord Q.n ++ natWord (Q.n+1)
    have h : f = Fin.append (Fin.append F P) M := by
      funext e
      refine Fin.addCases ?_ ?_ e
      · intro j
        refine Fin.addCases (fun k => ?_) (fun v => ?_) j
        · simp only [f,F,rootGadgetEnds,Fin.append_left,errorVertex,Function.Embedding.coeFn_mk,Fin.val_castAdd]
        · simp only [f,P,rootGadgetEnds,Fin.append_left,Fin.append_right,errorVertex,errorRoot,Function.Embedding.coeFn_mk,
            Fin.val_castAdd,Fin.val_natAdd,Fin.val_zero,add_zero]
      · intro i
        simp only [f,M,rootGadgetEnds,Fin.append_right,errorRoot,errorRootMate,Fin.val_natAdd,Fin.val_zero,Fin.val_one,add_zero]
    change (List.ofFn F).flatten ++ (List.ofFn P).flatten ++ M 0 = (List.ofFn f).flatten
    rw [h,List.ofFn_fin_append,List.ofFn_fin_append,List.flatten_append,List.flatten_append]
    simp only [List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.append_nil]

private def rootGraphEncoding : WordQuery RootInput.word (fun a => ExactLP.graphWord (a.graph.rootGadgetInstance a.loopless)) :=
  let n' := (rootInputVertices.append (WordQuery.const RootInput.word [true,true])).castOutput
    (right := fun a => List.replicate (a.graph.n+2) true) fun a => by
      change List.replicate _ true ++ List.replicate 2 true = _
      rw [List.replicate_append_replicate]
  let m' := ((rootInputEdges.append rootInputVertices).append (WordQuery.const RootInput.word [true])).castOutput
    (right := fun a => List.replicate (a.graph.m+a.graph.n+1) true) fun a => by
      change (List.replicate _ true ++ List.replicate _ true) ++ List.replicate 1 true = _
      simp only [List.replicate_append_replicate]
  let header := (((n'.append (WordQuery.const RootInput.word [false])).append (WordQuery.const RootInput.word (natWord 0))).append m'.natValue)
  (header.append rootEndEncoding).castOutput fun a => by
    have hNat : ExactLP.natWord = natWord := rfl
    simp only [ExactLP.graphWord,rootGadgetInstance,List.ofFn_zero,List.flatMap_nil,List.append_nil,hNat,
      List.flatMap_def,List.map_ofFn,Function.comp_def,List.append_assoc,List.map_nil,List.flatten_nil,List.nil_append]

private def rootWeightEncoding : WordQuery RootInput.word (fun a =>
    ExactLP.pointWord (G := a.graph.rootGadgetInstance a.loopless) (a.graph.rootGadgetWeight a.weight a.err)) :=
  let raw := WordQuery.id RootInput.word
  ((raw.right.left.append raw.right.right).append (WordQuery.const RootInput.word (ratWord 1))).castOutput fun a => by
    have hRat : ExactLP.ratWord = ratWord := funext ExactLP.ratWord_eq
    simp only [ExactLP.pointWord,rootGadgetInstance,vectorWord,hRat,rootGadgetWeight]
    rw [List.ofFn_fin_append,List.ofFn_fin_append]
    simp only [List.flatMap_append,List.ofFn_succ,
      List.ofFn_zero,List.flatMap_nil,List.flatMap_cons,List.append_nil]

private def rootEncode : WordQuery RootInput.word RootInput.packet := rootGraphEncoding.pair rootWeightEncoding

end WeightedECSS
