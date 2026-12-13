module

public import Solution.ThinSets.OptimizerInput
public import Solution.Machines.QueryFields
import Solution.Graph.PathEncoding
import Solution.Machines.BinaryFields
import Solution.Machines.Composition
import Solution.Machines.GraphRows
import Solution.Machines.UnaryLookups
public import Solution.Optimization.VectorArithmetic
import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Tabulate the candidate shadow paths, provider paths, and link prices. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS.ThinInput

def graphTree (a : ThinInput) : Word := frameWord (graphWord a.G) (setWord a.T)

def inputGraphTree : WordQuery word graphTree := inputGraph.pair inputTree

private abbrev VertexRequest := (a : ThinInput) × V a.G

private abbrev TwoVertexRequest := (u : VertexRequest) × V u.1.G

private def vertexPairInput (x : (a : ThinInput) × V a.G × V a.G) : Word :=
  frameWord (List.replicate x.2.2.val true) (frameWord (List.replicate x.2.1.val true) x.1.graphTree)

private def pathAtPair : WordQuery vertexPairInput (fun x => setWord (x.1.G.path x.1.T x.2.1 x.2.2)) :=
  let parts := WordQuery.id vertexPairInput
  (parts.right.left.pair (parts.left.pair parts.right.right)).mapOutput Machine.pathMaskAt
    (fun x => Machine.runs_pathMaskAt x.1.G x.1.T x.2.1 x.2.2)

private def pathAtVertex : WordQuery
    (fun x : (a : ThinInput) × V a.G => frameWord (List.replicate x.2.val true)
      (frameWord (List.replicate x.1.G.n true) x.1.graphTree))
    (fun x => wordBatch (List.ofFn fun v : V x.1.G => setWord (x.1.G.path x.1.T x.2 v))) :=
  let parts := WordQuery.id (fun x : VertexRequest => frameWord (List.replicate x.2.val true)
    (frameWord (List.replicate x.1.G.n true) x.1.graphTree))
  let fields := parts.right.left.pair (parts.left.pair parts.right.right)
  let query := pathAtPair.reindex (fun x : TwoVertexRequest => ⟨x.1.1,x.1.2,x.2⟩)
  WordQuery.indexedFramed (n := fun x : VertexRequest => x.1.G.n)
    (dataWord := fun x => frameWord (List.replicate x.2.val true) x.1.graphTree)
    (entry := fun x v => setWord (x.1.G.path x.1.T x.2 v)) fields query

@[expose] def shadowPaths (a : ThinInput) : Word :=
  wordBatch (List.ofFn fun i : a.G.ShadowIndex => setWord (a.G.shadowPath a.T i))

def shadowPathTable : WordQuery word shadowPaths :=
  let shared := inputSize.pair inputGraphTree
  ((inputSize.pair shared).indexed
    (entry := fun a i => wordBatch (List.ofFn fun j => setWord (a.G.path a.T i j))) pathAtVertex).castOutput fun a => by
    unfold shadowPaths wordBatch
    rw [List.ofFn_mul]
    simp only [List.flatMap_def,List.map_flatten,List.map_ofFn,Graph.shadowPath]
    have hPair (i j : V a.G) : finProdFinEquiv (i,j) =
        (⟨i.val*a.G.n+j.val,calc
          _ < (i.val+1)*a.G.n := by rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
          _ ≤ a.G.n*a.G.n := Nat.mul_le_mul_right _ i.isLt⟩ : a.G.ShadowIndex) := by
      apply Fin.ext
      change j.val+a.G.n*i.val = _
      ac_rfl
    simp only [← hPair,Equiv.symm_apply_apply,List.flatten_flatten,List.map_ofFn,Function.comp_def]

@[expose] def edgeInput (x : (a : ThinInput) × E a.G) : Word := frameWord (List.replicate x.2.val true) x.1.word

def indexedEdge : WordQuery edgeInput (fun x => List.replicate x.2.val true) := (WordQuery.id edgeInput).left

def readEdgeInput : WordQuery edgeInput (fun x => x.1.word) := (WordQuery.id edgeInput).right

def edgeEndpoints : WordQuery edgeInput (fun x => endpointFrame x.1.G (x.2,false)) :=
  (indexedEdge.pair (readEdgeInput.pipe (endpointTable.reindex Sigma.fst))).mapOutput Machine.batchAt fun x => by
    have hAt := Machine.runs_batchAt ((arcOrder x.1.G).map (endpointFrame x.1.G)) x.2.val
      (by rw [List.length_map,arcOrder_length]; omega)
    rwa [arcEndpointAt_edge x.1.G x.2] at hAt

def edgePath : WordQuery edgeInput (fun x => setWord (x.1.G.route x.1.T x.2)) :=
  let graph := readEdgeInput.pipe (inputGraphTree.reindex Sigma.fst)
  (edgeEndpoints.left.pair (edgeEndpoints.right.pair graph)).mapOutput Machine.pathMaskAt fun x =>
    Machine.runs_pathMaskAt x.1.G x.1.T (x.1.G.ends x.2).1 (x.1.G.ends x.2).2

def edgePathTable : WordQuery word (fun a => wordBatch (List.ofFn fun e : E a.G => setWord (a.G.route a.T e))) :=
  (edgeSize.pair (WordQuery.id word)).indexedFramed edgePath

def edgePrice : WordQuery edgeInput (fun x => ratWord (x.1.G.c x.2)) :=
  let rows : WordQuery edgeInput (fun x => (List.finRange x.1.G.m).flatMap (edgeRowWord x.1.G) ++ x.1.afterGraph) :=
    readEdgeInput.mapOutput Machine.dropGraphHeader fun x => by
      simpa only [x.1.word_eq,List.append_assoc,List.flatMap_def,← List.ofFn_id,List.map_ofFn,Function.comp_def,id_eq,edgeRowWord] using
        Machine.runs_dropGraphHeader x.1.G x.1.afterGraph
  let row : WordQuery edgeInput (fun x => edgeRowWord x.1.G x.2) :=
    (indexedEdge.pair rows).mapOutput Machine.edgeRowAt fun x => by
    have h := Machine.runs_edgeRowAt x.1.G (List.finRange x.1.G.m) x.1.afterGraph x.2.val (by simp)
    have he : (List.finRange x.1.G.m)[x.2.val]'(by simp) = x.2 := Fin.ext (by simp)
    rwa [he] at h
  let skip := Machine.dropNatWord.compose Machine.dropNatWord
  row.mapOutput skip fun x => by
    simpa only [edgeRowWord,List.append_assoc] using Machine.runs_compose _ _ _ _ _ (Machine.runs_dropNatWord (x.1.G.ends x.2).1.val
      (natWord (x.1.G.ends x.2).2.val ++ ratWord (x.1.G.c x.2)))
      (Machine.runs_dropNatWord (x.1.G.ends x.2).2.val (ratWord (x.1.G.c x.2)))

set_option maxHeartbeats 800000 in
def edgePrices : WordQuery word (fun a => vectorWord a.G.c) :=
  let table := WordQuery.indexed (n := fun a : ThinInput => a.G.m) (dataWord := word)
    (entry := fun a e => ratWord (a.G.c e)) (edgeSize.pair (WordQuery.id word)) edgePrice
  table.castOutput fun _ => by simp only [vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def]

end WeightedECSS.ThinInput
