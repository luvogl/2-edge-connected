module

public import Solution.Paths.ChainCoverMachine
import Solution.Graph.ArcEncoding
import Solution.Graph.ExteriorEncoding
import Solution.Graph.FreeEncoding
import Solution.Graph.PathEncoding
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.GraphRows
import Solution.Machines.RecordProducts
import Solution.Machines.UnaryLookups

/-! Compute the same-component links whose ends do not lie on a common chain. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

structure ChainInput where
  G : Graph
  P : Edges G
  chains : List (Edges G)

namespace ChainInput

@[expose] def word (a : ChainInput) : Word :=
  frameWord (markedInput ⟨a.G,a.P⟩) (wordBatch (a.chains.map setWord))

def edgeWidth : WordQuery word (fun a => List.replicate a.G.m true) :=
  (WordQuery.id word).left.pipe (markedEdgeWidth.reindex (fun a : ChainInput => ⟨a.G,a.P⟩))

private def graphField : WordQuery word (fun a => graphWord a.G) := (WordQuery.id word).left.left
private def pathField : WordQuery word (fun a => setWord a.P) := (WordQuery.id word).left.right

private def endpointRows : WordQuery word (fun a => wordBatch ((arcOrder a.G).map (endpointFrame a.G))) :=
  graphField.mapOutput Machine.arcEndpointTable fun a => by
    simpa only [List.append_nil] using Machine.runs_arcEndpointTable a.G []

private def touchRow : Machine := Machine.swapFrame.compose touchingMask.frame.machine

private lemma runs_touchRow (G : Graph) (A : Edges G) :
    touchRow.runs (frameWord (setWord A) (graphWord G)) (batchEntryWord (setWord (touchingVertices G A))) :=
  Machine.runs_compose _ _ _ _ _ (Machine.runs_swapFrame (setWord A) (graphWord G)) (touchingMask.frame.runs ⟨G,A⟩)

private def touchTable (a : ChainInput) : Word := wordBatch (a.chains.map (setWord ∘ touchingVertices a.G))

private def touches : WordQuery word touchTable :=
  (graphField.pair (WordQuery.id word).right).mapOutput (Machine.mapSharedRecords touchRow) fun a => by
    simpa only [touchTable,wordBatch,List.flatMap_map,Function.comp_def] using
      Machine.runs_mapSharedRecords touchRow (graphWord a.G) a.chains setWord
        (fun D => batchEntryWord (setWord (touchingVertices a.G D))) (fun D _ => runs_touchRow a.G D)

private def edgeData (a : ChainInput) : Word :=
  frameWord (markedInput ⟨a.G,a.P⟩) (frameWord (wordBatch ((arcOrder a.G).map (endpointFrame a.G))) (touchTable a))

private def readEdgeData : WordQuery word edgeData :=
  (WordQuery.id word).left.pair (endpointRows.pair touches)

private abbrev EdgeIndex := (a : ChainInput) × E a.G

private def indexWord (x : EdgeIndex) : Word := frameWord (List.replicate x.2.val true) (edgeData x.1)

private def endpoints : WordQuery indexWord (fun x => endpointFrame x.1.G (x.2,false)) :=
  let fields := WordQuery.id indexWord
  (fields.left.pair fields.right.right.left).mapOutput Machine.batchAt fun x => by
    have h := Machine.runs_batchAt ((arcOrder x.1.G).map (endpointFrame x.1.G)) x.2.val
      (by rw [List.length_map,arcOrder_length]; omega)
    rwa [arcEndpointAt_edge x.1.G x.2] at h

private def localWord (x : (a : EdgeIndex) × Edges a.1.G) : Word :=
  frameWord (setWord (touchingVertices x.1.1.G x.2)) (endpointFrame x.1.1.G (x.1.2,false))

private def localTest (x : EdgeIndex) (D : Edges x.1.G) : Prop :=
  0 < x.1.G.degree D (x.1.G.ends x.2).1 ∧ 0 < x.1.G.degree D (x.1.G.ends x.2).2

private def localAt : WordQuery localWord (fun x => [decide (localTest x.1 x.2)]) :=
  let f := WordQuery.id localWord
  ((f.right.left.maskBit f.left).andBit (f.right.right.maskBit f.left)).castOutput fun x => by
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,touchingVertices,mem_filter,mem_univ,true_and]
    rfl

private def edgeLocal : WordQuery indexWord (fun x => [decide (x.1.G.localLink x.1.chains.toFinset x.2)]) :=
  let dataWord := (WordQuery.id indexWord).right.right.right
  (endpoints.pair dataWord).mapOutput ((Machine.mapSharedRecords localAt.machine).compose Machine.anyBit) fun x => by
    have h := Machine.runs_mapSharedRecords localAt.machine (endpointFrame x.1.G (x.2,false)) x.1.chains
      (setWord ∘ touchingVertices x.1.G) (fun D => [decide (localTest x D)]) (fun D _ => localAt.runs ⟨x,D⟩)
    have he : (x.1.chains.flatMap fun D => [decide (localTest x D)]).any id =
        decide (x.1.G.localLink x.1.chains.toFinset x.2) := by
      apply Bool.eq_iff_iff.mpr
      rw [← List.map_eq_flatMap]
      simp only [List.any_map,Function.comp_def,id_eq,List.any_eq_true,decide_eq_true_eq,Graph.localLink,List.mem_toFinset]
      constructor
      · rintro ⟨D,hD,h⟩
        exact ⟨D,hD,h⟩
      · rintro ⟨D,hD,h⟩
        exact ⟨D,hD,h⟩
    exact Machine.runs_compose _ _ _ _ _ h (by rw [← he]; exact Machine.runs_anyBit _)

private def links : WordQuery word (fun a => setWord a.G.links) :=
  let allEdges := edgeWidth.castOutput (fun a => show List.replicate a.G.m true = setWord (univ : Edges a.G) from by
    simp only [setWord,mem_univ,decide_true,List.ofFn_const])
  let free := graphField.mapOutput Machine.graphFreeMask fun a => by
    simpa only [List.append_nil] using Machine.runs_graphFreeMask a.G []
  allEdges.subtractMask free

private def outsiders : WordQuery word (fun a => setWord (a.G.exterior a.P)) :=
  (WordQuery.id word).left.mapOutput Machine.graphExterior fun a => Machine.runs_graphExterior a.G a.P

def sameNonlocalMask : WordQuery word (fun a => setWord (a.G.sameNonlocal a.P a.chains.toFinset)) :=
  let localMask := WordQuery.writeMask (n := fun a : ChainInput => a.G.m) (dataWord := edgeData)
    (p := fun a e => a.G.localLink a.chains.toFinset e) (edgeWidth.pair readEdgeData) edgeLocal
  ((links.subtractMask (pathField.unionMask outsiders)).subtractMask localMask).castOutput fun a => by
    congr 1
    ext e
    simp only [Graph.sameNonlocal,mem_filter,mem_sdiff,mem_univ,true_and]

private def edgeRoute : WordQuery indexWord (fun x => setWord (x.1.G.route x.1.P x.2)) :=
  (endpoints.left.pair (endpoints.right.pair (WordQuery.id indexWord).right.left)).mapOutput Machine.pathMaskAt fun x =>
    Machine.runs_pathMaskAt x.1.G x.1.P (x.1.G.ends x.2).1 (x.1.G.ends x.2).2

def routeTable : WordQuery word (fun a => wordBatch (List.ofFn fun e : E a.G => setWord (a.G.route a.P e))) :=
  WordQuery.indexedFramed (n := fun a : ChainInput => a.G.m) (dataWord := edgeData)
    (entry := fun a e => setWord (a.G.route a.P e)) (edgeWidth.pair readEdgeData) edgeRoute

end ChainInput
end BoundedWeights
