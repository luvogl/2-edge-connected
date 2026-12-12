module

public import Solution.Graph.DeletionEncoding
import Solution.Graph.Connectivity
import Solution.Graph.JoinEncoding
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.MaskOperations
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Read root-to-vertex paths by testing connectivity after one edge deletion. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

private noncomputable def pathBit : Machine := Machine.connectedAfterErase.negateBit

private lemma path_bit_eq (G : Graph) {T : Edges G} (r v : V G) (hT : G.joined T r v) (e : E G) :
    (!decide (v ∈ G.component (T.erase e) r)) = decide (e ∈ G.path T r v) := by
  rw [← decide_not]
  have he : (¬ v ∈ G.component (T.erase e) r) ↔ e ∈ G.path T r v := by
    simp only [Graph.path,Graph.mem_component_iff,mem_filter,hT,true_and]
    refine ⟨fun hh => ⟨?_,hh⟩,And.right⟩
    by_contra hn
    exact hh ((erase_eq_of_notMem hn).symm ▸ hT)
  simp only [he]

private lemma runs_pathBit (G : Graph) {T : Edges G} (r v : V G) (hT : G.joined T r v) (e : E G) :
    pathBit.runs (frameWord (List.replicate e.val true)
      (frameWord (List.replicate v.val true) (frameWord (graphWord G) (frameWord (List.replicate r.val true) (setWord T)))))
      [decide (e ∈ G.path T r v)] := by
  have h := Machine.runs_negateBit _ (Machine.runs_connectedAfterErase G T r v e)
  rwa [path_bit_eq G r v hT e] at h

private noncomputable def pathMask : Machine :=
  let m := Machine.takeFramePayload.compose (Machine.keepFrameContext.compose Machine.edgeCount)
  (m.pairOutput Machine.identityWord).compose (Machine.indexedBatch pathBit)

private lemma runs_pathMask (G : Graph) {T : Edges G} (r v : V G) (hT : G.joined T r v) :
    pathMask.runs (frameWord (List.replicate v.val true)
      (frameWord (graphWord G) (frameWord (List.replicate r.val true) (setWord T))))
      (setWord (G.path T r v)) := by
  let tree := frameWord (List.replicate r.val true) (setWord T)
  let dataWord := frameWord (graphWord G) tree
  let input := frameWord (List.replicate v.val true) dataWord
  have hGraph := Machine.runs_keepFrameContext (graphWord G) tree
  have hm := Machine.runs_compose _ _ _ _ _
    (Machine.runs_takeFramePayload (List.replicate v.val true) dataWord)
    (Machine.runs_compose _ _ _ _ _ hGraph (by simpa using Machine.runs_edgeCount G []))
  have hInit := Machine.runs_pairOutput _ _ input _ _ hm (Machine.runs_identityWord input)
  have h := Machine.runs_indexedBatch pathBit G.m input (fun e => [decide (e ∈ G.path T r v)])
    (fun e => runs_pathBit G r v hT e)
  simpa only [pathMask,input,dataWord,tree,setWord,flatten_ofFn_singleton] using
    Machine.runs_compose _ _ _ _ _ hInit h

/-- The input contains the graph, the unary root, and the tree mask.
The output contains one framed root path for every vertex. -/
noncomputable def Machine.rootPathMasks : Machine :=
  let n := Machine.keepFrameContext.compose Machine.takeUnaryPrefix
  (n.pairOutput Machine.identityWord).compose (Machine.indexedBatch (pathMask.compose Machine.frameEntry))

theorem Machine.runs_rootPathMasks (G : Graph) {T : Edges G} (hT : G.tree T) (r : V G) :
    Machine.rootPathMasks.runs (frameWord (graphWord G) (frameWord (List.replicate r.val true) (setWord T)))
      (wordBatch (List.ofFn fun v : V G => setWord (G.path T r v))) := by
  let tree := frameWord (List.replicate r.val true) (setWord T)
  let input := frameWord (graphWord G) tree
  have hn : Machine.takeUnaryPrefix.runs (graphWord G) (List.replicate G.n true) := by
    simpa [graphWord,List.append_assoc] using Machine.runs_takeUnaryPrefix G.n
      (natWord G.m ++ (List.ofFn fun e : E G =>
        natWord (G.ends e).1.val ++ natWord (G.ends e).2.val ++ ratWord (G.c e)).flatten)
  have hN := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext (graphWord G) tree) hn
  have hp := Machine.runs_pairOutput _ _ input _ _ hN (Machine.runs_identityWord input)
  have h := Machine.runs_indexedBatch (pathMask.compose Machine.frameEntry) G.n input
    (fun v => batchEntryWord (setWord (G.path T r v))) (fun v =>
      Machine.runs_compose _ _ _ _ _ (runs_pathMask G r v (hT.2 r v)) (by
        simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry (setWord (G.path T r v))))
  simpa only [Machine.rootPathMasks,wordBatch,List.flatMap_def,List.map_ofFn,Function.comp_def] using
    Machine.runs_compose _ _ _ _ _ hp h

/-- Compute the path mask between two vertices, returning the empty mask when they are disconnected. -/
noncomputable def Machine.pathMaskAt : Machine :=
  let root := Machine.keepFrameContext
  let query := Machine.takeFramePayload
  let v := query.compose Machine.keepFrameContext
  let dataWord := query.compose Machine.takeFramePayload
  let graph := dataWord.compose Machine.keepFrameContext
  let edges := dataWord.compose Machine.takeFramePayload
  let find := (v.pairOutput (graph.pairOutput (root.pairOutput edges))).compose pathMask
  let empty := edges.compose (Machine.mapWord (fun _ => [false]) [])
  Machine.graphJoin.chooseQuery find empty

theorem Machine.runs_pathMaskAt (G : Graph) (T : Edges G) (r v : V G) :
    Machine.pathMaskAt.runs (frameWord (List.replicate r.val true)
      (frameWord (List.replicate v.val true) (frameWord (graphWord G) (setWord T)))) (setWord (G.path T r v)) := by
  let root := List.replicate r.val true
  let target := List.replicate v.val true
  let dataWord := frameWord (graphWord G) (setWord T)
  let query := frameWord target dataWord
  let input := frameWord root query
  have hr := Machine.runs_keepFrameContext root query
  have ha := Machine.runs_takeFramePayload root query
  have hv := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext target dataWord)
  have hd := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload target dataWord)
  have hg := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext (graphWord G) (setWord T))
  have he := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload (graphWord G) (setWord T))
  have hp := Machine.runs_pairOutput _ _ input _ _ hv (Machine.runs_pairOutput _ _ input _ _ hg
    (Machine.runs_pairOutput _ _ input _ _ hr he))
  have hj := Machine.runs_graphJoin G T r v
  apply Machine.runs_chooseQuery _ _ _ hj
  · intro h
    exact Machine.runs_compose _ _ _ _ _ hp (runs_pathMask G r v ((Graph.mem_component_iff G _ _ _).mp (of_decide_eq_true h)))
  · intro h
    have hn : ¬G.joined T r v := fun hJ => of_decide_eq_false h ((Graph.mem_component_iff G _ _ _).mpr hJ)
    have hEmpty : G.path T r v = ∅ := by simp [Graph.path,hn]
    have hz := Machine.runs_mapWord (fun _ => [false]) [] (setWord T)
    have heq : (setWord T).flatMap (fun _ => [false]) ++ [] = setWord (G.path T r v) := by
      simp [hEmpty,setWord,← List.map_eq_flatMap,List.map_ofFn,Function.comp_def]
    rw [heq] at hz
    exact Machine.runs_compose _ _ _ _ _ he hz

end BoundedWeights
