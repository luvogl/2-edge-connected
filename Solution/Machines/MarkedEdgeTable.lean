module

public import Solution.Machines.AdjacencyScan
import Solution.Machines.BinaryFields
import Solution.Machines.Composition
import Solution.Machines.EdgeTable
import Solution.Machines.FrameOperations
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Replace the free flags of a graph table with an input edge mask. -/

public section
set_option autoImplicit false
open Finset

namespace BoundedWeights

@[expose] def markedRows (G : Graph) (A : Edges G) : List AdjacencyRow :=
  List.ofFn fun e : E G => ((G.ends e).1.val,(G.ends e).2.val,decide (e ∈ A))

private def bareRow (G : Graph) (e : E G) : Word := natWord (G.ends e).1.val ++ natWord (G.ends e).2.val

private noncomputable def withoutLastBit : Machine :=
  (Machine.reverseAppend []).compose (Machine.dropBit.compose (Machine.reverseAppend []))

private lemma runs_withoutLastBit (w : Word) (b : Bool) :
    withoutLastBit.runs (w ++ [b]) w := by
  have h := Machine.runs_reverseAppend [] (w ++ [b])
  rw [List.append_nil,List.reverse_append,List.reverse_singleton,List.singleton_append] at h
  have hr := Machine.runs_reverseAppend [] w.reverse
  rw [List.reverse_reverse,List.append_nil] at hr
  exact Machine.runs_compose _ _ _ _ _ h (Machine.runs_compose _ _ _ _ _ (Machine.runs_dropBit b w.reverse) hr)

private noncomputable def flagRow : Machine :=
  let labels := Machine.keepFrameContext.pairOutput (Machine.takeFramePayload.compose Machine.takeFramePayload)
  let flags := Machine.keepFrameContext.pairOutput (Machine.takeFramePayload.compose Machine.keepFrameContext)
  let edge := labels.compose (Machine.batchAt.compose withoutLastBit)
  let mark := flags.compose Machine.bitAt
  (edge.concatOutput mark).compose Machine.frameEntry

private lemma runs_flagRow (G : Graph) (A : Edges G) (i : E G) :
    flagRow.runs (frameWord (List.replicate i.val true) (frameWord (setWord A) (edgeTable G)))
      (batchEntryWord (bareRow G i ++ [decide (i ∈ A)])) := by
  let index := List.replicate i.val true
  let table := edgeTable G
  let marks := setWord A
  let shared := frameWord marks table
  let input := frameWord index shared
  have h₀ := Machine.runs_keepFrameContext index shared
  have h₁ := Machine.runs_takeFramePayload index shared
  have hTable := Machine.runs_compose _ _ _ _ _ h₁ (Machine.runs_takeFramePayload marks table)
  have hFlags := Machine.runs_compose _ _ _ _ _ h₁ (Machine.runs_keepFrameContext marks table)
  have hRow := Machine.runs_batchAt (List.ofFn fun e : E G => bareRow G e ++ [decide (G.c e = 0)])
    i.val (by simp [List.length_ofFn])
  have hRow' : (Machine.batchAt).runs (frameWord index table) (bareRow G i ++ [decide (G.c i = 0)]) := by
    simpa only [index,table,edgeTable,bareRow,List.getElem_ofFn] using hRow
  have hBit := Machine.runs_bitAt marks i.val (by simp [marks,setWord])
  have hBit' : Machine.bitAt.runs (frameWord index marks) [decide (i ∈ A)] := by
    simpa only [index,marks,setWord,List.getElem_ofFn] using hBit
  have hEdge := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ h₀ hTable)
    (Machine.runs_compose _ _ _ _ _ hRow' (runs_withoutLastBit (bareRow G i) (decide (G.c i = 0))))
  have hMark := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ h₀ hFlags) hBit'
  have hp : Machine.frameEntry.runs (bareRow G i ++ [decide (i ∈ A)])
      (batchEntryWord (bareRow G i ++ [decide (i ∈ A)])) := by
    simpa only [frameWord,batchEntryWord,List.append_nil] using
      Machine.runs_frameEntry (bareRow G i ++ [decide (i ∈ A)])
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ input _ _ hEdge hMark) hp

private noncomputable def markTable : Machine :=
  let takeTable := Machine.readEdgeTable.compose Machine.takeFramePayload
  let prep := Machine.dropGraph.pairOutput takeTable
  let count := Machine.keepFrameContext.compose (Machine.mapWord (fun _ => [true]) [])
  prep.compose ((count.pairOutput Machine.identityWord).compose (Machine.indexedBatch flagRow))

private lemma runs_markTable (G : Graph) (A : Edges G) :
    markTable.runs (graphWord G ++ setWord A) (wordBatch ((markedRows G A).map adjacencyRowWord)) := by
  let shared := frameWord (setWord A) (edgeTable G)
  have h₀ := Machine.runs_readEdgeTable G (setWord A)
  have h₁ := Machine.runs_dropGraph G (setWord A)
  have hTable := Machine.runs_compose _ _ _ _ _ h₀ (Machine.runs_takeFramePayload (List.replicate G.n true) (edgeTable G))
  have hPrep := Machine.runs_pairOutput _ _ _ _ _ h₁ hTable
  have hCount := Machine.runs_mapWord (fun _ => [true]) [] (setWord A)
  have hsize : (setWord A).flatMap (fun _ => [true]) ++ [] = List.replicate G.m true := by
    simp [← List.map_eq_flatMap,setWord,List.map_ofFn,Function.comp_def,List.ofFn_const]
  rw [hsize] at hCount
  have hCount' := Machine.runs_compose _ _ _ _ _
    (Machine.runs_keepFrameContext (setWord A) (edgeTable G)) hCount
  have hJobs := Machine.runs_pairOutput _ _ shared _ _ hCount' (Machine.runs_identityWord shared)
  have hBatch := Machine.runs_indexedBatch flagRow G.m shared
    (fun i => batchEntryWord (bareRow G i ++ [decide (i ∈ A)])) (fun i => runs_flagRow G A i)
  have hOut : (List.ofFn fun i : E G => batchEntryWord (bareRow G i ++ [decide (i ∈ A)])).flatten =
      wordBatch ((markedRows G A).map adjacencyRowWord) := by
    simp only [wordBatch,markedRows,List.map_ofFn,List.flatMap_def,Function.comp_def,adjacencyRowWord,bareRow]
  rw [hOut] at hBatch
  exact Machine.runs_compose _ _ _ _ _ hPrep (Machine.runs_compose _ _ _ _ _ hJobs hBatch)

/-- Read the graph and a full edge mask to produce the marked table and vertex count. -/
noncomputable def Machine.markedEdgeTable : Machine :=
  (Machine.readEdgeTable.compose Machine.keepFrameContext).pairOutput markTable

theorem Machine.runs_markedEdgeTable (G : Graph) (A : Edges G) :
    Machine.markedEdgeTable.runs (graphWord G ++ setWord A)
      (frameWord (List.replicate G.n true) (wordBatch ((markedRows G A).map adjacencyRowWord))) :=
  Machine.runs_pairOutput _ _ _ _ _
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_readEdgeTable G (setWord A))
      (Machine.runs_keepFrameContext (List.replicate G.n true) (edgeTable G)))
    (runs_markTable G A)

end BoundedWeights
