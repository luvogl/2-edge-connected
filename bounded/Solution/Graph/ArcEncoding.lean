module

public import Model
public import Solution.Machines.Batch
public import Solution.Machines.Framing
import Solution.Machines.Composition
import Solution.Machines.EdgeEndpoints
import Solution.Machines.EdgeTable
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms
import Mathlib.Data.List.FinRange

/-! Read arc endpoints in the order used by the two direction masks. -/

public section
set_option autoImplicit false
open Finset

namespace BoundedWeights

@[expose] def arcOrder (G : Graph) : List (Arc G) :=
  (List.ofFn fun e : E G => (e,false)) ++ (List.ofFn fun e : E G => (e,true))

lemma arcOrder_length (G : Graph) : (arcOrder G).length = G.m + G.m := by simp [arcOrder]

lemma mem_arcOrder (G : Graph) (a : Arc G) : a ∈ arcOrder G := by
  rcases a with ⟨e,b⟩
  cases b <;> simp [arcOrder,List.mem_ofFn]

lemma arcOrder_nodup (G : Graph) : (arcOrder G).Nodup := by
  rw [arcOrder,List.nodup_append]
  refine ⟨List.nodup_ofFn.mpr (fun _ _ h => congrArg Prod.fst h),
    List.nodup_ofFn.mpr (fun _ _ h => congrArg Prod.fst h),?_⟩
  intro a ha b hb hab
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
  cases congrArg Prod.snd hab

@[expose] def endpointFrame (G : Graph) (a : Arc G) : Word :=
  frameWord (List.replicate (G.arcEnds a).1.val true) (List.replicate (G.arcEnds a).2.val true)

lemma arcEndpointAt_edge (G : Graph) (e : E G) :
    ((arcOrder G).map (endpointFrame G))[e.val]'(by rw [List.length_map,arcOrder_length]; omega) =
      endpointFrame G (e,false) := by
  rw [List.getElem_map]
  let first := List.ofFn fun a : E G => (a,false)
  let second := List.ofFn fun a : E G => (a,true)
  have h : e.val < first.length := by simp [first]
  have hh : first[e.val]'h = (e,false) := by simp [first]
  exact congrArg (endpointFrame G) ((List.getElem_append_left' h second).symm.trans hh)

private noncomputable def endpointQuery (flip : Bool) : Machine :=
  let width := Machine.takeFramePayload.compose Machine.keepFrameContext
  let rows := Machine.takeFramePayload.compose Machine.takeFramePayload
  let row := (Machine.keepFrameContext.pairOutput rows).compose Machine.batchAt
  let decoded := (width.pairOutput row).compose Machine.decodeEdgeEndpoints
  let a := decoded.compose Machine.takeUnaryPrefix
  let b := decoded.compose (Machine.dropUnaryPrefix.compose Machine.takeUnaryPrefix)
  ((if flip then b.pairOutput a else a.pairOutput b)).compose Machine.frameEntry

private lemma runs_endpointQuery (G : Graph) (e : E G) (flip : Bool) :
    (endpointQuery flip).runs (frameWord (List.replicate e.val true) (frameWord (List.replicate G.n true) (edgeTable G)))
      (batchEntryWord (endpointFrame G (e,flip))) := by
  let width := List.replicate G.n true
  let table := edgeTable G
  let dataWord := frameWord width table
  let word := frameWord (List.replicate e.val true) dataWord
  let u := (G.ends e).1.val
  let v := (G.ends e).2.val
  let f := decide (G.c e = 0)
  have hData := Machine.runs_takeFramePayload (List.replicate e.val true) dataWord
  have hw := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_keepFrameContext width table)
  have hr := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_takeFramePayload width table)
  have he := Machine.runs_batchAt
    (List.ofFn fun i : E G => natWord (G.ends i).1.val ++ natWord (G.ends i).2.val ++ [decide (G.c i = 0)])
    e.val (by simp)
  simp only [List.getElem_ofFn,Fin.eta] at he
  have hRow := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ word _ _
    (Machine.runs_keepFrameContext (List.replicate e.val true) dataWord) hr) he
  have hEndpoint := Machine.runs_decodeEdgeEndpoints width u v f
    (by simp [width,u]) (by simp [width,v])
  have hDecoded := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ word _ _ hw hRow) hEndpoint
  have hDecoded' : _ := hDecoded
  simp only [unaryIndexWord,List.append_assoc,List.singleton_append] at hDecoded'
  let tail := List.replicate v true ++ false :: f :: width
  have ha := Machine.runs_compose _ _ _ _ _ hDecoded' (Machine.runs_takeUnaryPrefix u tail)
  have hb := Machine.runs_compose _ _ _ _ _ hDecoded' (Machine.runs_compose _ _ _ _ _
    (Machine.runs_dropUnaryPrefix u tail) (Machine.runs_takeUnaryPrefix v (f :: width)))
  have hEntry (x y : Word) : Machine.frameEntry.runs (frameWord x y) (batchEntryWord (frameWord x y)) := by
    simpa only [frameWord,batchEntryWord,List.append_nil] using Machine.runs_frameEntry (frameWord x y)
  cases flip
  · exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ word _ _ ha hb) (hEntry _ _)
  · exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ word _ _ hb ha) (hEntry _ _)

private noncomputable def endpointBlock (flip : Bool) : Machine :=
  let count := Machine.edgeCount
  (count.pairOutput Machine.readEdgeTable).compose (Machine.indexedBatch (endpointQuery flip))

private lemma runs_endpointBlock (G : Graph) (suffix : Word) (flip : Bool) :
    (endpointBlock flip).runs (graphWord G ++ suffix)
      (wordBatch (List.ofFn fun e : E G => endpointFrame G (e,flip))) := by
  have hp := Machine.runs_pairOutput _ _ _ _ _
    (Machine.runs_edgeCount G suffix) (Machine.runs_readEdgeTable G suffix)
  have hb := Machine.runs_indexedBatch (endpointQuery flip) G.m (frameWord (List.replicate G.n true) (edgeTable G))
    (fun e => batchEntryWord (endpointFrame G (e,flip))) (fun e => runs_endpointQuery G e flip)
  simpa only [endpointBlock,wordBatch,List.flatMap_def,List.map_ofFn,Function.comp_def] using
    Machine.runs_compose _ _ _ _ _ hp hb

noncomputable def Machine.arcEndpointTable : Machine :=
  (endpointBlock false).concatOutput (endpointBlock true)

theorem Machine.runs_arcEndpointTable (G : Graph) (suffix : Word) :
    Machine.arcEndpointTable.runs (graphWord G ++ suffix)
      (wordBatch ((arcOrder G).map (endpointFrame G))) := by
  simpa only [Machine.arcEndpointTable,arcOrder,wordBatch,List.map_append,List.map_ofFn,List.flatMap_append,
    Function.comp_def] using Machine.runs_concatOutput _ _ _ _ _
    (runs_endpointBlock G suffix false) (runs_endpointBlock G suffix true)

end BoundedWeights
