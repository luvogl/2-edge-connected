module

public import Solution.Graph.ArcEncoding
import Solution.Graph.Connectivity
import Solution.Graph.FreeEncoding
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.EdgeEndpoints
import Solution.Machines.FrameOperations
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Test membership in the free cut of a single vertex. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

@[expose] def Graph.markedDegreeData (G : Graph) (A : Edges G) : Word :=
  frameWord (List.replicate G.m true) (frameWord (setWord A) (wordBatch ((arcOrder G).map (endpointFrame G))))

private noncomputable def markedIncident : Machine :=
  let edge := Machine.keepFrameContext
  let ctx := Machine.takeFramePayload
  let v := ctx.compose Machine.contextUnaryField
  let dataWord := ctx.compose Machine.takeFramePayload
  let free := dataWord.compose Machine.keepFrameContext
  let rows := dataWord.compose Machine.takeFramePayload
  let row := (edge.pairOutput rows).compose Machine.batchAt
  let u := row.compose Machine.contextUnaryField
  let w := row.compose (Machine.takeFramePayload.compose (Machine.reverseAppend [false]))
  let left := u.equalUnaryQuery v
  let right := w.equalUnaryQuery v
  let inc := Machine.combineBits (fun x y => x != y) left right
  let active := (edge.pairOutput free).compose Machine.bitAt
  active.andQuery inc

private lemma runs_markedIncident (G : Graph) (A : Edges G) (v : V G) (e : E G) :
    markedIncident.runs (frameWord (List.replicate e.val true)
      (frameWord (List.replicate v.val true) (frameWord (setWord A) (wordBatch ((arcOrder G).map (endpointFrame G))))))
      [decide (e ∈ G.cut A {v})] := by
  classical
  let index := List.replicate e.val true
  let target := List.replicate v.val true
  let table := wordBatch ((arcOrder G).map (endpointFrame G))
  let fields := frameWord (setWord A) table
  let ctx := frameWord target fields
  let input := frameWord index ctx
  have hi := Machine.runs_keepFrameContext index ctx
  have hc := Machine.runs_takeFramePayload index ctx
  have hv := Machine.runs_compose _ _ _ _ _ hc (Machine.runs_contextUnaryField v.val fields)
  have hd := Machine.runs_compose _ _ _ _ _ hc (Machine.runs_takeFramePayload target fields)
  have hf := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext (setWord A) table)
  have ht := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload (setWord A) table)
  have he := Machine.runs_batchAt ((arcOrder G).map (endpointFrame G)) e.val (by rw [List.length_map,arcOrder_length]; omega)
  rw [arcEndpointAt_edge G e] at he
  have hRow := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi ht) he
  let U := List.replicate (G.ends e).1.val true
  let W := List.replicate (G.ends e).2.val true
  have hu := Machine.runs_compose _ _ _ _ _ hRow (Machine.runs_contextUnaryField (G.ends e).1.val W)
  have hLast : (Machine.reverseAppend [false]).runs W (unaryIndexWord (G.ends e).2.val) := by
    simpa only [W,List.reverse_replicate,unaryIndexWord] using Machine.runs_reverseAppend [false] W
  have hw := Machine.runs_compose _ _ _ _ _ hRow (Machine.runs_compose _ _ _ _ _
    (Machine.runs_takeFramePayload U W) hLast)
  have hl := Machine.runs_equalUnaryQuery _ _ hu hv
  have hr := Machine.runs_equalUnaryQuery _ _ hw hv
  have hInc := Machine.runs_combineBits (fun x y => x != y) _ _ hl hr
  have hFree := Machine.runs_bitAt (setWord A) e.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hFree
  have hActive := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hf) hFree
  have h := Machine.runs_andQuery _ _ hActive hInc
  have hEq : (decide (e ∈ A) && (decide ((G.ends e).1.val = v.val) != decide ((G.ends e).2.val = v.val))) =
      decide (e ∈ G.cut A {v}) := by
    by_cases hf' : e ∈ A <;> by_cases ha : (G.ends e).1 = v <;> by_cases hb : (G.ends e).2 = v <;>
      simp [Graph.mem_cut_iff,hf',ha,hb,Fin.val_inj]
  rw [hEq] at h
  exact h

/-- Return the mask of marked edges crossing one vertex's cut. -/
noncomputable def Machine.markedIncidentMask : Machine :=
  let v := Machine.keepFrameContext
  let fields := Machine.takeFramePayload
  let count := fields.compose Machine.keepFrameContext
  let dataWord := fields.compose Machine.takeFramePayload
  (count.pairOutput (v.pairOutput dataWord)).compose (Machine.indexedBatch markedIncident)

theorem Machine.runs_markedIncidentMask (G : Graph) (A : Edges G) (v : V G) :
    Machine.markedIncidentMask.runs (frameWord (List.replicate v.val true) (G.markedDegreeData A)) (setWord (G.cut A {v})) := by
  let index := List.replicate v.val true
  let width := List.replicate G.m true
  let dataWord := frameWord (setWord A) (wordBatch ((arcOrder G).map (endpointFrame G)))
  let input := frameWord index (G.markedDegreeData A)
  have hi := Machine.runs_keepFrameContext index (G.markedDegreeData A)
  have hd := Machine.runs_takeFramePayload index (G.markedDegreeData A)
  have hn := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext width dataWord)
  have hv := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload width dataWord)
  have h := Machine.runs_indexedBatch markedIncident G.m (frameWord index dataWord)
    (fun e => [decide (e ∈ G.cut A {v})]) (runs_markedIncident G A v)
  rw [flatten_ofFn_singleton] at h
  exact Machine.runs_compose _ _ input _ _ (Machine.runs_pairOutput _ _ input _ _ hn
    (Machine.runs_pairOutput _ _ input _ _ hi hv)) h

@[expose] def Graph.freeDegreeData (G : Graph) : Word := G.markedDegreeData G.free

noncomputable def Machine.freeIncidentMask : Machine := Machine.markedIncidentMask

theorem Machine.runs_freeIncidentMask (G : Graph) (v : V G) :
    Machine.freeIncidentMask.runs (frameWord (List.replicate v.val true) G.freeDegreeData) (setWord (G.cut G.free {v})) :=
  Machine.runs_markedIncidentMask G G.free v

noncomputable def Machine.readFreeDegreeData : Machine :=
  Machine.edgeCount.pairOutput (Machine.graphFreeMask.pairOutput Machine.arcEndpointTable)

theorem Machine.runs_readFreeDegreeData (G : Graph) (suffix : Word) :
    Machine.readFreeDegreeData.runs (graphWord G ++ suffix) G.freeDegreeData :=
  Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_edgeCount G suffix)
    (Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_graphFreeMask G suffix) (Machine.runs_arcEndpointTable G suffix))

end BoundedWeights
