module

public import Solution.Paths.InducedQuotient
public import Solution.Machines.Framing
import Solution.Graph.ArcEncoding
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.UnaryLookups

/-! Restrict an edge mask to edges with both endpoints in a given vertex mask. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph

private noncomputable def inducedEdgeBit : Machine :=
  let i := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let table := args.compose Machine.keepFrameContext
  let masks := args.compose Machine.takeFramePayload
  let edges := masks.compose Machine.keepFrameContext
  let vertices := masks.compose Machine.takeFramePayload
  let selected := (i.pairOutput edges).compose Machine.bitAt
  let row := (i.pairOutput table).compose Machine.batchAt
  let a := ((row.compose Machine.keepFrameContext).pairOutput vertices).compose Machine.bitAt
  let b := ((row.compose Machine.takeFramePayload).pairOutput vertices).compose Machine.bitAt
  selected.andQuery (a.andQuery b)

private lemma runs_inducedEdgeBit (G : Graph) (A : Edges G) (S : Shore G) (e : E G) :
    inducedEdgeBit.runs (frameWord (List.replicate e.val true)
      (frameWord (wordBatch ((arcOrder G).map (endpointFrame G))) (frameWord (setWord A) (setWord S))))
      [decide (e ∈ G.induceEdges A S)] := by
  let edges := setWord A
  let vertices := setWord S
  let table := (arcOrder G).map (endpointFrame G)
  let masks := frameWord edges vertices
  let args := frameWord (wordBatch table) masks
  let i := List.replicate e.val true
  let input := frameWord i args
  have hi := Machine.runs_keepFrameContext i args
  have ha := Machine.runs_takeFramePayload i args
  have hT := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext (wordBatch table) masks)
  have hm := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload (wordBatch table) masks)
  have hE := Machine.runs_compose _ _ _ _ _ hm (Machine.runs_keepFrameContext edges vertices)
  have hV := Machine.runs_compose _ _ _ _ _ hm (Machine.runs_takeFramePayload edges vertices)
  have hBit := Machine.runs_bitAt edges e.val (by simp [edges,setWord])
  simp only [edges,setWord,List.getElem_ofFn,Fin.eta] at hBit
  have hSelected := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hE) hBit
  have hArc : e.val < table.length := by
    simp only [table,List.length_map,arcOrder_length]
    exact e.isLt.trans_le (Nat.le_add_right _ _)
  have hGet := Machine.runs_batchAt table e.val hArc
  have he : table[e.val] = endpointFrame G (e,false) := by
    simp only [table,arcOrder,List.getElem_map]
    rw [List.getElem_append_left (by simp)]
    simp
  rw [he] at hGet
  have hRow := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hT) hGet
  let u := (G.ends e).1
  let v := (G.ends e).2
  have hU := Machine.runs_compose _ _ _ _ _ hRow
    (Machine.runs_keepFrameContext (List.replicate u.val true) (List.replicate v.val true))
  have hW := Machine.runs_compose _ _ _ _ _ hRow
    (Machine.runs_takeFramePayload (List.replicate u.val true) (List.replicate v.val true))
  have hBU := Machine.runs_bitAt vertices u.val (by simp [vertices,setWord])
  have hBV := Machine.runs_bitAt vertices v.val (by simp [vertices,setWord])
  simp only [vertices,setWord,List.getElem_ofFn,Fin.eta] at hBU hBV
  have hA := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hU hV) hBU
  have hB := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hW hV) hBV
  simpa only [inducedEdgeBit,input,args,i,table,masks,edges,vertices,induceEdges,mem_filter,Bool.decide_and,u,v] using
    Machine.runs_andQuery _ _ hSelected (Machine.runs_andQuery _ _ hA hB)

noncomputable def Machine.induceEdgeMask : Machine :=
  let graph := Machine.keepFrameContext
  let masks := Machine.takeFramePayload
  ((graph.compose Machine.edgeCount).pairOutput ((graph.compose Machine.arcEndpointTable).pairOutput masks)).compose
    (Machine.indexedBatch inducedEdgeBit)

theorem Machine.runs_induceEdgeMask (G : Graph) (A : Edges G) (S : Shore G) :
    Machine.induceEdgeMask.runs (frameWord (graphWord G) (frameWord (setWord A) (setWord S)))
      (setWord (G.induceEdges A S)) := by
  let masks := frameWord (setWord A) (setWord S)
  let input := frameWord (graphWord G) masks
  have hg := Machine.runs_keepFrameContext (graphWord G) masks
  have hm := Machine.runs_takeFramePayload (graphWord G) masks
  have hn := Machine.runs_edgeCount G []
  have hr := Machine.runs_arcEndpointTable G []
  rw [List.append_nil] at hn hr
  have hp := Machine.runs_pairOutput _ _ input _ _ (Machine.runs_compose _ _ _ _ _ hg hn)
    (Machine.runs_pairOutput _ _ input _ _ (Machine.runs_compose _ _ _ _ _ hg hr) hm)
  have hb := Machine.runs_indexedBatch inducedEdgeBit G.m _ _ (runs_inducedEdgeBit G A S)
  rw [flatten_ofFn_singleton] at hb
  exact Machine.runs_compose _ _ _ _ _ hp hb

end BoundedWeights
