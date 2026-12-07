module

public import Solution.Graph.RobustEncoding
import Solution.Graph.ArcEncoding
import Solution.Graph.FreeEncoding
import Solution.Paths.ResidualLocality
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.UnaryLookups

/-! Mark the uninstalled links whose endpoints have distinct robust classes. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

private def residualData (G : Graph) (A : Edges G) : Word :=
  frameWord (setWord A) (frameWord (setWord G.free)
    (frameWord (wordBatch ((arcOrder G).map (endpointFrame G)))
      (wordBatch (List.ofFn fun u : V G => setWord (robustClass G A u)))))

private noncomputable def residualBit : Machine :=
  let slot := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let installed := args.compose Machine.keepFrameContext
  let rest := args.compose Machine.takeFramePayload
  let free := rest.compose Machine.keepFrameContext
  let tables := rest.compose Machine.takeFramePayload
  let arcs := tables.compose Machine.keepFrameContext
  let robust := tables.compose Machine.takeFramePayload
  let endpoints := (slot.pairOutput arcs).compose Machine.batchAt
  let u := endpoints.compose Machine.keepFrameContext
  let v := endpoints.compose Machine.takeFramePayload
  let block := (u.pairOutput robust).compose Machine.batchAt
  let joined := (v.pairOutput block).compose Machine.bitAt
  let marked := (slot.pairOutput installed).compose Machine.bitAt
  let noPrice := (slot.pairOutput free).compose Machine.bitAt
  (marked.orQuery (noPrice.orQuery joined)).negateBit

private lemma runs_residualBit (G : Graph) (A : Edges G) (e : E G) :
    residualBit.runs (frameWord (List.replicate e.val true) (residualData G A)) [decide (e ∈ G.residual A)] := by
  let E := List.replicate e.val true
  let a := setWord A
  let f := setWord G.free
  let arcs := (arcOrder G).map (endpointFrame G)
  let classes := List.ofFn fun u : V G => setWord (robustClass G A u)
  let tables := frameWord (wordBatch arcs) (wordBatch classes)
  let r := frameWord f tables
  let args := residualData G A
  let w := frameWord E args
  let u := (G.ends e).1
  let v := (G.ends e).2
  let U := List.replicate u.val true
  let V := List.replicate v.val true
  have he := Machine.runs_keepFrameContext E args
  have hArgs := Machine.runs_takeFramePayload E args
  have ha := Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_keepFrameContext a r)
  have hRest := Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_takeFramePayload a r)
  have hf := Machine.runs_compose _ _ _ _ _ hRest (Machine.runs_keepFrameContext f tables)
  have ht := Machine.runs_compose _ _ _ _ _ hRest (Machine.runs_takeFramePayload f tables)
  have hArc := Machine.runs_compose _ _ _ _ _ ht (Machine.runs_keepFrameContext (wordBatch arcs) (wordBatch classes))
  have hClass := Machine.runs_compose _ _ _ _ _ ht (Machine.runs_takeFramePayload (wordBatch arcs) (wordBatch classes))
  have hAt := Machine.runs_batchAt arcs e.val (by simpa only [arcs,List.length_map,arcOrder_length] using e.isLt.trans_le (Nat.le_add_right _ G.m))
  have hArcRow : arcs[e.val]'(by simpa only [arcs,List.length_map,arcOrder_length] using e.isLt.trans_le (Nat.le_add_right _ G.m)) =
      endpointFrame G (e,false) := by
    simp only [arcs,arcOrder,List.getElem_map]
    rw [List.getElem_append_left (by simp)]
    simp
  rw [hArcRow] at hAt
  have hEnds := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ he hArc) hAt
  have hu := Machine.runs_compose _ _ _ _ _ hEnds (Machine.runs_keepFrameContext U V)
  have hv := Machine.runs_compose _ _ _ _ _ hEnds (Machine.runs_takeFramePayload U V)
  have hRow := Machine.runs_batchAt classes u.val (by simp [classes])
  simp only [classes,List.getElem_ofFn,Fin.eta] at hRow
  have hCl := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hu hClass) hRow
  have hBit := Machine.runs_bitAt (setWord (robustClass G A u)) v.val (by simp [setWord])
  have hA := Machine.runs_bitAt a e.val (by simp [a,setWord])
  have hF := Machine.runs_bitAt f e.val (by simp [f,setWord])
  simp only [a,f,setWord,List.getElem_ofFn,Fin.eta] at hA hF
  have hBit' : Machine.bitAt.runs (frameWord V (setWord (robustClass G A u))) [decide (G.robust A u v)] := by
    simpa only [setWord,List.getElem_ofFn,Fin.eta,mem_robustClass,V] using hBit
  have hJoined := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hv hCl) hBit'
  have hMarked := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ he ha) hA
  have hFree := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ he hf) hF
  have h := Machine.runs_negateBit _ (Machine.runs_orQuery _ _ hMarked (Machine.runs_orQuery _ _ hFree hJoined))
  have hFlag : (!(decide (e ∈ A) || (decide (e ∈ G.free) || decide (G.robust A u v)))) = decide (e ∈ G.residual A) := by
    rw [← Bool.decide_or,← Bool.decide_or,← decide_not]
    apply decide_eq_decide.mpr
    simp only [mem_residual,Graph.links,mem_sdiff,mem_univ,true_and,u,v]
    tauto
  rw [hFlag] at h
  exact h

/-- The input contains the graph and the installed-edge mask. -/
noncomputable def Machine.residualMask : Machine :=
  let graph := Machine.keepFrameContext
  let installed := Machine.takeFramePayload
  let m := graph.compose Machine.edgeCount
  let free := graph.compose Machine.graphFreeMask
  let arcs := graph.compose Machine.arcEndpointTable
  let args := installed.pairOutput (free.pairOutput (arcs.pairOutput Machine.robustMasks))
  (m.pairOutput args).compose (Machine.indexedBatch residualBit)

theorem Machine.runs_residualMask (G : Graph) (A : Edges G) :
    Machine.residualMask.runs (frameWord (graphWord G) (setWord A)) (setWord (G.residual A)) := by
  let w := frameWord (graphWord G) (setWord A)
  have hg := Machine.runs_keepFrameContext (graphWord G) (setWord A)
  have ha := Machine.runs_takeFramePayload (graphWord G) (setWord A)
  have hm := Machine.runs_edgeCount G []
  rw [List.append_nil] at hm
  have hFree := Machine.runs_graphFreeMask G []
  have hArc := Machine.runs_arcEndpointTable G []
  rw [List.append_nil] at hFree hArc
  have hf := Machine.runs_compose _ _ _ _ _ hg hFree
  have ht := Machine.runs_compose _ _ _ _ _ hg hArc
  have hr := Machine.runs_robustMasks G A
  have hp := Machine.runs_pairOutput _ _ w _ _ (Machine.runs_compose _ _ _ _ _ hg hm)
    (Machine.runs_pairOutput _ _ w _ _ ha (Machine.runs_pairOutput _ _ w _ _ hf (Machine.runs_pairOutput _ _ w _ _ ht hr)))
  have h := Machine.runs_indexedBatch residualBit G.m (residualData G A) _ (runs_residualBit G A)
  rw [flatten_ofFn_singleton] at h
  exact Machine.runs_compose _ _ _ _ _ hp h

end BoundedWeights
