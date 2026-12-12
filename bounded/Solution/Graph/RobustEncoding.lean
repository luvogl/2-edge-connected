module

public import Solution.Graph.DeletionEncoding
import Solution.Graph.Connectivity
import Solution.Graph.RobustConnectivity
import Solution.Graph.FreeEncoding
import Solution.Machines.BitFolds
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.GraphPrefix
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Compute the robust classes by intersecting connectivity under each deletion. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

open Graph

@[expose] def robustClass (G : Graph) (A : Edges G) (u : V G) : Shore G := by
  classical
  exact univ.filter (G.robust A u)

lemma mem_robustClass {G : Graph} {A : Edges G} {u v : V G} :
    v ∈ robustClass G A u ↔ G.robust A u v := by simp [robustClass]

private noncomputable def plainJoin : Machine :=
  let v := Machine.keepFrameContext
  let query := Machine.takeFramePayload
  let payload := query.compose Machine.takeFramePayload
  let graph := payload.compose Machine.keepFrameContext
  let dataWord := payload.compose Machine.takeFramePayload
  let u := dataWord.compose Machine.keepFrameContext
  let selected := dataWord.compose Machine.takeFramePayload
  let components := (graph.concatOutput selected).compose Machine.markedComponentMasks
  let row := (u.pairOutput components).compose Machine.batchAt
  (v.pairOutput row).compose Machine.bitAt

private lemma runs_plainJoin (G : Graph) (A : Edges G) (u v : V G) :
    plainJoin.runs (frameWord (List.replicate v.val true)
      (frameWord (List.replicate u.val true) (frameWord (graphWord G) (frameWord (List.replicate u.val true) (setWord A)))))
      [decide (G.joined A u v)] := by
  let uLabel := List.replicate u.val true
  let vLabel := List.replicate v.val true
  let dataWord := frameWord uLabel (setWord A)
  let graph := frameWord (graphWord G) dataWord
  let query := frameWord uLabel graph
  let input := frameWord vLabel query
  have hv := Machine.runs_keepFrameContext vLabel query
  have hq := Machine.runs_takeFramePayload vLabel query
  have hf := Machine.runs_compose _ _ _ _ _ hq (Machine.runs_takeFramePayload uLabel graph)
  have hg := Machine.runs_compose _ _ _ _ _ hf (Machine.runs_keepFrameContext (graphWord G) dataWord)
  have hd := Machine.runs_compose _ _ _ _ _ hf (Machine.runs_takeFramePayload (graphWord G) dataWord)
  have hu := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext uLabel (setWord A))
  have hA := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload uLabel (setWord A))
  have hComp := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ input _ _ hg hA)
    (Machine.runs_markedComponentMasks G A)
  have hGet := Machine.runs_batchAt (List.ofFn fun i : V G => setWord (G.component A i)) u.val (by simp)
  simp only [List.getElem_ofFn,Fin.eta] at hGet
  have hRow := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hu hComp) hGet
  have hBit := Machine.runs_bitAt (setWord (G.component A u)) v.val (by simp [setWord])
  simpa only [plainJoin,input,vLabel,query,uLabel,graph,dataWord,setWord,List.getElem_ofFn,Fin.eta,mem_component_iff] using
    Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hv hRow) hBit

private noncomputable def robustQuery : Machine :=
  let normal := (Machine.keepFrameContext.pairOutput
    (Machine.takeFramePayload.compose Machine.takeFramePayload))
  let count := ((Machine.takeFramePayload.compose Machine.takeFramePayload).compose
    Machine.keepFrameContext).compose Machine.edgeCount
  let tests := (count.pairOutput normal).compose ((Machine.indexedBatch Machine.connectedAfterErase).compose Machine.allBits)
  plainJoin.andQuery tests

private lemma runs_robustQuery (G : Graph) (A : Edges G) (u v : V G) :
    robustQuery.runs (frameWord (List.replicate v.val true)
      (frameWord (List.replicate u.val true) (frameWord (graphWord G) (frameWord (List.replicate u.val true) (setWord A)))))
      [decide (v ∈ robustClass G A u)] := by
  let uLabel := List.replicate u.val true
  let vLabel := List.replicate v.val true
  let dataWord := frameWord uLabel (setWord A)
  let graph := frameWord (graphWord G) dataWord
  let query := frameWord uLabel graph
  let input := frameWord vLabel query
  let deletionInput := frameWord vLabel graph
  have hv := Machine.runs_keepFrameContext vLabel query
  have hq := Machine.runs_takeFramePayload vLabel query
  have hf := Machine.runs_compose _ _ _ _ _ hq (Machine.runs_takeFramePayload uLabel graph)
  have hg := Machine.runs_compose _ _ _ _ _ hf (Machine.runs_keepFrameContext (graphWord G) dataWord)
  have hCount : Machine.edgeCount.runs (graphWord G) (List.replicate G.m true) := by
    simpa only [List.append_nil] using Machine.runs_edgeCount G []
  have hn := Machine.runs_compose _ _ _ _ _ hg hCount
  have hd := Machine.runs_pairOutput _ _ input _ _ hv hf
  have hb := Machine.runs_indexedBatch Machine.connectedAfterErase G.m deletionInput
    (fun e => [decide (v ∈ G.component (A.erase e) u)]) (Machine.runs_connectedAfterErase G A u v)
  simp only [mem_component_iff] at hb
  rw [flatten_ofFn_singleton] at hb
  let flags := List.ofFn fun e : E G => decide (G.joined (A.erase e) u v)
  have hAll := Machine.runs_allBits flags
  have hFlags : flags.all id = decide (∀ e : E G, G.joined (A.erase e) u v) := by
    apply Bool.eq_iff_iff.mpr
    simp only [flags,List.all_eq_true,id_eq,List.mem_ofFn,decide_eq_true_eq]
    refine ⟨fun h i => of_decide_eq_true (h _ ⟨i,rfl⟩),?_⟩
    intro h b hb
    obtain ⟨i,hi⟩ := hb
    rw [← hi]
    exact decide_eq_true (h i)
  rw [hFlags] at hAll
  have hTests := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hn hd)
    (Machine.runs_compose _ _ _ _ _ hb hAll)
  have h := Machine.runs_andQuery _ _ (runs_plainJoin G A u v) hTests
  have he : (decide (G.joined A u v) && decide (∀ e, G.joined (A.erase e) u v)) =
      decide (v ∈ robustClass G A u) := by
    simp only [← Bool.decide_and,mem_robustClass,robust_iff_erase,decide_eq_decide]
    refine ⟨fun h => ⟨h.1,fun i _ => h.2 i⟩,fun h => ⟨h.1,fun i => ?_⟩⟩
    by_cases hi : i ∈ A
    · exact h.2 i hi
    · simpa only [erase_eq_of_notMem hi] using h.1
  rw [he] at h
  simpa only [robustQuery] using h

private noncomputable def robustRow : Machine :=
  let graph := Machine.takeFramePayload.compose Machine.keepFrameContext
  let count := graph.compose Machine.takeUnaryPrefix
  let dataWord := Machine.takeFramePayload
  let root := Machine.keepFrameContext
  let arguments := root.pairOutput (graph.pairOutput
    (root.pairOutput (dataWord.compose Machine.takeFramePayload)))
  (count.pairOutput arguments).compose (Machine.indexedBatch robustQuery)

private lemma runs_robustRow (G : Graph) (A : Edges G) (u : V G) :
    robustRow.runs (frameWord (List.replicate u.val true) (frameWord (graphWord G) (setWord A)))
      (setWord (robustClass G A u)) := by
  let root := List.replicate u.val true
  let payload := frameWord (graphWord G) (setWord A)
  let input := frameWord root payload
  have hu := Machine.runs_keepFrameContext root payload
  have hp := Machine.runs_takeFramePayload root payload
  have hg := Machine.runs_compose _ _ _ _ _ hp (Machine.runs_keepFrameContext (graphWord G) (setWord A))
  have hA := Machine.runs_compose _ _ _ _ _ hp (Machine.runs_takeFramePayload (graphWord G) (setWord A))
  have hn : Machine.takeUnaryPrefix.runs (graphWord G) (List.replicate G.n true) := by
    simp only [graphWord,List.append_assoc,List.singleton_append]
    exact Machine.runs_takeUnaryPrefix G.n _
  have hCount := Machine.runs_compose _ _ _ _ _ hg hn
  have hArgs := Machine.runs_pairOutput _ _ input _ _ hu
    (Machine.runs_pairOutput _ _ input _ _ hg (Machine.runs_pairOutput _ _ input _ _ hu hA))
  have hb := Machine.runs_indexedBatch robustQuery G.n _
    (fun v => [decide (v ∈ robustClass G A u)]) (runs_robustQuery G A u)
  rw [flatten_ofFn_singleton] at hb
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hCount hArgs) hb

/-- Return the robust class of each vertex for the marked edge set. -/
noncomputable def Machine.robustMasks : Machine :=
  let count := Machine.keepFrameContext.compose Machine.takeUnaryPrefix
  (count.pairOutput Machine.identityWord).compose (Machine.indexedBatch (robustRow.compose Machine.frameEntry))

theorem Machine.runs_robustMasks (G : Graph) (A : Edges G) :
    Machine.robustMasks.runs (frameWord (graphWord G) (setWord A))
      (wordBatch (List.ofFn fun u : V G => setWord (robustClass G A u))) := by
  let input := frameWord (graphWord G) (setWord A)
  have hn : Machine.takeUnaryPrefix.runs (graphWord G) (List.replicate G.n true) := by
    simp only [graphWord,List.append_assoc,List.singleton_append]
    exact Machine.runs_takeUnaryPrefix G.n _
  have hCount := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext (graphWord G) (setWord A)) hn
  have hInit := Machine.runs_pairOutput _ _ input _ _ hCount (Machine.runs_identityWord input)
  have hb := Machine.runs_indexedBatch (robustRow.compose Machine.frameEntry) G.n input
    (fun u => batchEntryWord (setWord (robustClass G A u))) (fun u =>
      Machine.runs_compose _ _ _ _ _ (runs_robustRow G A u) (by
        simpa only [frameWord,batchEntryWord,List.append_nil] using Machine.runs_frameEntry (setWord (robustClass G A u))))
  simpa only [Machine.robustMasks,wordBatch,List.flatMap_def,List.map_ofFn,Function.comp_def] using
    Machine.runs_compose _ _ _ _ _ hInit hb

/-- Return a robust free component mask for each vertex. -/
noncomputable def Machine.freeRobustMasks : Machine :=
  (Machine.graphPrefix.pairOutput Machine.graphFreeMask).compose Machine.robustMasks

theorem Machine.runs_freeRobustMasks (G : Graph) (suffix : Word) :
    Machine.freeRobustMasks.runs (graphWord G ++ suffix)
      (wordBatch (List.ofFn fun u : V G => setWord (robustClass G G.free u))) :=
  Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_graphPrefix G suffix) (Machine.runs_graphFreeMask G suffix))
    (Machine.runs_robustMasks G G.free)

end BoundedWeights
