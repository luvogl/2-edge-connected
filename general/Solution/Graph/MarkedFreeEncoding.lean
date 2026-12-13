module

public import Solution.Graph.RobustContraction
public import Solution.Machines.FrameFields
import Solution.Graph.DegreeEncoding
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FlagCounts
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Mark designated physical labels as the free edges of a graph word. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

open Graph

noncomputable def Machine.binaryEdgeCount : Machine := Machine.dropUnaryPrefix.compose Machine.readNatWord

theorem Machine.runs_binaryEdgeCount (G : Graph) : Machine.binaryEdgeCount.runs (graphWord G) (natWord G.m) := by
  have h := Machine.runs_dropVertexHeader G []
  simp only [List.append_nil] at h
  exact Machine.runs_compose _ _ _ _ _ h (Machine.runs_readNatWord G.m _)

private noncomputable def markedFreeRow : Machine :=
  let e := Machine.frameField 0
  let graph := Machine.frameField 1
  let Z := Machine.dropFrameFields 2
  let endpoints := (e.pairOutput graph).compose Machine.edgeEndpointsAt
  let a := endpoints.compose (Machine.keepFrameContext.compose Machine.countFlags)
  let b := endpoints.compose (Machine.takeFramePayload.compose Machine.countFlags)
  let test := (e.pairOutput Z).compose Machine.bitAt
  let price := test.chooseQuery (Machine.mapWord (fun _ => []) (ratWord 0))
    (Machine.mapWord (fun _ => []) (ratWord 1))
  a.concatOutput (b.concatOutput price)

private theorem runs_markedFreeRow (G : Graph) (Z : Edges G) (e : E G) :
    markedFreeRow.runs (frameFields [List.replicate e.val true,graphWord G] (setWord Z))
      (edgeRowWord (G.markedFree Z) e) := by
  let fields := [List.replicate e.val true,graphWord G]
  let w := frameFields fields (setWord Z)
  have he := Machine.runs_frameField fields (setWord Z) 0 (by simp [fields])
  have hg := Machine.runs_frameField fields (setWord Z) 1 (by simp [fields])
  have hz := Machine.runs_dropFrameFields fields (setWord Z) 2 (by simp [fields])
  change (Machine.frameField 0).runs w (List.replicate e.val true) at he
  change (Machine.frameField 1).runs w (graphWord G) at hg
  change (Machine.dropFrameFields 2).runs w (setWord Z) at hz
  have heQ := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ he hg) (Machine.runs_edgeEndpointsAt G e)
  let u := (G.ends e).1.val
  let v := (G.ends e).2.val
  have hcount (n : ℕ) : Machine.countFlags.runs (List.replicate n true) (natWord n) := by
    simpa only [List.countP_replicate,id_eq,ite_true] using Machine.runs_countFlags (List.replicate n true)
  have hA := Machine.runs_compose _ _ _ _ _ heQ (Machine.runs_compose _ _ _ _ _
    (Machine.runs_keepFrameContext (List.replicate u true) (List.replicate v true)) (hcount u))
  have hB := Machine.runs_compose _ _ _ _ _ heQ (Machine.runs_compose _ _ _ _ _
    (Machine.runs_takeFramePayload (List.replicate u true) (List.replicate v true)) (hcount v))
  have hb := Machine.runs_bitAt (setWord Z) e.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hb
  have ht := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ he hz) hb
  have hc (z : ℚ) : (Machine.mapWord (fun _ => []) (ratWord z)).runs w (ratWord z) := by
    have h := Machine.runs_mapWord (fun _ => []) (ratWord z) w
    rwa [show w.flatMap (fun _ => ([] : Word)) = [] by simp,List.nil_append] at h
  have hP := Machine.runs_chooseQuery _ _ _ (out := ratWord ((G.markedFree Z).c e)) ht
    (fun h => by simpa only [markedFree,ite_eq_left (of_decide_eq_true h)] using hc 0)
    (fun h => by simpa only [markedFree,ite_eq_right (of_decide_eq_false h)] using hc 1)
  simpa only [markedFreeRow,edgeRowWord,markedFree,u,v,List.append_assoc] using
    Machine.runs_concatOutput _ _ w _ _ hA (Machine.runs_concatOutput _ _ w _ _ hB hP)

noncomputable def Machine.markedFreeWord : Machine :=
  let graph := Machine.keepFrameContext
  let vertices := graph.compose Machine.takeUnaryPrefix
  let delimiter := Machine.mapWord (fun _ => []) [false]
  let m := graph.compose Machine.binaryEdgeCount
  let count := graph.compose Machine.edgeCount
  let rows := (count.pairOutput Machine.identityWord).compose (Machine.indexedBatch markedFreeRow)
  vertices.concatOutput (delimiter.concatOutput (m.concatOutput rows))

theorem Machine.runs_markedFreeWord (G : Graph) (Z : Edges G) :
    Machine.markedFreeWord.runs (frameWord (graphWord G) (setWord Z)) (graphWord (G.markedFree Z)) := by
  let w := frameWord (graphWord G) (setWord Z)
  let N := G.markedFree Z
  have hg := Machine.runs_keepFrameContext (graphWord G) (setWord Z)
  have hV : Machine.takeUnaryPrefix.runs (graphWord G) (List.replicate G.n true) := by
    simpa only [graphWord,List.append_assoc,List.cons_append,List.nil_append] using Machine.runs_takeUnaryPrefix G.n _
  have hv := Machine.runs_compose _ _ _ _ _ hg hV
  have hd := Machine.runs_mapWord (fun _ => []) [false] w
  rw [show w.flatMap (fun _ => ([] : Word)) = [] by simp,List.nil_append] at hd
  have hm := Machine.runs_compose _ _ _ _ _ hg (Machine.runs_binaryEdgeCount G)
  have hn := Machine.runs_edgeCount G []
  rw [List.append_nil] at hn
  have hc := Machine.runs_compose _ _ _ _ _ hg hn
  have hb := Machine.runs_indexedBatch markedFreeRow G.m w (edgeRowWord N) (runs_markedFreeRow G Z)
  have hr := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hc (Machine.runs_identityWord w)) hb
  have heq : graphWord N = List.replicate G.n true ++ [false] ++ natWord G.m ++ (List.ofFn (edgeRowWord N)).flatten := by
    rfl
  rw [show graphWord (G.markedFree Z) = graphWord N from rfl,heq]
  simpa only [Machine.markedFreeWord,List.append_assoc] using Machine.runs_concatOutput _ _ w _ _ hv
    (Machine.runs_concatOutput _ _ w _ _ hd (Machine.runs_concatOutput _ _ w _ _ hm hr))

end WeightedECSS
