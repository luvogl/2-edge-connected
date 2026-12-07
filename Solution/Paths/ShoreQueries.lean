module

public import Solution.Paths.DeletionTables
public import Solution.Paths.BlockShore
import Solution.Graph.Connectivity
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.UnaryLookups

/-! Read reachability inside a shore from a framed connectivity table. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

open Graph

noncomputable def Machine.shoreJoinQuery : Machine :=
  let u := Machine.keepFrameContext
  let query := Machine.takeFramePayload
  let v := query.compose Machine.keepFrameContext
  let dataWord := query.compose Machine.takeFramePayload
  let mask := dataWord.compose Machine.keepFrameContext
  let table := dataWord.compose Machine.takeFramePayload
  let uAllowed := (u.pairOutput mask).compose Machine.bitAt
  let vAllowed := (v.pairOutput mask).compose Machine.bitAt
  let row := (u.pairOutput table).compose Machine.batchAt
  let joined := (v.pairOutput row).compose Machine.bitAt
  uAllowed.andQuery (vAllowed.andQuery joined)

theorem Machine.runs_shoreJoinQuery (G : Graph) (A : Edges G) (S : Shore G) (u v : V G) :
    Machine.shoreJoinQuery.runs (frameWord (List.replicate u.val true)
      (frameWord (List.replicate v.val true) (shoreConnectivityTable G A S)))
      [decide (G.shoreJoined A S u v)] := by
  let H := G.induceEdges A S
  let rows := List.ofFn fun a : V G => setWord (G.component H a)
  let payload := shoreConnectivityTable G A S
  let uIndex := List.replicate u.val true
  let vIndex := List.replicate v.val true
  let shared := frameWord vIndex payload
  let input := frameWord uIndex shared
  have hU := Machine.runs_keepFrameContext uIndex shared
  have hq := Machine.runs_takeFramePayload uIndex shared
  have hV := Machine.runs_compose _ _ _ _ _ hq (Machine.runs_keepFrameContext vIndex payload)
  have hd := Machine.runs_compose _ _ _ _ _ hq (Machine.runs_takeFramePayload vIndex payload)
  have hm := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext (setWord S) (wordBatch rows))
  have ht := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload (setWord S) (wordBatch rows))
  have ha := Machine.runs_bitAt (setWord S) u.val (by simp [setWord])
  have hb := Machine.runs_bitAt (setWord S) v.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at ha hb
  have hUin := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hU hm) ha
  have hVin := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hV hm) hb
  have hGet := Machine.runs_batchAt rows u.val (by simp [rows])
  simp only [rows,List.getElem_ofFn,Fin.eta] at hGet
  have hRow := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hU ht) hGet
  have hBit := Machine.runs_bitAt (setWord (G.component H u)) v.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hBit
  have hJoined := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hV hRow) hBit
  have h := Machine.runs_andQuery _ _ hUin (Machine.runs_andQuery _ _ hVin hJoined)
  have he : (decide (u ∈ S) && (decide (v ∈ S) && decide (v ∈ G.component H u))) =
      decide (G.shoreJoined A S u v) := by
    simp only [← Bool.decide_and]
    exact decide_eq_decide.mpr (by simp only [mem_component_iff,shoreJoined,H])
  rw [he] at h
  exact h

end BoundedWeights
