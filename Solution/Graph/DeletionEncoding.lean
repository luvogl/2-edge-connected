module

public import Solution.Graph.ComponentEncoding
import Solution.Graph.Connectivity
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.MaskOperations
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Test connectivity after deleting a specified edge label. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

noncomputable def Machine.connectedAfterErase : Machine :=
  let payload := Machine.takeFramePayload
  let instanceWord := payload.compose payload
  let graph := instanceWord.compose Machine.keepFrameContext
  let tree := instanceWord.compose payload
  let root := tree.compose Machine.keepFrameContext
  let edges := tree.compose payload
  let target := payload.compose Machine.keepFrameContext
  let deleted := (Machine.keepFrameContext.pairOutput edges).compose Machine.eraseMaskBit
  let components := (graph.concatOutput deleted).compose Machine.markedComponentMasks
  let reachable := (root.pairOutput components).compose Machine.batchAt
  (target.pairOutput reachable).compose Machine.bitAt

theorem Machine.runs_connectedAfterErase (G : Graph) (T : Edges G) (r v : V G) (e : E G) :
    Machine.connectedAfterErase.runs (frameWord (List.replicate e.val true)
      (frameWord (List.replicate v.val true) (frameWord (graphWord G) (frameWord (List.replicate r.val true) (setWord T)))))
      [decide (v ∈ G.component (T.erase e) r)] := by
  let edges := setWord T
  let root := List.replicate r.val true
  let target := List.replicate v.val true
  let tree := frameWord root edges
  let dataWord := frameWord (graphWord G) tree
  let query := frameWord target dataWord
  let input := frameWord (List.replicate e.val true) query
  have h₀ := Machine.runs_takeFramePayload (List.replicate e.val true) query
  have h₁ := Machine.runs_takeFramePayload target dataWord
  have hData := Machine.runs_compose _ _ _ _ _ h₀ h₁
  have hGraph := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_keepFrameContext (graphWord G) tree)
  have hTree := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_takeFramePayload (graphWord G) tree)
  have hRoot := Machine.runs_compose _ _ _ _ _ hTree (Machine.runs_keepFrameContext root edges)
  have hEdges := Machine.runs_compose _ _ _ _ _ hTree (Machine.runs_takeFramePayload root edges)
  have hTarget := Machine.runs_compose _ _ _ _ _ h₀ (Machine.runs_keepFrameContext target dataWord)
  have hErase := Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ input _ _ (Machine.runs_keepFrameContext (List.replicate e.val true) query) hEdges)
    (Machine.runs_eraseMaskBit T e)
  have hComp := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ input _ _ hGraph hErase)
    (Machine.runs_markedComponentMasks G (T.erase e))
  have hRow := Machine.runs_batchAt (List.ofFn fun u : V G => setWord (G.component (T.erase e) u)) r.val (by simp)
  have hReach := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hRoot hComp) hRow
  simp only [List.getElem_ofFn] at hReach
  have hBit := Machine.runs_bitAt (setWord (G.component (T.erase e) r)) v.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hBit
  simpa only [Machine.connectedAfterErase] using
    Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hTarget hReach) hBit

end BoundedWeights
