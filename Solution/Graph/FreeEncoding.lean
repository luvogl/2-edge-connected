module

public import Model
import Solution.Graph.Connectivity
import Solution.Machines.BinaryFields
import Solution.Machines.Composition
import Solution.Machines.EdgeTable
import Solution.Machines.FrameOperations
import Solution.Machines.SharedBatches

/-! Read the free-edge mask from the graph encoding. -/

public section
set_option autoImplicit false

namespace BoundedWeights

open Graph

private noncomputable def freeFlag : Machine := Machine.dropNatWord.compose Machine.dropNatWord

noncomputable def Machine.graphFreeMask : Machine :=
  (Machine.readEdgeTable.compose Machine.takeFramePayload).compose (Machine.batch freeFlag)

theorem Machine.runs_graphFreeMask (G : Graph) (suffix : Word) :
    Machine.graphFreeMask.runs (graphWord G ++ suffix) (setWord G.free) := by
  have h₁ := Machine.runs_compose _ _ _ _ _ (Machine.runs_readEdgeTable G suffix)
    (Machine.runs_takeFramePayload (List.replicate G.n true) (edgeTable G))
  let idx := List.ofFn fun e : E G => e
  let row (e : E G) := natWord (G.ends e).1.val ++ natWord (G.ends e).2.val ++ [decide (G.c e = 0)]
  have hd (e : E G) : freeFlag.runs (row e) [decide (e ∈ G.free)] := by
    have h := Machine.runs_compose _ _ _ _ _
      (Machine.runs_dropNatWord (G.ends e).1.val (natWord (G.ends e).2.val ++ [decide (G.c e = 0)]))
      (Machine.runs_dropNatWord (G.ends e).2.val [decide (G.c e = 0)])
    simpa only [freeFlag,row,List.append_assoc,mem_free_iff] using h
  have h₂ := Machine.runs_batch_map freeFlag idx row (fun e => [decide (e ∈ G.free)]) (fun e _ => hd e)
  have he : idx.flatMap (fun e => [decide (e ∈ G.free)]) = setWord G.free := by
    rw [← List.map_eq_flatMap]
    simp only [idx,setWord,List.map_ofFn,Function.comp_def]
  rw [he] at h₂
  have h₂' : (Machine.batch freeFlag).runs (edgeTable G) (setWord G.free) := by
    simpa only [idx,row,List.map_ofFn,Function.comp_def,edgeTable] using h₂
  exact Machine.runs_compose _ _ _ _ _ h₁ h₂'

end BoundedWeights
