module

public import Solution.Normalization.Representatives
import Solution.Graph.RobustEncoding
import Solution.Machines.PartitionNumbering
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader

/-! Encode the quotient vertex count and the original-to-quotient vertex map. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

private def robustPartition (G : Graph) : FinPartition G.n where
  part := G.robustClass G.free
  self_mem v := (G.mem_robustClass).mpr (G.robust_refl G.free v)
  part_eq {u v} hv := by
    have h := (G.mem_robustClass).mp hv
    ext w
    simp only [G.mem_robustClass]
    exact ⟨G.robust_trans h,G.robust_trans (G.robust_symm h)⟩

private lemma robust_representatives (G : Graph) :
    (robustPartition G).representatives = G.representatives := rfl

private lemma robust_rank (G : Graph) (v : V G) :
    ((robustPartition G).rank v).val = (G.quotientVertex v).val := by
  rw [FinPartition.rank_val,G.quotientVertex_val,robust_representatives]
  rfl

private noncomputable def readRobustData : Machine := Machine.takeUnaryPrefix.pairOutput Machine.freeRobustMasks

private lemma runs_readRobustData (G : Graph) (w : Word) :
    readRobustData.runs (graphWord G ++ w) (partitionInput (robustPartition G)) := by
  have hn : Machine.takeUnaryPrefix.runs (graphWord G ++ w) (List.replicate G.n true) := by
    simp only [graphWord,List.append_assoc,List.singleton_append]
    exact Machine.runs_takeUnaryPrefix G.n _
  exact Machine.runs_pairOutput _ _ _ _ _ hn (Machine.runs_freeRobustMasks G w)

noncomputable def Machine.quotientVertexCount : Machine :=
  readRobustData.compose Machine.partitionCount

theorem Machine.runs_quotientVertexCount (G : Graph) (w : Word) :
    Machine.quotientVertexCount.runs (graphWord G ++ w) (List.replicate G.representatives.card true ++ [false]) := by
  have h := Machine.runs_partitionCount (robustPartition G)
  rw [robust_representatives] at h
  exact Machine.runs_compose _ _ _ _ _ (runs_readRobustData G w) h

/-- Encode original vertex labels in quotient coordinates. -/
noncomputable def Machine.quotientVertexMap : Machine :=
  readRobustData.compose Machine.partitionRanks

theorem Machine.runs_quotientVertexMap (G : Graph) (w : Word) :
    Machine.quotientVertexMap.runs (graphWord G ++ w)
      (List.ofFn fun v => natWord (G.quotientVertex v).val).flatten := by
  have h := Machine.runs_partitionRanks (robustPartition G)
  simp only [robust_rank] at h
  exact Machine.runs_compose _ _ _ _ _ (runs_readRobustData G w) h

end WeightedECSS
