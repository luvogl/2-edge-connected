module

public import Solution.Machines.EdgeAdjacency
public import Solution.Machines.Batch
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.SharedBatches
import Solution.Machines.WordTransforms

/-! Test adjacency by scanning a length-prefixed edge table for a marked row. -/

public section
set_option autoImplicit false

namespace BoundedWeights

abbrev AdjacencyRow := ℕ × ℕ × Bool

@[expose] def adjacencyRowWord (r : AdjacencyRow) : Word := natWord r.1 ++ natWord r.2.1 ++ [r.2.2]

@[expose] def adjacencyRowMatches (i j : ℕ) (r : AdjacencyRow) : Bool :=
  r.2.2 && ((decide (r.1 = i) && decide (r.2.1 = j)) || (decide (r.1 = j) && decide (r.2.1 = i)))

private noncomputable def frameEach : Machine := Machine.batch (Machine.frameEntry.compose Machine.frameEntry)

private lemma runs_frameEach (rows : List Word) :
    frameEach.runs (wordBatch rows) (wordBatch (rows.map batchEntryWord)) := by
  have h (w : Word) : Machine.frameEntry.runs w (batchEntryWord w) := by
    simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry w
  have jobs := Machine.runs_batch_map (Machine.frameEntry.compose Machine.frameEntry) rows id
    (fun w => batchEntryWord (batchEntryWord w)) (fun w _ =>
      Machine.runs_compose _ _ _ _ _ (h w) (h (batchEntryWord w)))
  simpa only [frameEach,List.map_id,wordBatch,List.flatMap_map,Function.comp_def] using jobs

noncomputable def Machine.anyAdjacentEdge : Machine :=
  (frameEach.mapFramePayload.compose Machine.shareBatch).compose
    ((Machine.batch (Machine.swapFrame.compose Machine.edgeAdjacencyBit)).compose Machine.anyBit)

theorem Machine.runs_anyAdjacentEdge (rows : List AdjacencyRow) (i j : ℕ) (padding : Word)
    (h : ∀ r ∈ rows, r.1 ≤ padding.length ∧ r.2.1 ≤ padding.length) :
    Machine.anyAdjacentEdge.runs
      (frameWord (unaryIndexWord i ++ (unaryIndexWord j ++ padding)) (wordBatch (rows.map adjacencyRowWord)))
      [rows.any (adjacencyRowMatches i j)] := by
  let query := unaryIndexWord i ++ (unaryIndexWord j ++ padding)
  let table := rows.map adjacencyRowWord
  have h₁ := Machine.runs_mapFramePayload frameEach query (runs_frameEach table)
  have h₂ := Machine.runs_shareBatch query (table.map batchEntryWord)
  have hJobs : sharedBatchWord query (table.map batchEntryWord) =
      wordBatch (rows.map (fun r => frameWord (adjacencyRowWord r) query)) := by
    simp only [sharedBatchWord,table,List.map_map,Function.comp_def,frameWord,batchEntryWord,
      List.append_assoc,List.cons_append]
  rw [hJobs] at h₂
  have h₃ := Machine.runs_batch_map (Machine.swapFrame.compose Machine.edgeAdjacencyBit) rows
    (fun r => frameWord (adjacencyRowWord r) query) (fun r => [adjacencyRowMatches i j r]) (fun r hr =>
      Machine.runs_compose _ _ _ _ _
        (Machine.runs_swapFrame (adjacencyRowWord r) query)
        (Machine.runs_edgeAdjacencyBit r.1 r.2.1 i j r.2.2 padding (h r hr).1 (h r hr).2))
  rw [← List.map_eq_flatMap] at h₃
  have h₄ := Machine.runs_anyBit (rows.map (adjacencyRowMatches i j))
  simp only [List.any_map,Function.comp_def,id_eq] at h₄
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ h₁ h₂)
    (Machine.runs_compose _ _ _ _ _ h₃ h₄)

end BoundedWeights
