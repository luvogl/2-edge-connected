module

public import Solution.Machines.Batch
import Solution.Machines.Composition
import Solution.Machines.FlagCounts
import Solution.Machines.SharedBatches
import Solution.Machines.WordTransforms

/-! Write the binary count of records in a framed batch. -/

public section
set_option autoImplicit false

namespace BoundedWeights

noncomputable def Machine.batchUnaryLength : Machine := Machine.batch (Machine.mapWord (fun _ => []) [true])

theorem Machine.runs_batchUnaryLength (xs : List Word) :
    Machine.batchUnaryLength.runs (wordBatch xs) (List.replicate xs.length true) := by
  have h := Machine.runs_batch_map (Machine.mapWord (fun _ => []) [true]) xs id (fun _ => [true]) (fun x _ => by
    have hx := Machine.runs_mapWord (fun _ => []) [true] x
    rwa [List.flatMap_eq_nil_iff.mpr (by simp),List.nil_append] at hx)
  have he : xs.flatMap (fun _ => [true]) = List.replicate xs.length true := by
    simp only [← List.map_eq_flatMap,List.map_const']
  rw [he,List.map_id] at h
  exact h

noncomputable def Machine.batchLength : Machine := Machine.batchUnaryLength.compose Machine.countFlags

theorem Machine.runs_batchLength (xs : List Word) : Machine.batchLength.runs (wordBatch xs) (natWord xs.length) := by
  have hc := Machine.runs_countFlags (List.replicate xs.length true)
  simp only [List.countP_replicate,id_eq,ite_true] at hc
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_batchUnaryLength xs) hc

end BoundedWeights
