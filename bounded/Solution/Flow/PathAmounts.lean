module

public import Solution.Flow.PathEncoding
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedBatches
import Solution.Machines.PositiveMinimum
import Solution.Machines.SharedBatches
import Solution.Machines.UnaryEquality
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Read arc membership and the bottleneck of an encoded residual path. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights.Flow

lemma Network.arcIndex_inj (N : Network) (a b : Label N × Bool) : N.arcIndex a = N.arcIndex b ↔ a = b :=
  List.idxOf_inj (N.mem_arcLabels a)

lemma Network.arcIndex_eq (N : Network) (e : Label N) (b : Bool) :
    N.arcIndex (e,b) = e.val + if b then N.m else 0 := by
  have hlen : N.arcLabels.length = N.m + N.m := by simp [Network.arcLabels]
  cases b
  · let i : Fin N.arcLabels.length := ⟨e.val,by omega⟩
    have hi : N.arcLabels.get i = (e,false) := by
      change N.arcLabels[e.val]'(by omega) = (e,false)
      simp [Network.arcLabels,e.isLt]
    simpa only [hi,i,Bool.false_eq_true,ite_false,Nat.add_zero] using N.arcIndex_get i
  · let i : Fin N.arcLabels.length := ⟨e.val+N.m,by omega⟩
    have hi : N.arcLabels.get i = (e,true) := by
      change N.arcLabels[e.val+N.m]'(by omega) = (e,true)
      simp [Network.arcLabels]
    simpa only [hi,i,ite_true] using N.arcIndex_get i

private noncomputable def pathArcCapacity : Machine :=
  let row := Machine.frameUnaryIndex.compose Machine.batchAt
  let price := (row.compose Machine.takeFramePayload).compose Machine.takeFramePayload
  price.compose Machine.frameEntry

private lemma runs_pathArcCapacity (N : Network) (f : Label N → ℚ) (a : Label N × Bool) :
    pathArcCapacity.runs (unaryIndexWord (N.arcIndex a) ++ N.residualTable f)
      (batchEntryWord (ratWord (residualCapacity N.capacity f a))) := by
  have hIdx := N.arcIndex_lt a
  have hAt := Machine.runs_batchAt (N.arcLabels.map (N.residualRow f)) (N.arcIndex a) (by simpa using hIdx)
  have hget : N.arcLabels[N.arcIndex a] = a := List.getElem_idxOf hIdx
  simp only [List.getElem_map,hget] at hAt
  have hPrefix := Machine.runs_frameUnaryIndex (N.arcIndex a) (N.residualTable f)
  have hrow := Machine.runs_compose _ _ _ _ _ hPrefix hAt
  let low := List.replicate (residualTail N.tail N.head a).val true
  let high := List.replicate (residualHead N.tail N.head a).val true
  let p := ratWord (residualCapacity N.capacity f a)
  have htail := Machine.runs_compose _ _ _ _ _ hrow (Machine.runs_takeFramePayload low (frameWord high p))
  have hprice := Machine.runs_compose _ _ _ _ _ htail (Machine.runs_takeFramePayload high p)
  have h := Machine.runs_compose _ _ _ _ _ hprice (Machine.runs_frameEntry p)
  simpa only [pathArcCapacity,batchEntryWord,frameWord,List.append_nil,p] using h

noncomputable def _root_.BoundedWeights.Machine.pathBottleneck : Machine :=
  Machine.shareBatch.compose ((Machine.batch pathArcCapacity).compose Machine.minimumPositiveRat)

theorem _root_.BoundedWeights.Machine.runs_pathBottleneck (N : Network) (f : Label N → ℚ) (P : List (Label N × Bool))
    (d : ℚ) (hp : ∀ a ∈ P, 0 < residualCapacity N.capacity f a)
    (hd : (P.map (residualCapacity N.capacity f)).min? = some d) :
    Machine.pathBottleneck.runs (frameWord (N.residualTable f) (N.pathWord P)) (ratWord d) := by
  let cap := residualCapacity N.capacity f
  let slot (a : Label N × Bool) := unaryIndexWord (N.arcIndex a)
  have hs := Machine.runs_shareBatch (N.residualTable f) (P.map slot)
  have hBatch := Machine.runs_batch_map pathArcCapacity P (fun a => slot a ++ N.residualTable f)
    (fun a => batchEntryWord (ratWord (cap a))) (fun a _ => runs_pathArcCapacity N f a)
  have he : sharedBatchWord (N.residualTable f) (P.map slot) = wordBatch (P.map (fun a => slot a ++ N.residualTable f)) := by
    simp only [sharedBatchWord,List.map_map,Function.comp_def]
  rw [he] at hs
  have hout : P.flatMap (fun a => batchEntryWord (ratWord (cap a))) = wordBatch ((P.map cap).map ratWord) := by
    simp only [wordBatch,List.flatMap_map]
  rw [hout] at hBatch
  have hMin := Machine.runs_minimumPositiveRat (P.map cap)
  have hPos (x : ℚ) (hx : x ∈ P.map cap) : 0 < x := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact hp a ha
  rw [minimumPositiveRat_eq_min hPos hd] at hMin
  exact Machine.runs_compose _ _ _ _ _ hs (Machine.runs_compose _ _ _ _ _ hBatch hMin)

theorem _root_.BoundedWeights.Machine.runs_pathBottleneck_nil (N : Network) (f : Label N → ℚ) :
    Machine.pathBottleneck.runs (frameWord (N.residualTable f) (N.pathWord [])) (ratWord 0) := by
  have hs := Machine.runs_shareBatch (N.residualTable f) []
  have hb := Machine.runs_batch pathArcCapacity [] [] List.Forall₂.nil
  exact Machine.runs_compose _ _ _ _ _ hs (Machine.runs_compose _ _ _ _ _ hb (Machine.runs_minimumPositiveRat []))

noncomputable def _root_.BoundedWeights.Machine.pathContains : Machine :=
  Machine.shareBatch.compose ((Machine.batch Machine.equalUnaryFields).compose Machine.anyBit)

theorem _root_.BoundedWeights.Machine.runs_pathContains (N : Network) (P : List (Label N × Bool))
    (a : Label N × Bool) :
    Machine.pathContains.runs (frameWord (unaryIndexWord (N.arcIndex a)) (N.pathWord P)) [decide (a ∈ P)] := by
  let enc (b : Label N × Bool) := unaryIndexWord (N.arcIndex b)
  let query := enc a
  have hs := Machine.runs_shareBatch query (P.map enc)
  have he : sharedBatchWord query (P.map enc) = wordBatch (P.map fun b => enc b ++ query) := by
    simp only [sharedBatchWord,List.map_map,Function.comp_def]
  rw [he] at hs
  have ht (b : Label N × Bool) : Machine.equalUnaryFields.runs (enc b ++ query) [decide (b = a)] := by
    simpa only [query,enc,List.append_nil,N.arcIndex_inj] using Machine.runs_equalUnaryFields (N.arcIndex b) (N.arcIndex a) []
  have hb := Machine.runs_batch_map Machine.equalUnaryFields P (fun b => enc b ++ query) (fun b => [decide (b = a)]) (fun b _ => ht b)
  rw [← List.map_eq_flatMap] at hb
  have hAny := Machine.runs_anyBit (P.map fun b => decide (b = a))
  have hDecide : (P.map fun b => decide (b = a)).any id = decide (a ∈ P) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_map,List.any_eq_true,Function.comp_def,id_eq,decide_eq_true_eq]
    exact ⟨fun ⟨b,hb,heq⟩ => heq ▸ hb,fun ha => ⟨a,ha,rfl⟩⟩
  rw [hDecide] at hAny
  exact Machine.runs_compose _ _ _ _ _ hs (Machine.runs_compose _ _ _ _ _ hb hAny)

end BoundedWeights.Flow
