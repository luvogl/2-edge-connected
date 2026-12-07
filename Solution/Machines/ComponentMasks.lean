module

public import Solution.Machines.Reachability
public import Solution.Machines.Batch
public import Solution.Machines.Framing
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.EdgeEndpoints
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedBatches
import Solution.Machines.WordTransforms

/-! Compute a reachability mask for each vertex of an encoded adjacency matrix. -/

public section
set_option autoImplicit false

namespace BoundedWeights

private noncomputable def singletonBit : Machine :=
  Machine.contextUnaryField.equalUnaryQuery (Machine.takeFramePayload.compose Machine.contextUnaryField)

private lemma runs_singletonBit {n : ℕ} (i j : Fin n) (table : Word) :
    singletonBit.runs (frameWord (List.replicate j.val true) (frameWord (List.replicate i.val true) table))
      [decide (j = i)] := by
  have h₁ := Machine.runs_contextUnaryField j.val (frameWord (List.replicate i.val true) table)
  have h₂ := Machine.runs_compose _ _ _ _ _
    (Machine.runs_takeFramePayload (List.replicate j.val true) (frameWord (List.replicate i.val true) table))
    (Machine.runs_contextUnaryField i.val table)
  simpa only [singletonBit,Fin.val_inj] using Machine.runs_equalUnaryQuery _ _ h₁ h₂

noncomputable def Machine.singletonMask : Machine :=
  let width := Machine.takeFramePayload.compose Machine.keepFrameContext
  (width.pairOutput Machine.identityWord).compose (Machine.indexedBatch singletonBit)

theorem Machine.runs_singletonMask {n : ℕ} (i : Fin n) (table : Word) :
    Machine.singletonMask.runs (frameWord (List.replicate i.val true) (frameWord (List.replicate n true) table))
      (setWord {i}) := by
  let width := List.replicate n true
  let context := frameWord width table
  let word := frameWord (List.replicate i.val true) context
  have h₁ := Machine.runs_compose _ _ _ _ _
    (Machine.runs_takeFramePayload (List.replicate i.val true) context) (Machine.runs_keepFrameContext width table)
  have h₂ := Machine.runs_pairOutput _ _ word width word h₁ (Machine.runs_identityWord word)
  have h₃ := Machine.runs_indexedBatch singletonBit n word (fun j => [decide (j = i)])
    (fun j => runs_singletonBit i j context)
  have hflat : (List.ofFn fun j : Fin n => [decide (j = i)]).flatten = setWord {i} := by
    have hmap : (List.ofFn fun j : Fin n => [decide (j = i)]) = (setWord {i}).map (fun b => [b]) := by
      simp only [setWord,List.map_ofFn,Function.comp_def,Finset.mem_singleton]
    simp [hmap,List.flatten_eq_flatMap,List.flatMap_map]
  rw [hflat] at h₃
  exact Machine.runs_compose _ _ _ _ _ h₂ h₃

noncomputable def Machine.taggedSingletonMask : Machine :=
  Machine.singletonMask.compose (Machine.mapWord (fun b => [true,b]) [false])

theorem Machine.runs_taggedSingletonMask {n : ℕ} (i : Fin n) (table : Word) :
    Machine.taggedSingletonMask.runs (frameWord (List.replicate i.val true) (frameWord (List.replicate n true) table))
      (maskRowWord (setWord {i})) :=
  Machine.runs_compose _ _ _ _ _ (Machine.runs_singletonMask i table)
    (Machine.runs_mapWord (fun b => [true,b]) [false] (setWord {i}))

private noncomputable def reachabilityQuery : Machine :=
  let n := Machine.takeFramePayload.compose Machine.contextUnaryField
  let matrix := Machine.takeFramePayload.compose Machine.takeFramePayload
  (n.concatOutput (Machine.taggedSingletonMask.concatOutput matrix)).compose
    (reachabilityMachine.compose Machine.frameEntry)

private lemma runs_reachabilityQuery {n : ℕ} (A : Fin n → Fin n → Bool) (i : Fin n)
    (grow : Finset (Fin n) → Finset (Fin n)) (h : ∀ U v, (∃ w, A v w = true ∧ w ∈ U) ↔ v ∈ grow U) :
    reachabilityQuery.runs (frameWord (List.replicate i.val true)
      (frameWord (List.replicate n true) (maskMatrixWord (adjacencyRows A))))
      (batchEntryWord (setWord (grow^[n] {i}))) := by
  let width := List.replicate n true
  let matrix := maskMatrixWord (adjacencyRows A)
  let dataWord := frameWord width matrix
  let index := List.replicate i.val true
  let input := frameWord index dataWord
  have h₀ := Machine.runs_takeFramePayload index dataWord
  have hn := Machine.runs_compose _ _ _ _ _ h₀ (Machine.runs_contextUnaryField n matrix)
  have hm := Machine.runs_compose _ _ _ _ _ h₀ (Machine.runs_takeFramePayload width matrix)
  have hs := Machine.runs_taggedSingletonMask i matrix
  have hsm := Machine.runs_concatOutput _ _ input _ _ hs hm
  have hl := Machine.runs_concatOutput _ _ input _ _ hn hsm
  have hr := Machine.runs_adjacency_reachability A grow h {i} n
  have hword : reachabilityWord n (adjacencyRows A) (setWord {i}) =
      unaryIndexWord n ++ (maskRowWord (setWord {i}) ++ matrix) := by
    simp only [reachabilityWord,unaryIndexWord,List.append_assoc,List.singleton_append,matrix]
  rw [hword] at hr
  have hframe : Machine.frameEntry.runs (setWord (grow^[n] {i})) (batchEntryWord (setWord (grow^[n] {i}))) := by
    simpa only [frameWord,batchEntryWord,List.append_nil] using Machine.runs_frameEntry (setWord (grow^[n] {i}))
  exact Machine.runs_compose _ _ _ _ _ hl (Machine.runs_compose _ _ _ _ _ hr hframe)

/-- Given the vertex count and an encoded matrix, return the batch of reachability masks. -/
noncomputable def Machine.componentMasks : Machine :=
  (Machine.keepFrameContext.pairOutput Machine.identityWord).compose (Machine.indexedBatch reachabilityQuery)

theorem Machine.runs_componentMasks {n : ℕ} (A : Fin n → Fin n → Bool)
    (grow : Finset (Fin n) → Finset (Fin n)) (h : ∀ U v, (∃ w, A v w = true ∧ w ∈ U) ↔ v ∈ grow U) :
    Machine.componentMasks.runs (frameWord (List.replicate n true) (maskMatrixWord (adjacencyRows A)))
      (wordBatch (List.ofFn fun i : Fin n => setWord (grow^[n] {i}))) := by
  let width := List.replicate n true
  let matrix := maskMatrixWord (adjacencyRows A)
  let graph := frameWord width matrix
  have h₁ := Machine.runs_pairOutput _ _ graph width graph
    (Machine.runs_keepFrameContext width matrix) (Machine.runs_identityWord graph)
  have h₂ := Machine.runs_indexedBatch reachabilityQuery n graph
    (fun i => batchEntryWord (setWord (grow^[n] {i}))) (fun i => runs_reachabilityQuery A i grow h)
  simpa only [Machine.componentMasks,graph,width,matrix,wordBatch,List.flatMap_def,List.map_ofFn,Function.comp_def] using
    Machine.runs_compose _ _ _ _ _ h₁ h₂

end BoundedWeights
