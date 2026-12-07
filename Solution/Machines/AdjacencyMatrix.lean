module

public import Solution.Machines.AdjacencyScan
public import Solution.Machines.Reachability
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedBatches
import Solution.Machines.WordTransforms

/-! Enumerate vertex pairs to form a Boolean adjacency matrix. -/

public section
set_option autoImplicit false

namespace BoundedWeights

@[expose] def rowAdjacency (rows : List AdjacencyRow) (i j : ℕ) : Bool :=
  decide (i = j) || rows.any (adjacencyRowMatches i j)

private noncomputable def matrixBit : Machine :=
  let i := Machine.takeFramePayload.compose Machine.contextUnaryField
  let j := Machine.contextUnaryField
  let graph := Machine.takeFramePayload.compose Machine.takeFramePayload
  let vertices := graph.compose Machine.keepFrameContext
  let table := graph.compose Machine.takeFramePayload
  let label := (i.concatOutput j).concatOutput vertices
  (i.equalUnaryQuery j).orQuery ((label.pairOutput table).compose Machine.anyAdjacentEdge)

private lemma runs_matrixBit (rows : List AdjacencyRow) (n i j : ℕ)
    (h : ∀ r ∈ rows, r.1 ≤ n ∧ r.2.1 ≤ n) :
    matrixBit.runs (frameWord (List.replicate j true)
      (frameWord (List.replicate i true) (frameWord (List.replicate n true) (wordBatch (rows.map adjacencyRowWord)))))
      [rowAdjacency rows i j] := by
  let vertices := List.replicate n true
  let table := wordBatch (rows.map adjacencyRowWord)
  let graph := frameWord vertices table
  let rowInput := frameWord (List.replicate i true) graph
  let input := frameWord (List.replicate j true) rowInput
  have hj := Machine.runs_contextUnaryField j rowInput
  have hi₀ := Machine.runs_takeFramePayload (List.replicate j true) rowInput
  have hi := Machine.runs_compose _ _ _ _ _ hi₀ (Machine.runs_contextUnaryField i graph)
  have hgraph := Machine.runs_compose _ _ _ _ _ hi₀ (Machine.runs_takeFramePayload (List.replicate i true) graph)
  have hv := Machine.runs_compose _ _ _ _ _ hgraph (Machine.runs_keepFrameContext vertices table)
  have ht := Machine.runs_compose _ _ _ _ _ hgraph (Machine.runs_takeFramePayload vertices table)
  have hij := Machine.runs_concatOutput _ _ input _ _ hi hj
  have hlabels := Machine.runs_concatOutput _ _ input _ _ hij hv
  rw [List.append_assoc] at hlabels
  have hquery := Machine.runs_pairOutput _ _ input _ _ hlabels ht
  have hscan := Machine.runs_anyAdjacentEdge rows i j vertices (by simpa [vertices] using h)
  exact Machine.runs_orQuery _ _ (Machine.runs_equalUnaryQuery _ _ hi hj)
    (Machine.runs_compose _ _ _ _ _ hquery hscan)

private noncomputable def matrixRow : Machine :=
  let width := Machine.takeFramePayload.compose Machine.keepFrameContext
  (width.pairOutput Machine.identityWord).compose
    ((Machine.indexedBatch matrixBit).compose (Machine.mapWord (fun b => [true,b]) [false]))

private lemma runs_matrixRow (rows : List AdjacencyRow) (n i : ℕ)
    (h : ∀ r ∈ rows, r.1 ≤ n ∧ r.2.1 ≤ n) :
    matrixRow.runs (frameWord (List.replicate i true) (frameWord (List.replicate n true) (wordBatch (rows.map adjacencyRowWord))))
      (maskRowWord (List.ofFn fun j : Fin n => rowAdjacency rows i j.val)) := by
  let vertices := List.replicate n true
  let table := wordBatch (rows.map adjacencyRowWord)
  let graph := frameWord vertices table
  let input := frameWord (List.replicate i true) graph
  have hv := Machine.runs_compose _ _ _ _ _
    (Machine.runs_takeFramePayload (List.replicate i true) graph) (Machine.runs_keepFrameContext vertices table)
  have hp := Machine.runs_pairOutput _ _ input vertices input hv (Machine.runs_identityWord input)
  have hb := Machine.runs_indexedBatch matrixBit n input (fun j => [rowAdjacency rows i j.val])
    (fun j => runs_matrixBit rows n i j.val h)
  let bits := List.ofFn fun j : Fin n => rowAdjacency rows i j.val
  have hbits : (List.ofFn fun j : Fin n => [rowAdjacency rows i j.val]).flatten = bits := by
    have hmap : (List.ofFn fun j : Fin n => [rowAdjacency rows i j.val]) = bits.map (fun b => [b]) := by
      simp only [bits,List.map_ofFn,Function.comp_def]
    simp [hmap,List.flatten_eq_flatMap,List.flatMap_map]
  rw [hbits] at hb
  exact Machine.runs_compose _ _ _ _ _ hp (Machine.runs_compose _ _ _ _ _ hb
    (Machine.runs_mapWord (fun b => [true,b]) [false] bits))

/-- Convert a marked edge table to a square Boolean matrix with diagonal entries. -/
noncomputable def Machine.adjacencyMatrix : Machine :=
  (Machine.keepFrameContext.pairOutput Machine.identityWord).compose (Machine.indexedBatch matrixRow)

theorem Machine.runs_adjacencyMatrix (rows : List AdjacencyRow) (n : ℕ)
    (h : ∀ r ∈ rows, r.1 ≤ n ∧ r.2.1 ≤ n) :
    Machine.adjacencyMatrix.runs (frameWord (List.replicate n true) (wordBatch (rows.map adjacencyRowWord)))
      (maskMatrixWord (adjacencyRows (fun i j : Fin n => rowAdjacency rows i.val j.val))) := by
  let vertices := List.replicate n true
  let table := wordBatch (rows.map adjacencyRowWord)
  let graph := frameWord vertices table
  let row (i : Fin n) := maskRowWord (List.ofFn fun j : Fin n => rowAdjacency rows i.val j.val)
  have h₁ := Machine.runs_pairOutput _ _ graph vertices graph
    (Machine.runs_keepFrameContext vertices table) (Machine.runs_identityWord graph)
  have h₂ := Machine.runs_indexedBatch matrixRow n graph row (fun i => runs_matrixRow rows n i.val h)
  have hflat : (List.ofFn row).flatten =
      maskMatrixWord (adjacencyRows (fun i j : Fin n => rowAdjacency rows i.val j.val)) := by
    simp only [maskMatrixWord,adjacencyRows,List.flatMap_def,List.map_ofFn,Function.comp_def,row]
  rw [hflat] at h₂
  exact Machine.runs_compose _ _ _ _ _ h₁ h₂

end BoundedWeights
