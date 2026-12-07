module

public import Solution.Machines.IndexedBatches
public import Solution.Machines.Reachability
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.WordTransforms

/-! Assemble a square Boolean matrix from a query indexed by row and column. -/

public section
set_option autoImplicit false

namespace BoundedWeights

private noncomputable def indexMatrixRow (m : Machine) : Machine :=
  let n := Machine.takeFramePayload.compose Machine.keepFrameContext
  (n.pairOutput Machine.identityWord).compose
    ((Machine.indexedBatch m).compose (Machine.mapWord (fun b => [true,b]) [false]))

private lemma runs_indexMatrixRow (m : Machine) (n : ℕ) (dataWord : Word) (bits : Fin n → Fin n → Bool) (i : Fin n)
    (h : ∀ j : Fin n, m.runs (frameWord (List.replicate j.val true)
      (frameWord (List.replicate i.val true) (frameWord (List.replicate n true) dataWord))) [bits i j]) :
    (indexMatrixRow m).runs (frameWord (List.replicate i.val true) (frameWord (List.replicate n true) dataWord))
      (maskRowWord (List.ofFn (bits i))) := by
  let width := List.replicate n true
  let args := frameWord width dataWord
  let w := frameWord (List.replicate i.val true) args
  have hc := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (List.replicate i.val true) args)
    (Machine.runs_keepFrameContext width dataWord)
  have hp := Machine.runs_pairOutput _ _ w _ _ hc (Machine.runs_identityWord w)
  have h := Machine.runs_indexedBatch m n w _ h
  rw [flatten_ofFn_singleton] at h
  exact Machine.runs_compose _ _ _ _ _ hp (Machine.runs_compose _ _ _ _ _ h
    (Machine.runs_mapWord (fun b => [true,b]) [false] (List.ofFn (bits i))))

noncomputable def Machine.indexedMatrix (m : Machine) : Machine :=
  (Machine.keepFrameContext.pairOutput Machine.identityWord).compose (Machine.indexedBatch (indexMatrixRow m))

theorem Machine.runs_indexedMatrix (m : Machine) (n : ℕ) (dataWord : Word) (bits : Fin n → Fin n → Bool)
    (h : ∀ i j : Fin n, m.runs (frameWord (List.replicate j.val true)
      (frameWord (List.replicate i.val true) (frameWord (List.replicate n true) dataWord))) [bits i j]) :
    (Machine.indexedMatrix m).runs (frameWord (List.replicate n true) dataWord) (maskMatrixWord (adjacencyRows bits)) := by
  let width := List.replicate n true
  let input := frameWord width dataWord
  have hInit := Machine.runs_pairOutput _ _ input _ _ (Machine.runs_keepFrameContext width dataWord)
    (Machine.runs_identityWord input)
  have h := Machine.runs_indexedBatch (indexMatrixRow m) n input _ (fun i => runs_indexMatrixRow m n dataWord bits i (h i))
  simpa only [Machine.indexedMatrix,maskMatrixWord,adjacencyRows,List.flatMap_def,List.map_ofFn,Function.comp_def] using
    Machine.runs_compose _ _ _ _ _ hInit h

end BoundedWeights
