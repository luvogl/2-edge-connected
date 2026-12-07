module

public import Solution.Flow.ResidualMatrix
import Solution.Machines.ComponentMasks
import Solution.Machines.Composition
import Solution.Machines.EdgeEndpoints
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedBatches
import Solution.Machines.WordTransforms

/-! Compute every residual search layer using the Boolean adjacency matrix. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.Flow

@[expose] def Network.layerWord (N : Network) (f : Label N → ℚ) (t : Vertex N) (k : ℕ) : Word :=
  setWord (residualLayer N.tail N.head N.capacity f t k)

@[expose] def Network.layerTable (N : Network) (f : Label N → ℚ) (t : Vertex N) : Word :=
  wordBatch (List.ofFn fun i : Fin (N.n+1) => N.layerWord f t i.val)

private noncomputable def readFlowLayer : Machine :=
  let rounds := Machine.contextUnaryField
  let args := Machine.takeFramePayload
  let seed := args.compose Machine.keepFrameContext
  let matrix := args.compose Machine.takeFramePayload
  (rounds.concatOutput (seed.concatOutput matrix)).compose (reachabilityMachine.compose Machine.frameEntry)

private lemma runs_readFlowLayer (N : Network) (f : Label N → ℚ) (t : Vertex N) (k : ℕ) :
    readFlowLayer.runs (frameWord (List.replicate k true)
      (frameWord (maskRowWord (setWord {t})) (maskMatrixWord (adjacencyRows (N.residualAdjacent f)))))
      (batchEntryWord (N.layerWord f t k)) := by
  let seed := maskRowWord (setWord {t})
  let matrix := maskMatrixWord (adjacencyRows (N.residualAdjacent f))
  let args := frameWord seed matrix
  let rounds := List.replicate k true
  let w := frameWord rounds args
  have hn := Machine.runs_contextUnaryField k args
  have hd := Machine.runs_takeFramePayload rounds args
  have hs := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext seed matrix)
  have hm := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload seed matrix)
  have h := Machine.runs_concatOutput _ _ w _ _ hn (Machine.runs_concatOutput _ _ w _ _ hs hm)
  have hr := Machine.runs_adjacency_reachability (N.residualAdjacent f) _
    (N.residualAdjacent_grow f) {t} k
  have hw : reachabilityWord k (adjacencyRows (N.residualAdjacent f)) (setWord {t}) = unaryIndexWord k ++ (seed ++ matrix) := by
    simp only [reachabilityWord,unaryIndexWord,List.append_assoc,List.singleton_append,seed,matrix]
  rw [hw] at hr
  have hEntry : Machine.frameEntry.runs (N.layerWord f t k) (batchEntryWord (N.layerWord f t k)) := by
    simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry (N.layerWord f t k)
  exact Machine.runs_compose _ _ _ _ _ h (Machine.runs_compose _ _ _ _ _ hr hEntry)

private noncomputable def prepareFlowLayers : Machine :=
  let t := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let count := args.compose Machine.keepFrameContext
  let extra := count.compose (Machine.mapWord (fun _ => [true]) [true])
  let matrix := args.compose Machine.takeFramePayload
  let seed := (t.pairOutput args).compose Machine.taggedSingletonMask
  extra.pairOutput (seed.pairOutput matrix)

private lemma runs_prepareFlowLayers (N : Network) (f : Label N → ℚ) (t : Vertex N) :
    prepareFlowLayers.runs (frameWord (List.replicate t.val true)
      (frameWord (List.replicate N.n true) (maskMatrixWord (adjacencyRows (N.residualAdjacent f)))))
      (frameWord (List.replicate (N.n+1) true)
        (frameWord (maskRowWord (setWord {t})) (maskMatrixWord (adjacencyRows (N.residualAdjacent f))))) := by
  let width := List.replicate N.n true
  let matrix := maskMatrixWord (adjacencyRows (N.residualAdjacent f))
  let args := frameWord width matrix
  let i := List.replicate t.val true
  let w := frameWord i args
  have hi := Machine.runs_keepFrameContext i args
  have ha := Machine.runs_takeFramePayload i args
  have hn := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext width matrix)
  have hm := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload width matrix)
  have hExtra := Machine.runs_mapWord (fun _ => [true]) [true] width
  rw [← List.map_eq_flatMap,List.map_const',List.length_replicate,← List.replicate_succ'] at hExtra
  have hCount := Machine.runs_compose _ _ _ _ _ hn hExtra
  have hSeed := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi ha) (Machine.runs_taggedSingletonMask t matrix)
  exact Machine.runs_pairOutput _ _ w _ _ hCount (Machine.runs_pairOutput _ _ w _ _ hSeed hm)

noncomputable def _root_.BoundedWeights.Machine.residualLayers : Machine :=
  prepareFlowLayers.compose (Machine.indexedBatch readFlowLayer)

theorem _root_.BoundedWeights.Machine.runs_residualLayers (N : Network) (f : Label N → ℚ) (t : Vertex N) :
    Machine.residualLayers.runs (frameWord (List.replicate t.val true)
      (frameWord (List.replicate N.n true) (maskMatrixWord (adjacencyRows (N.residualAdjacent f)))))
      (N.layerTable f t) := by
  have h := Machine.runs_indexedBatch readFlowLayer (N.n+1) _ _ (fun i => runs_readFlowLayer N f t i.val)
  simpa only [Machine.residualLayers,Network.layerTable,wordBatch,List.flatMap_def,List.map_ofFn,Function.comp_def] using
    Machine.runs_compose _ _ _ _ _ (runs_prepareFlowLayers N f t) h

end BoundedWeights.Flow
