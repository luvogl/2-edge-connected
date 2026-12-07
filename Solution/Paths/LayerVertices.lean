module

public import Solution.Graph.ComponentRanks
public import Solution.Paths.PortFacts
public import Solution.Paths.StateLookup
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.IndexedBatches
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms
import Solution.Paths.StateInput

/-! Gather the component rank, state, and port flags for each vertex. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

@[expose] def layerVertexWord (G : Graph) {l : ℕ} (s : G.levelState l) (v : V G) : Word :=
  let a := s (G.comp v)
  frameWord (natWord (G.componentRanks (G.comp v)).val)
    (frameWord (frameWord (natWord a.1.val) [a.2]) (portFactsWord G v))

private noncomputable def layerVertexAt : Machine :=
  let i := Machine.keepFrameContext
  let dataWord := Machine.takeFramePayload
  let ranks := dataWord.compose Machine.keepFrameContext
  let fields := dataWord.compose Machine.takeFramePayload
  let state := fields.compose Machine.keepFrameContext
  let facts := fields.compose Machine.takeFramePayload
  let rank := (i.pairOutput ranks).compose Machine.natWordAt
  let s := (i.pairOutput state).compose Machine.stateAtVertex
  let f := (i.pairOutput facts).compose Machine.batchAt
  (rank.pairOutput (s.pairOutput f)).compose Machine.frameEntry

private lemma runs_layerVertexAt (G : Graph) {l : ℕ} (s : G.levelState l) (v : V G) :
    layerVertexAt.runs (frameWord (List.replicate v.val true) (frameWord (stateRankWord G)
      (frameWord (G.stateWord s) (wordBatch (List.ofFn (portFactsWord G)))))) (batchEntryWord (layerVertexWord G s v)) := by
  let index := List.replicate v.val true
  let rankWord := stateRankWord G
  let facts := wordBatch (List.ofFn (portFactsWord G))
  let fields := frameWord (G.stateWord s) facts
  let dataWord := frameWord rankWord fields
  let input := frameWord index dataWord
  have hi := Machine.runs_keepFrameContext index dataWord
  have hd := Machine.runs_takeFramePayload index dataWord
  have hr := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext rankWord fields)
  have hF := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload rankWord fields)
  have hs := Machine.runs_compose _ _ _ _ _ hF (Machine.runs_keepFrameContext (G.stateWord s) facts)
  have hf := Machine.runs_compose _ _ _ _ _ hF (Machine.runs_takeFramePayload (G.stateWord s) facts)
  let ranks := List.ofFn fun u : V G => (G.componentRanks (G.comp u)).val
  have hRank := Machine.runs_natWordAt ranks [] v.val (by simp [ranks])
  have hWord : ranks.flatMap natWord ++ [] = rankWord := by
    simp only [ranks,rankWord,stateRankWord,List.append_nil,List.flatMap_def,List.map_ofFn,Function.comp_def]
  rw [hWord] at hRank
  simp only [ranks,List.getElem_ofFn,Fin.eta] at hRank
  have hR := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hr) hRank
  have hS := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hs)
    (Machine.runs_stateAtVertex G s v)
  have hFAt := Machine.runs_batchAt (List.ofFn (portFactsWord G)) v.val (by simp)
  simp only [List.getElem_ofFn,Fin.eta] at hFAt
  have hFacts := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hf) hFAt
  have h := Machine.runs_pairOutput _ _ input _ _ hR (Machine.runs_pairOutput _ _ input _ _ hS hFacts)
  have hEntry := Machine.runs_frameEntry (layerVertexWord G s v)
  rw [show frameWord (layerVertexWord G s v) [] = batchEntryWord (layerVertexWord G s v) by
    simp only [batchEntryWord,frameWord,List.append_nil]] at hEntry
  exact Machine.runs_compose _ _ _ _ _ h hEntry

noncomputable def Machine.layerVertices : Machine :=
  let graph := Machine.keepFrameContext
  let state := Machine.takeFramePayload
  let width := graph.compose Machine.takeUnaryPrefix
  let partition := graph.compose Machine.readFreePartition
  let k := (partition.compose Machine.partitionCount).compose Machine.takeUnaryPrefix
  let ranks := partition.compose Machine.partitionRanks
  let facts := graph.compose Machine.graphPortFacts
  let query := (width.pairOutput (ranks.pairOutput (state.pairOutput facts))).compose (Machine.indexedBatch layerVertexAt)
  k.pairOutput query

theorem Machine.runs_layerVertices (G : Graph) {l : ℕ} (s : G.levelState l) :
    Machine.layerVertices.runs (frameWord (graphWord G) (G.stateWord s))
      (frameWord (List.replicate G.k true) (wordBatch (List.ofFn (layerVertexWord G s)))) := by
  let g := graphWord G
  let w := G.stateWord s
  let n := List.replicate G.n true
  let input := frameWord g w
  have hG := Machine.runs_keepFrameContext g w
  have hS := Machine.runs_takeFramePayload g w
  have hN₀ : Machine.takeUnaryPrefix.runs g n := by
    simp only [g,graphWord,List.append_assoc,List.singleton_append,n]
    exact Machine.runs_takeUnaryPrefix _ _
  have hN := Machine.runs_compose _ _ _ _ _ hG hN₀
  have hP₀ := Machine.runs_readFreePartition G []
  have hF₀ := Machine.runs_graphPortFacts G []
  rw [List.append_nil] at hP₀ hF₀
  have hP := Machine.runs_compose _ _ _ _ _ hG hP₀
  have hCount := Machine.runs_partitionCount G.freePartition
  rw [G.freePartition_count] at hCount
  have hK := Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ hP hCount)
    (Machine.runs_takeUnaryPrefix G.k [])
  have hRank := Machine.runs_partitionRanks G.freePartition
  have hRank' : Machine.partitionRanks.runs (partitionInput G.freePartition) (stateRankWord G) := by
    simpa only [stateRankWord,G.componentRanks_apply] using hRank
  have hR := Machine.runs_compose _ _ _ _ _ hP hRank'
  have hFacts := Machine.runs_compose _ _ _ _ _ hG hF₀
  have hFields := Machine.runs_pairOutput _ _ input _ _ hN (Machine.runs_pairOutput _ _ input _ _ hR
    (Machine.runs_pairOutput _ _ input _ _ hS hFacts))
  have hAt := Machine.runs_indexedBatch layerVertexAt G.n
    (frameWord (stateRankWord G) (frameWord w (wordBatch (List.ofFn (portFactsWord G))))) _ (runs_layerVertexAt G s)
  have h := Machine.runs_compose _ _ _ _ _ hFields hAt
  have hFinal := Machine.runs_pairOutput _ _ input _ _ hK h
  simpa only [Machine.layerVertices,wordBatch,List.flatMap_def,List.map_ofFn,Function.comp_def,input,g,w] using hFinal

end BoundedWeights
