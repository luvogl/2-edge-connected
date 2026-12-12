module

public import Solution.Paths.LayerArcArithmetic
public import Solution.Paths.MatchingCapEncoding
public import Solution.Optimization.BidirectedEncoding
import Solution.Graph.ArcEncoding
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphPrefix
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.UnaryArithmetic
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms
import Solution.Machines.TrimSuffix

/-! Read guide values and vertex facts in labelled arc order. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

@[expose] def Graph.layerMatching (G : Graph) : MatchingSystem (Fin (G.m+G.m)) (Fin G.k) (Fin G.k) where
  left i := G.componentRanks (G.comp (G.arcEnds (G.bidirectedArc i)).1)
  right i := G.componentRanks (G.comp (G.arcEnds (G.bidirectedArc i)).2)

@[expose] def Graph.layerRawVector (G : Graph) {l : ℕ} (s : G.levelState l) (g : Guide G) : Fin (G.m+G.m) → ℚ :=
  guideArcWeight G s g ∘ G.bidirectedArc

private def arcVerticesContext (G : Graph) {l : ℕ} (s : G.levelState l) : Word :=
  frameWord (wordBatch ((arcOrder G).map (endpointFrame G))) (wordBatch (List.ofFn (layerVertexWord G s)))

private noncomputable def readArcVertices (flip : Bool) : Machine :=
  let index := Machine.keepFrameContext
  let dataWord := Machine.takeFramePayload
  let endpoints := dataWord.compose Machine.keepFrameContext
  let vertices := dataWord.compose Machine.takeFramePayload
  let edge := (index.pairOutput endpoints).compose Machine.batchAt
  let lo := edge.compose Machine.keepFrameContext
  let hi := edge.compose Machine.takeFramePayload
  let tail := ((if flip then hi else lo).pairOutput vertices).compose Machine.batchAt
  let head := ((if flip then lo else hi).pairOutput vertices).compose Machine.batchAt
  tail.pairOutput head

private lemma runs_readArcVertices (G : Graph) {l : ℕ} (s : G.levelState l) (e : E G) (flip : Bool) :
    let a := G.arcEnds (e,flip)
    (readArcVertices flip).runs (frameWord (List.replicate e.val true) (arcVerticesContext G s))
      (frameWord (layerVertexWord G s a.1) (layerVertexWord G s a.2)) := by
  let index := List.replicate e.val true
  let E := wordBatch ((arcOrder G).map (endpointFrame G))
  let rows := List.ofFn (layerVertexWord G s)
  let vertexTable := wordBatch rows
  let ctx := arcVerticesContext G s
  let input := frameWord index ctx
  have hi := Machine.runs_keepFrameContext index ctx
  have hd := Machine.runs_takeFramePayload index ctx
  have hE := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext E vertexTable)
  have hV := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload E vertexTable)
  have hAt := Machine.runs_batchAt ((arcOrder G).map (endpointFrame G)) e.val (by rw [List.length_map,arcOrder_length]; omega)
  rw [arcEndpointAt_edge G e] at hAt
  have he := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hE) hAt
  let U := List.replicate (G.ends e).1.val true
  let W := List.replicate (G.ends e).2.val true
  have hu := Machine.runs_compose _ _ _ _ _ he (Machine.runs_keepFrameContext U W)
  have hw := Machine.runs_compose _ _ _ _ _ he (Machine.runs_takeFramePayload U W)
  have hAtV (v : V G) : Machine.batchAt.runs (frameWord (List.replicate v.val true) vertexTable) (layerVertexWord G s v) := by
    have h := Machine.runs_batchAt rows v.val (by simp [rows])
    simpa only [rows,List.getElem_ofFn,Fin.eta] using h
  have hLo := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hu hV) (hAtV (G.ends e).1)
  have hHi := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hw hV) (hAtV (G.ends e).2)
  cases flip
  · exact Machine.runs_pairOutput _ _ input _ _ hLo hHi
  · exact Machine.runs_pairOutput _ _ input _ _ hHi hLo

private noncomputable def arcRankEntry (flip : Bool) : Machine :=
  let vertices := readArcVertices flip
  let left := vertices.compose (Machine.keepFrameContext.compose Machine.keepFrameContext)
  let right := vertices.compose (Machine.takeFramePayload.compose Machine.keepFrameContext)
  (left.pairOutput right).compose Machine.frameEntry

private lemma runs_arcRankEntry (G : Graph) {l : ℕ} (s : G.levelState l) (e : E G) (flip : Bool) :
    let a := G.arcEnds (e,flip)
    (arcRankEntry flip).runs (frameWord (List.replicate e.val true) (arcVerticesContext G s))
      (batchEntryWord (frameWord (natWord (G.componentRanks (G.comp a.1)).val)
        (natWord (G.componentRanks (G.comp a.2)).val))) := by
  let a := G.arcEnds (e,flip)
  let leftWord := layerVertexWord G s a.1
  let rightWord := layerVertexWord G s a.2
  let input := frameWord (List.replicate e.val true) (arcVerticesContext G s)
  have h := runs_readArcVertices G s e flip
  have hRank (u : V G) : Machine.keepFrameContext.runs (layerVertexWord G s u)
      (natWord (G.componentRanks (G.comp u)).val) := Machine.runs_keepFrameContext _ _
  have hL := Machine.runs_compose _ _ _ _ _ h (Machine.runs_compose _ _ _ _ _
    (Machine.runs_keepFrameContext leftWord rightWord) (hRank a.1))
  have hR := Machine.runs_compose _ _ _ _ _ h (Machine.runs_compose _ _ _ _ _
    (Machine.runs_takeFramePayload leftWord rightWord) (hRank a.2))
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hL hR) (by
    simpa only [batchEntryWord,frameWord,List.append_nil] using
      Machine.runs_frameEntry (frameWord (natWord (G.componentRanks (G.comp a.1)).val) (natWord (G.componentRanks (G.comp a.2)).val)))

private noncomputable def arcWeightEntry (l : ℕ) (flip : Bool) : Machine :=
  let idx := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let vertices := args.compose Machine.keepFrameContext
  let guide := args.compose Machine.takeFramePayload
  let arc := (idx.pairOutput vertices).compose (readArcVertices flip)
  let value := (idx.pairOutput guide).compose Machine.ratWordAt
  (arc.pairOutput value).compose (Machine.layerArcWeight l)

private lemma runs_arcWeightEntry (G : Graph) {l : ℕ} (s : G.levelState l) (g : Guide G) (e : E G) (flip : Bool) :
    (arcWeightEntry l flip).runs
      (frameWord (List.replicate e.val true) (frameWord (arcVerticesContext G s) (guideWord g)))
      (ratWord (guideArcWeight G s g (e,flip))) := by
  let index := List.replicate e.val true
  let ctx := arcVerticesContext G s
  let args := frameWord ctx (guideWord g)
  let input := frameWord index args
  have hi := Machine.runs_keepFrameContext index args
  have ha := Machine.runs_takeFramePayload index args
  have hc := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext ctx (guideWord g))
  have hg := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload ctx (guideWord g))
  have hArc := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hc) (runs_readArcVertices G s e flip)
  have hG := Machine.runs_ratWordAt (List.ofFn g) [] e.val (by simp)
  have hWord : (List.ofFn g).flatMap ratWord ++ [] = guideWord g := by
    simp only [guideWord,List.append_nil,List.flatMap_def,List.map_ofFn,Function.comp_def]
  rw [hWord] at hG
  simp only [List.getElem_ofFn,Fin.eta] at hG
  have hValue := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hg) hG
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hArc hValue) (Machine.runs_layerArcWeight G s g (e,flip))

private lemma runs_arcRanks (G : Graph) {l : ℕ} (s : G.levelState l) :
    ((Machine.indexedBatch (arcRankEntry false)).concatOutput (Machine.indexedBatch (arcRankEntry true))).runs
      (frameWord (List.replicate G.m true) (arcVerticesContext G s)) G.layerMatching.rankTable := by
  let f (a : Arc G) := frameWord (natWord (G.componentRanks (G.comp (G.arcEnds a).1)).val)
    (natWord (G.componentRanks (G.comp (G.arcEnds a).2)).val)
  let input := frameWord (List.replicate G.m true) (arcVerticesContext G s)
  have h (flip : Bool) := Machine.runs_indexedBatch (arcRankEntry flip) G.m (arcVerticesContext G s)
    (fun e => batchEntryWord (f (e,flip))) (fun e => runs_arcRankEntry G s e flip)
  have hRows : List.ofFn G.layerMatching.rankRecord = List.ofFn (f ∘ G.bidirectedArc) := rfl
  unfold MatchingSystem.rankTable
  rw [hRows,G.ofFn_bidirectedArc f]
  simpa only [wordBatch,List.flatMap_def,List.map_append,List.flatten_append,List.map_ofFn,Function.comp_def,input] using
    Machine.runs_concatOutput _ _ input _ _ (h false) (h true)

private lemma runs_arcWeights (G : Graph) {l : ℕ} (s : G.levelState l) (g : Guide G) :
    ((Machine.indexedBatch (arcWeightEntry l false)).concatOutput (Machine.indexedBatch (arcWeightEntry l true))).runs
      (frameWord (List.replicate G.m true) (frameWord (arcVerticesContext G s) (guideWord g)))
      (vectorWord (G.layerRawVector s g)) := by
  let input := frameWord (List.replicate G.m true) (frameWord (arcVerticesContext G s) (guideWord g))
  have h (flip : Bool) := Machine.runs_indexedBatch (arcWeightEntry l flip) G.m
    (frameWord (arcVerticesContext G s) (guideWord g)) _ (fun e => runs_arcWeightEntry G s g e flip)
  rw [vectorWord,Graph.layerRawVector,G.ofFn_bidirectedArc]
  simpa only [List.flatMap_def,List.map_append,List.flatten_append,List.map_ofFn,Function.comp_def,input] using
    Machine.runs_concatOutput _ _ input _ _ (h false) (h true)

@[expose] def layerMatchingInput (G : Graph) {l : ℕ} (s : G.levelState l) (g : Guide G) : Word :=
  frameWord (List.replicate (G.m+G.m) true) (frameWord (List.replicate G.k true)
    (frameWord G.layerMatching.rankTable (vectorWord (G.layerRawVector s g))))

noncomputable def Machine.prepareLayerArcs (l : ℕ) : Machine :=
  let graph := Machine.graphPrefix
  let m := Machine.edgeCount
  let guide := Machine.dropGraph
  let dataWord := m.pairOutput guide
  let state := dataWord.compose Machine.dropRatWords
  let g := dataWord.compose ((Machine.dropRatWords.pairOutput Machine.takeFramePayload).compose Machine.trimSuffix)
  let vertices := (graph.pairOutput state).compose Machine.layerVertices
  let rankCount := vertices.compose Machine.keepFrameContext
  let table := vertices.compose Machine.takeFramePayload
  let endpoints := Machine.arcEndpointTable
  let ctx := endpoints.pairOutput table
  let ranks := (m.pairOutput ctx).compose ((Machine.indexedBatch (arcRankEntry false)).concatOutput (Machine.indexedBatch (arcRankEntry true)))
  let weights := (m.pairOutput (ctx.pairOutput g)).compose
    ((Machine.indexedBatch (arcWeightEntry l false)).concatOutput (Machine.indexedBatch (arcWeightEntry l true)))
  let count := m.concatOutput m
  count.pairOutput (rankCount.pairOutput (ranks.pairOutput weights))

theorem Machine.runs_prepareLayerArcs (G : Graph) {l : ℕ} (s : G.levelState l) (g : Guide G) :
    (Machine.prepareLayerArcs l).runs (graphWord G ++ guideWord g ++ G.stateWord s) (layerMatchingInput G s g) := by
  let tail := G.stateWord s
  let guide := guideWord g
  let dataWord := guide ++ tail
  let input := graphWord G ++ dataWord
  let m := List.replicate G.m true
  let gv := List.ofFn g
  have hGuide : gv.flatMap ratWord = guide := by
    simp only [gv,guide,guideWord,List.flatMap_def,List.map_ofFn,Function.comp_def]
  have hg := Machine.runs_graphPrefix G dataWord
  have hm := Machine.runs_edgeCount G dataWord
  have hD := Machine.runs_dropGraph G dataWord
  have hData := Machine.runs_pairOutput _ _ input _ _ hm hD
  have hState := Machine.runs_dropRatWords gv tail G.m (by simp [gv])
  have hEmpty : gv.drop G.m = [] := List.drop_eq_nil_of_le (by simp [gv])
  simp only [hGuide,hEmpty,List.flatMap_nil,List.nil_append] at hState
  have hTake := Machine.runs_trimSuffix tail guide tail rfl
  have hG := Machine.runs_compose _ _ _ _ _ hData
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hState (Machine.runs_takeFramePayload m dataWord)) hTake)
  have hs := Machine.runs_compose _ _ _ _ _ hData hState
  have hVerts := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hg hs) (Machine.runs_layerVertices G s)
  let k := List.replicate G.k true
  let V := wordBatch (List.ofFn (layerVertexWord G s))
  have hk := Machine.runs_compose _ _ _ _ _ hVerts (Machine.runs_keepFrameContext k V)
  have hV := Machine.runs_compose _ _ _ _ _ hVerts (Machine.runs_takeFramePayload k V)
  have hE := Machine.runs_arcEndpointTable G dataWord
  have hCtx := Machine.runs_pairOutput _ _ input _ _ hE hV
  have hR := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hm hCtx) (runs_arcRanks G s)
  have hW := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hm
    (Machine.runs_pairOutput _ _ input _ _ hCtx hG)) (runs_arcWeights G s g)
  have hCount := Machine.runs_concatOutput _ _ input _ _ hm hm
  rw [List.replicate_append_replicate] at hCount
  have h := Machine.runs_pairOutput _ _ input _ _ hCount (Machine.runs_pairOutput _ _ input _ _ hk
    (Machine.runs_pairOutput _ _ input _ _ hR hW))
  simpa only [Machine.prepareLayerArcs,input,dataWord,guide,tail,List.append_assoc,layerMatchingInput,k] using h

end BoundedWeights
