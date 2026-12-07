module

public import Solution.Paths.MatchingMixtureMachine
public import Solution.Paths.MatchingTrim
public import Solution.Graph.ForestScanMachine
public import Solution.Optimization.BidirectedEncoding
import Solution.Flow.DirectedReachEncoding
import Solution.Graph.FreeEncoding
import Solution.Machines.BatchLength
import Solution.Machines.BinaryFields
import Solution.Machines.Composition
import Solution.Machines.CountedWords
import Solution.Machines.FrameOperations
import Solution.Machines.GraphRows
import Solution.Machines.MaskOperations
import Solution.Machines.SharedBatches
import Solution.Machines.UnaryLookups

/-! Project matching arcs to their labels, trim the graph, and write each outcome. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

@[expose] def Graph.matchingArcSet (G : Graph) (y : Fin (G.m+G.m) → ℚ) : Arcs G :=
  (positiveVectorMask y).image G.bidirectedArc

lemma Graph.matchingArcSet_word (G : Graph) (y : Fin (G.m+G.m) → ℚ) :
    G.arcsWord (G.matchingArcSet y) = setWord (positiveVectorMask y) := by
  rw [G.arcsWord_arcMask]
  congr 1
  ext e
  simp [Graph.matchingArcSet,G.mem_arcMask,G.bidirectedArc.injective.eq_iff,eq_comm]

private noncomputable def labelProjection : Machine :=
  (Machine.takeCountedPrefix.pairOutput Machine.dropCountedPrefix).compose (Machine.zipMasks (· || ·))

private lemma runs_labelProjection (G : Graph) (M : Arcs G) :
    labelProjection.runs (frameWord (List.replicate G.m true) (G.arcsWord M))
      (setWord (M.image Prod.fst)) := by
  let S := (univ : Edges G).filter fun e => (e,false) ∈ M
  let T := (univ : Edges G).filter fun e => (e,true) ∈ M
  let w := frameWord (List.replicate G.m true) (G.arcsWord M)
  have hs := Machine.runs_takeCountedPrefix (setWord S) (setWord T)
  have ht := Machine.runs_dropCountedPrefix (setWord S) (setWord T)
  have hW : frameWord (List.replicate (setWord S).length true) (setWord S ++ setWord T) = w := by
    simp only [setWord,List.length_ofFn,w,Graph.arcsWord,S,T]
  rw [hW] at hs ht
  have hOr := Machine.runs_zipMasks (· || ·) (setWord S) (setWord T) (by simp [setWord])
  have hEq : List.zipWith (· || ·) (setWord S) (setWord T) = setWord (M.image Prod.fst) := by
    apply zipMasks_setWord
    intro e
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,decide_eq_true_eq,S,T,mem_filter,mem_univ,true_and]
    constructor
    · rintro (h | h)
      · exact mem_image.mpr ⟨(e,false),h,rfl⟩
      · exact mem_image.mpr ⟨(e,true),h,rfl⟩
    · intro h
      obtain ⟨⟨a,b⟩,ha,rfl⟩ := mem_image.mp h
      cases b
      · exact Or.inl ha
      · exact Or.inr ha
  rw [hEq] at hOr
  exact Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hs ht) hOr

noncomputable def Machine.trimMatching : Machine :=
  let graph := Machine.keepFrameContext
  let count := graph.compose Machine.edgeCount
  let free := graph.compose Machine.graphFreeMask
  let labels := (count.pairOutput Machine.takeFramePayload).compose labelProjection
  let forest := (graph.pairOutput (labels.pairOutput free)).compose Machine.forestScan
  (forest.pairOutput free).compose (Machine.zipMasks (fun a b => a && !b))

theorem Machine.runs_trimMatching (G : Graph) (M : Arcs G) :
    Machine.trimMatching.runs (frameWord (graphWord G) (G.arcsWord M)) (setWord (G.trimMatching M)) := by
  let graph := graphWord G
  let free := setWord G.free
  let dataWord := G.arcsWord M
  let input := frameWord graph dataWord
  have hg := Machine.runs_keepFrameContext graph dataWord
  have hm₀ := Machine.runs_edgeCount G []
  have hf₀ := Machine.runs_graphFreeMask G []
  rw [List.append_nil] at hm₀ hf₀
  have hm := Machine.runs_compose _ _ _ _ _ hg hm₀
  have hf := Machine.runs_compose _ _ _ _ _ hg hf₀
  have hl := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hm
    (Machine.runs_takeFramePayload graph dataWord)) (runs_labelProjection G M)
  have hB := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hg
    (Machine.runs_pairOutput _ _ input _ _ hl hf)) (Machine.runs_forestScan G (M.image Prod.fst) G.free)
  let B := G.forestScan (M.image Prod.fst) G.free
  have hDiff := Machine.runs_zipMasks (fun a b => a && !b) (setWord B) free (by simp [free,setWord])
  have hEq : List.zipWith (fun a b => a && !b) (setWord B) free = setWord (G.trimMatching M) := by
    apply zipMasks_setWord
    intro e
    by_cases h : e ∈ G.free <;> simp [Graph.trimMatching,B,h]
  rw [hEq] at hDiff
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hB hf) hDiff

private noncomputable def renderOutcome (masksOnly : Bool) : Machine :=
  let arcs := Machine.keepFrameContext
  let tail := Machine.takeFramePayload
  let weight := tail.compose Machine.readRatWord
  let graph := tail.compose Machine.dropRatWord
  let path := (graph.pairOutput arcs).compose Machine.trimMatching
  if masksOnly then path.compose Machine.frameEntry else arcs.concatOutput (path.concatOutput weight)

private lemma runs_renderOutcome (G : Graph) (a : MatchingPeelItem (G.m+G.m)) (masksOnly : Bool) :
    let M := G.matchingArcSet a.1
    (renderOutcome masksOnly).runs (matchingItemWord a ++ graphWord G)
      (if masksOnly then batchEntryWord (setWord (G.trimMatching M))
        else G.outcomeWord (M,G.trimMatching M) ++ ratWord a.2) := by
  let M := G.matchingArcSet a.1
  let arcs := G.arcsWord M
  let suffix := ratWord a.2 ++ graphWord G
  let input := frameWord arcs suffix
  have hInput : matchingItemWord a ++ graphWord G = input := by
    simp only [matchingItemWord,input,arcs,M,G.matchingArcSet_word,suffix,frameWord,List.append_assoc,List.cons_append]
  have ha := Machine.runs_keepFrameContext arcs suffix
  have hp := Machine.runs_takeFramePayload arcs suffix
  have hv := Machine.runs_compose _ _ _ _ _ hp (Machine.runs_readRatWord a.2 (graphWord G))
  have hg := Machine.runs_compose _ _ _ _ _ hp (Machine.runs_dropRatWord a.2 (graphWord G))
  have ht := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hg ha)
    (Machine.runs_trimMatching G M)
  rw [hInput]
  cases masksOnly
  · simpa only [renderOutcome,Graph.outcomeWord,List.append_assoc,Bool.false_eq_true,ite_false] using
      Machine.runs_concatOutput _ _ input _ _ ha (Machine.runs_concatOutput _ _ input _ _ ht hv)
  · simpa only [renderOutcome,ite_true] using Machine.runs_compose _ _ _ _ _ ht (by
      simpa only [frameWord,batchEntryWord,List.append_nil] using Machine.runs_frameEntry (setWord (G.trimMatching M)))

noncomputable def Machine.renderLayeredOutcomes : Machine :=
  (Machine.takeFramePayload.compose Machine.batchLength).concatOutput (Machine.shareBatch.compose (Machine.batch (renderOutcome false)))

noncomputable def Machine.renderLayeredMasks : Machine := Machine.shareBatch.compose (Machine.batch (renderOutcome true))

@[expose] def Graph.layeredOutcomeList (G : Graph) (xs : List (MatchingPeelItem (G.m+G.m))) : Mix (Outcome G) :=
  xs.map fun a => let M := G.matchingArcSet a.1; ((M,G.trimMatching M),a.2)

theorem Machine.runs_renderLayeredOutcomes (G : Graph) (xs : List (MatchingPeelItem (G.m+G.m))) :
    Machine.renderLayeredOutcomes.runs (frameWord (graphWord G) (wordBatch (xs.map matchingItemWord)))
      (mixWord G.outcomeWord (G.layeredOutcomeList xs)) := by
  let graph := graphWord G
  let words := xs.map matchingItemWord
  let table := wordBatch words
  let input := frameWord graph table
  have hn := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload graph table) (Machine.runs_batchLength words)
  have hs := Machine.runs_shareBatch graph words
  have hShared : sharedBatchWord graph words = wordBatch (xs.map fun a => matchingItemWord a ++ graph) := by
    simp only [sharedBatchWord,words,List.map_map,Function.comp_def]
  rw [hShared] at hs
  have hb := Machine.runs_batch_map (renderOutcome false) xs (fun a => matchingItemWord a ++ graph)
    (fun a => G.outcomeWord (G.matchingArcSet a.1,G.trimMatching (G.matchingArcSet a.1)) ++ ratWord a.2)
    (fun a _ => runs_renderOutcome G a false)
  have h := Machine.runs_concatOutput _ _ input _ _ hn (Machine.runs_compose _ _ _ _ _ hs hb)
  simpa only [Machine.renderLayeredOutcomes,Graph.layeredOutcomeList,input,mixWord,listWord,List.flatMap_map,
    List.length_map,words,Function.comp_def] using h

theorem Machine.runs_renderLayeredMasks (G : Graph) (xs : List (MatchingPeelItem (G.m+G.m))) :
    Machine.renderLayeredMasks.runs (frameWord (graphWord G) (wordBatch (xs.map matchingItemWord)))
      (wordBatch ((G.layeredOutcomeList xs).map (fun a => setWord a.1.2))) := by
  have hs := Machine.runs_shareBatch (graphWord G) (xs.map matchingItemWord)
  simp only [sharedBatchWord,List.map_map,Function.comp_def] at hs
  have hb := Machine.runs_batch_map (renderOutcome true) xs (fun a => matchingItemWord a ++ graphWord G)
    (fun a => batchEntryWord (setWord (G.trimMatching (G.matchingArcSet a.1)))) (fun a _ => runs_renderOutcome G a true)
  simpa only [Machine.renderLayeredMasks,Graph.layeredOutcomeList,wordBatch,List.map_map,List.flatMap_map,Function.comp_def] using
    Machine.runs_compose _ _ _ _ _ hs hb

end BoundedWeights
