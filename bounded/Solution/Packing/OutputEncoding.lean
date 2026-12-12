module

public import Solution.Packing.InputEncoding
public import Solution.Packing.PairMachine
import Solution.Flow.EnteringArcs
import Solution.Machines.BinaryFields
import Solution.Machines.Composition
import Solution.Machines.BatchLength
import Solution.Machines.FrameOperations
import Solution.Machines.SharedBatches
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Replace each integral capacity mask by its supported rooted pair. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

@[expose] def Graph.packingSupport (G : Graph) (y : Fin (G.m+G.m) → ℚ) : Arcs G :=
  univ.filter fun a => 0 < y (G.bidirectedArc.symm a)

lemma Graph.packingSupport_word (G : Graph) (r : V G) (y : Fin (G.m+G.m) → ℚ) :
    G.arcsWord (G.packingSupport y) = setWord ((G.packingNetwork r).capMask y) := by
  rw [G.arcsWord_arcMask]
  congr 1
  ext i
  simp [Graph.packingSupport,RootedPurchaseNetwork.capMask,Graph.packingNetwork,Graph.bidirectedPurchase]
  exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,h⟩, fun h => (mem_filter.mp h).2⟩

lemma Graph.packingSupport_cut (G : Graph) (r : V G) (y : Fin (G.m+G.m) → ℚ)
    (hy : ∀ e, y e = 0 ∨ y e = 1) (hf : (G.packingNetwork r).cutSystem.scaledFeasible 1 y) :
    ∀ U : Shore G, U.Nonempty → r ∉ U → 2 ≤ (enteringArcs G (G.packingSupport y) U).card := by
  let N := G.packingNetwork r
  let T := G.packingSupport y
  intro U hU hr
  have h := Flow.RootedCuts.scaledFeasible_cut hf hU hr
  change (2:ℚ)*1 ≤ directedCutValue N.tail N.head y U at h
  rw [mul_one] at h
  have hCut : directedCutValue N.tail N.head y U =
      directedCutValue (fun a => (G.arcEnds a).1) (fun a => (G.arcEnds a).2)
        (fun a => y (G.bidirectedArc.symm a)) U := by
    unfold directedCutValue
    exact Fintype.sum_equiv G.bidirectedArc _ _ (fun i => by
      simp only [Equiv.symm_apply_apply]
      rfl)
  have hInc : (fun a : Arc G => y (G.bidirectedArc.symm a)) = fun a => if a ∈ T then 1 else 0 := by
    funext a
    rcases hy (G.bidirectedArc.symm a) with h0 | h1
    · simp [T,Graph.packingSupport,h0]
    · simp [T,Graph.packingSupport,h1]
  rw [hCut,hInc,directedCutValue_incidence G T U] at h
  exact_mod_cast h

private def packingShared (G : Graph) (r : V G) : Word :=
  frameWord (graphWord G) (natWord r.val)

private noncomputable def renderPackingItem : Machine :=
  let mask := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let a := args.compose Machine.readRatWord
  let shared := args.compose Machine.dropRatWord
  let graph := shared.compose Machine.keepFrameContext
  let root := shared.compose Machine.takeFramePayload
  let pair := (graph.pairOutput (root.pairOutput mask)).compose Machine.rootedTreePair
  pair.concatOutput a

private lemma runs_renderPackingItem (G : Graph) (r : V G) (item : (G.packingNetwork r).PeelItem) (P : Pair G)
    (hPair : Machine.rootedTreePair.runs (frameWord (graphWord G)
      (frameWord (natWord r.val) (G.arcsWord (G.packingSupport item.1)))) (G.pairWord P)) :
    renderPackingItem.runs ((G.packingNetwork r).peelItemWord item ++ packingShared G r) (G.pairWord P ++ ratWord item.2) := by
  let mask := setWord ((G.packingNetwork r).capMask item.1)
  let shared := packingShared G r
  let a := ratWord item.2
  let w := (G.packingNetwork r).peelItemWord item ++ shared
  have hw : w = frameWord mask (a ++ shared) := by
    simp only [w,RootedPurchaseNetwork.peelItemWord,frameWord,List.append_assoc,List.cons_append,mask,a]
  have hm := Machine.runs_keepFrameContext mask (a ++ shared)
  have ha := Machine.runs_takeFramePayload mask (a ++ shared)
  rw [← hw] at hm ha
  have hMask : Machine.keepFrameContext.runs w (G.arcsWord (G.packingSupport item.1)) := by
    exact (G.packingSupport_word r item.1).symm ▸ hm
  have hValue := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_readRatWord item.2 shared)
  have hs := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_dropRatWord item.2 shared)
  have hg := Machine.runs_compose _ _ _ _ _ hs (Machine.runs_keepFrameContext (graphWord G) (natWord r.val))
  have hr := Machine.runs_compose _ _ _ _ _ hs (Machine.runs_takeFramePayload (graphWord G) (natWord r.val))
  have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hg
    (Machine.runs_pairOutput _ _ w _ _ hr hMask)) hPair
  exact Machine.runs_concatOutput _ _ w _ _ h hValue

@[expose] def packingOutput (G : Graph) (w : Mix (Pair G)) (framed : Bool) : Word :=
  if framed then wordBatch (w.map fun a => G.pairWord a.1 ++ ratWord a.2) else mixWord G.pairWord w

noncomputable def Machine.renderPacking : Machine :=
  (Machine.takeFramePayload.compose Machine.batchLength).concatOutput (Machine.shareBatch.compose (Machine.batch renderPackingItem))

noncomputable def Machine.renderPackingRecords : Machine :=
  Machine.shareBatch.compose (Machine.batch (renderPackingItem.compose Machine.frameEntry))

theorem Machine.runs_renderPacking (G : Graph) (r : V G) (xs : List (G.packingNetwork r).PeelItem)
    (P : (Fin (G.m+G.m) → ℚ) → Pair G)
    (hP : ∀ a ∈ xs, Machine.rootedTreePair.runs (frameWord (graphWord G)
      (frameWord (natWord r.val) (G.arcsWord (G.packingSupport a.1)))) (G.pairWord (P a.1))) :
    Machine.renderPacking.runs (frameWord (frameWord (graphWord G) (natWord r.val))
      (wordBatch (xs.map (G.packingNetwork r).peelItemWord))) (mixWord G.pairWord (xs.map (fun a => (P a.1,a.2)))) := by
  let N := G.packingNetwork r
  let shared := packingShared G r
  let words := xs.map N.peelItemWord
  let table := wordBatch words
  let input := frameWord shared table
  have hn := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload shared table) (Machine.runs_batchLength words)
  have hShare := Machine.runs_shareBatch shared words
  have he : sharedBatchWord shared words = wordBatch (xs.map fun a => N.peelItemWord a ++ shared) := by
    simp only [sharedBatchWord,words,List.map_map,Function.comp_def]
  rw [he] at hShare
  have hB := Machine.runs_batch_map renderPackingItem xs (fun a => N.peelItemWord a ++ shared)
    (fun a => G.pairWord (P a.1) ++ ratWord a.2) (fun a ha => runs_renderPackingItem G r a (P a.1) (hP a ha))
  have h := Machine.runs_concatOutput _ _ input _ _ hn (Machine.runs_compose _ _ _ _ _ hShare hB)
  simpa only [Machine.renderPacking,packingShared,shared,input,table,words,N,List.length_map,mixWord,listWord,List.flatMap_map,
    Function.comp_def] using h

theorem Machine.runs_renderPackingRecords (G : Graph) (r : V G) (xs : List (G.packingNetwork r).PeelItem)
    (P : (Fin (G.m+G.m) → ℚ) → Pair G)
    (hP : ∀ a ∈ xs, Machine.rootedTreePair.runs (frameWord (graphWord G)
      (frameWord (natWord r.val) (G.arcsWord (G.packingSupport a.1)))) (G.pairWord (P a.1))) :
    Machine.renderPackingRecords.runs (frameWord (frameWord (graphWord G) (natWord r.val))
      (wordBatch (xs.map (G.packingNetwork r).peelItemWord))) (packingOutput G (xs.map (fun a => (P a.1,a.2))) true) := by
  let N := G.packingNetwork r
  let shared := packingShared G r
  let words := xs.map N.peelItemWord
  let encode (a : N.PeelItem) := G.pairWord (P a.1) ++ ratWord a.2
  have hShare := Machine.runs_shareBatch shared words
  have he : sharedBatchWord shared words = wordBatch (xs.map fun a => N.peelItemWord a ++ shared) := by
    simp only [sharedBatchWord,words,List.map_map,Function.comp_def]
  rw [he] at hShare
  have hB := Machine.runs_batch_map (renderPackingItem.compose Machine.frameEntry) xs (fun a => N.peelItemWord a ++ shared)
    (batchEntryWord ∘ encode) (fun a ha => Machine.runs_compose _ _ _ _ _
      (runs_renderPackingItem G r a (P a.1) (hP a ha)) (by
        simpa only [encode,Function.comp_apply,batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry (encode a)))
  simpa only [Machine.renderPackingRecords,packingShared,shared,words,N,packingOutput,ite_true,wordBatch,
    List.flatMap_map,Function.comp_def,encode] using Machine.runs_compose _ _ _ _ _ hShare hB

end BoundedWeights
