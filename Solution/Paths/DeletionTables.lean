module

public import Solution.Paths.InducedMask
public import Solution.Graph.ComponentEncoding
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.IndexedBatches
import Solution.Machines.MaskOperations
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Compute physical connectivity tables with each path component removed in turn. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph

@[expose] def shoreConnectivityTable (G : Graph) (A : Edges G) (S : Shore G) : Word :=
  frameWord (setWord S) (wordBatch (List.ofFn fun u : V G => setWord (G.component (G.induceEdges A S) u)))

@[expose] def deletionTableInput (G : Graph) (P X : Edges G) (S : Shore G) : Word :=
  frameWord (graphWord G) (frameWord (setWord P) (frameWord (setWord X) (setWord S)))

private noncomputable def markPathComponents : Machine :=
  let graph := Machine.keepFrameContext
  let P := Machine.takeFramePayload.compose Machine.keepFrameContext
  (graph.concatOutput P).compose Machine.markedComponentMasks

private noncomputable def selectedEdges : Machine :=
  let payload := Machine.takeFramePayload
  let P := payload.compose Machine.keepFrameContext
  let X := (payload.compose payload).compose Machine.keepFrameContext
  (P.pairOutput X).compose (Machine.zipMasks (· || ·))

private lemma runs_selectedEdges (G : Graph) (P X : Edges G) (S : Shore G) :
    selectedEdges.runs (deletionTableInput G P X S) (setWord (P ∪ X)) := by
  let more := frameWord (setWord X) (setWord S)
  let args := frameWord (setWord P) more
  have ha := Machine.runs_takeFramePayload (graphWord G) args
  have hp := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext (setWord P) more)
  have hTail := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload (setWord P) more)
  have hx := Machine.runs_compose _ _ _ _ _ hTail (Machine.runs_keepFrameContext (setWord X) (setWord S))
  have h := Machine.runs_zipMasks (· || ·) (setWord P) (setWord X) (by simp [setWord])
  rw [zipMasks_setWord _ P X (P ∪ X) (fun e => by simp [mem_union,Bool.decide_or])] at h
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hp hx) h

private noncomputable def startDeletion : Machine :=
  let graph := Machine.keepFrameContext
  let v := ((Machine.takeFramePayload.compose Machine.takeFramePayload).compose Machine.takeFramePayload)
  graph.pairOutput (selectedEdges.pairOutput (v.pairOutput markPathComponents))

private def deletionWord (G : Graph) (P X : Edges G) (S : Shore G) : Word :=
  frameWord (graphWord G) (frameWord (setWord (P ∪ X))
    (frameWord (setWord S) (wordBatch (List.ofFn fun d : V G => setWord (G.component P d)))))

private lemma runs_startDeletion (G : Graph) (P X : Edges G) (S : Shore G) :
    startDeletion.runs (deletionTableInput G P X S) (deletionWord G P X S) := by
  let more := frameWord (setWord X) (setWord S)
  let args := frameWord (setWord P) more
  let input := deletionTableInput G P X S
  have hg := Machine.runs_keepFrameContext (graphWord G) args
  have ha := Machine.runs_takeFramePayload (graphWord G) args
  have hp := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext (setWord P) more)
  have hx := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload (setWord P) more)
  have hs := Machine.runs_compose _ _ _ _ _ hx (Machine.runs_takeFramePayload (setWord X) (setWord S))
  have hc := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ input _ _ hg hp)
    (Machine.runs_markedComponentMasks G P)
  exact Machine.runs_pairOutput _ _ input _ _ hg
    (Machine.runs_pairOutput _ _ input _ _ (runs_selectedEdges G P X S) (Machine.runs_pairOutput _ _ input _ _ hs hc))

private noncomputable def shoreTable : Machine :=
  let graph := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let shore := args.compose Machine.takeFramePayload
  let induced := Machine.induceEdgeMask
  let comps := (graph.concatOutput induced).compose Machine.markedComponentMasks
  shore.pairOutput comps

private lemma runs_shoreTable (G : Graph) (A : Edges G) (S : Shore G) :
    shoreTable.runs (frameWord (graphWord G) (frameWord (setWord A) (setWord S)))
      (shoreConnectivityTable G A S) := by
  let masks := frameWord (setWord A) (setWord S)
  let input := frameWord (graphWord G) masks
  have hS := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (graphWord G) masks)
    (Machine.runs_takeFramePayload (setWord A) (setWord S))
  have hM := Machine.runs_induceEdgeMask G A S
  have hC := Machine.runs_compose _ _ _ _ _
    (Machine.runs_concatOutput _ _ input _ _ (Machine.runs_keepFrameContext (graphWord G) masks) hM)
    (Machine.runs_markedComponentMasks G _)
  exact Machine.runs_pairOutput _ _ input _ _ hS hC

private noncomputable def readDeletionTable : Machine :=
  let index := Machine.keepFrameContext
  let dataWord := Machine.takeFramePayload
  let graph := dataWord.compose Machine.keepFrameContext
  let args := dataWord.compose Machine.takeFramePayload
  let edges := args.compose Machine.keepFrameContext
  let subjects := args.compose Machine.takeFramePayload
  let shore := subjects.compose Machine.keepFrameContext
  let table := subjects.compose Machine.takeFramePayload
  let excluded := (index.pairOutput table).compose Machine.batchAt
  let retained := (shore.pairOutput excluded).compose (Machine.zipMasks (fun x y => x && !y))
  ((graph.pairOutput (edges.pairOutput retained)).compose shoreTable).compose Machine.frameEntry

private lemma runs_readDeletionTable (G : Graph) (P X : Edges G) (S : Shore G) (d : V G) :
    readDeletionTable.runs (frameWord (List.replicate d.val true) (deletionWord G P X S))
      (batchEntryWord (shoreConnectivityTable G (P ∪ X) (S \ G.component P d))) := by
  let graph := graphWord G
  let edges := setWord (P ∪ X)
  let shore := setWord S
  let table := wordBatch (List.ofFn fun u : V G => setWord (G.component P u))
  let subjects := frameWord shore table
  let args := frameWord edges subjects
  let dataWord := deletionWord G P X S
  let index := List.replicate d.val true
  let input := frameWord index dataWord
  have hi := Machine.runs_keepFrameContext index dataWord
  have hd := Machine.runs_takeFramePayload index dataWord
  have hg := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext graph args)
  have ha := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload graph args)
  have he := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext edges subjects)
  have hsub := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload edges subjects)
  have hs := Machine.runs_compose _ _ _ _ _ hsub (Machine.runs_keepFrameContext shore table)
  have ht := Machine.runs_compose _ _ _ _ _ hsub (Machine.runs_takeFramePayload shore table)
  have hGet := Machine.runs_batchAt (List.ofFn fun u : V G => setWord (G.component P u)) d.val (by simp)
  simp only [List.getElem_ofFn,Fin.eta] at hGet
  have hOmit := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi ht) hGet
  have hDiff := Machine.runs_zipMasks (fun x y => x && !y) shore (setWord (G.component P d)) (by simp [shore,setWord])
  rw [zipMasks_setWord _ S (G.component P d) (S \ G.component P d) (fun v => by simp [mem_sdiff,Bool.decide_and])] at hDiff
  have hKeep := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hs hOmit) hDiff
  have hPrep := Machine.runs_pairOutput _ _ input _ _ hg (Machine.runs_pairOutput _ _ input _ _ he hKeep)
  let out := shoreConnectivityTable G (P ∪ X) (S \ G.component P d)
  have hEntry : Machine.frameEntry.runs out (batchEntryWord out) := by
    simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry out
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ hPrep (runs_shoreTable G _ _)) hEntry

/-- Compute connectivity inside the given shore and inside it after each component deletion. -/
noncomputable def Machine.deletionTables : Machine :=
  let count := Machine.keepFrameContext.compose Machine.takeUnaryPrefix
  let graph := Machine.keepFrameContext
  let shore := (Machine.takeFramePayload.compose Machine.takeFramePayload).compose Machine.takeFramePayload
  let full := (graph.pairOutput (selectedEdges.pairOutput shore)).compose shoreTable
  let all := (count.pairOutput startDeletion).compose (Machine.indexedBatch readDeletionTable)
  full.pairOutput all

theorem Machine.runs_deletionTables (G : Graph) (P X : Edges G) (S : Shore G) :
    Machine.deletionTables.runs (deletionTableInput G P X S)
      (frameWord (shoreConnectivityTable G (P ∪ X) S)
        (wordBatch (List.ofFn fun d : V G => shoreConnectivityTable G (P ∪ X) (S \ G.component P d)))) := by
  let tail := frameWord (setWord X) (setWord S)
  let args := frameWord (setWord P) tail
  let input := deletionTableInput G P X S
  have hg := Machine.runs_keepFrameContext (graphWord G) args
  have ha := Machine.runs_takeFramePayload (graphWord G) args
  have hx := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload (setWord P) tail)
  have hs := Machine.runs_compose _ _ _ _ _ hx (Machine.runs_takeFramePayload (setWord X) (setWord S))
  have hFull := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hg
    (Machine.runs_pairOutput _ _ input _ _ (runs_selectedEdges G P X S) hs)) (runs_shoreTable G _ _)
  have hn : Machine.takeUnaryPrefix.runs (graphWord G) (List.replicate G.n true) := by
    simp only [graphWord,List.append_assoc,List.singleton_append]
    exact Machine.runs_takeUnaryPrefix G.n _
  have hCount := Machine.runs_compose _ _ _ _ _ hg hn
  have hi := Machine.runs_pairOutput _ _ input _ _ hCount (runs_startDeletion G P X S)
  have h := Machine.runs_indexedBatch readDeletionTable G.n _ _ (runs_readDeletionTable G P X S)
  have hFlat : (List.ofFn fun i : V G => batchEntryWord (shoreConnectivityTable G (P ∪ X) (S \ G.component P i))).flatten =
      wordBatch (List.ofFn fun i : V G => shoreConnectivityTable G (P ∪ X) (S \ G.component P i)) := by
    simp only [wordBatch,List.flatMap_def,List.map_ofFn,Function.comp_def]
  rw [hFlat] at h
  exact Machine.runs_pairOutput _ _ input _ _ hFull (Machine.runs_compose _ _ _ _ _ hi h)

end BoundedWeights
