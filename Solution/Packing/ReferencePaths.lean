module

public import Solution.Packing.ReferenceInput
public import Solution.ThinSets.CoverEncoding
import Solution.Graph.ArcEncoding
import Solution.Graph.PathEncoding
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.GraphPrefix
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.MaskOperations
import Solution.Machines.MaskSelection
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Compute the entering segments used by the initial reference cover. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph

@[expose] def referenceArc {G : Graph} (i : Fin (arcOrder G).length) : Arc G := (arcOrder G).get i

@[expose] def referenceSegment (G : Graph) (r : V G) (D : Pair G) (T : Edges G)
    (i : Fin (arcOrder G).length) : Edges G := by
  classical
  let a := referenceArc i
  exact if a ∈ D.1 ∪ D.2 ∧ a.1 ∉ T then G.path T r (G.arcEnds a).2 \ G.path T r (G.arcEnds a).1 else ∅

private noncomputable def referenceRootPaths : Machine :=
  (Machine.graphPrefix.pairOutput (Machine.readReferenceRoot.pairOutput Machine.readReferenceTree)).compose Machine.rootPathMasks

private lemma runs_referenceRootPaths (G : Graph) (r : V G) (D : Pair G) (Q : Edges G)
    (hT : G.tree (G.free ∪ Q)) :
    referenceRootPaths.runs (referenceInput G r D Q)
      (wordBatch (List.ofFn fun v : V G => setWord (G.path (G.free ∪ Q) r v))) := by
  have hGraph : Machine.graphPrefix.runs (referenceInput G r D Q) (graphWord G) := by
    simpa only [referenceInput,List.append_assoc] using
      Machine.runs_graphPrefix G (natWord r.val ++ (G.pairWord D ++ setWord Q))
  have hm := Machine.runs_pairOutput _ _ _ _ _ hGraph
    (Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_readReferenceRoot G r D Q) (Machine.runs_readReferenceTree G r D Q))
  exact Machine.runs_compose _ _ _ _ _ hm (Machine.runs_rootPathMasks G hT r)

private noncomputable def referencePathContext : Machine := Machine.takeUnaryPrefix.pairOutput referenceRootPaths

private lemma runs_referencePathContext (G : Graph) (r : V G) (D : Pair G) (Q : Edges G)
    (hT : G.tree (G.free ∪ Q)) :
    referencePathContext.runs (referenceInput G r D Q) (coverPathContext G (G.free ∪ Q) r) := by
  have hn : Machine.takeUnaryPrefix.runs (referenceInput G r D Q) (List.replicate G.n true) := by
    simp only [referenceInput,graphWord,List.append_assoc,List.singleton_append]
    exact Machine.runs_takeUnaryPrefix G.n _
  exact Machine.runs_pairOutput _ _ _ _ _ hn (runs_referenceRootPaths G r D Q hT)

@[expose] def arcPoolWord (G : Graph) (D : Pair G) (T : Edges G) : Word :=
  (arcOrder G).map fun a => decide (a ∈ D.1 ∪ D.2 ∧ a.1 ∉ T)

private noncomputable def readSegment : Machine :=
  let dataWord := Machine.takeFramePayload
  let index := Machine.keepFrameContext
  let table := dataWord.compose Machine.keepFrameContext
  let rest := dataWord.compose Machine.takeFramePayload
  let flags := rest.compose Machine.keepFrameContext
  let treeData := rest.compose Machine.takeFramePayload
  let paths := treeData.compose Machine.keepFrameContext
  let tree := treeData.compose Machine.takeFramePayload
  let zero := tree.compose (Machine.mapWord (fun _ => [false]) [])
  let active := (index.pairOutput flags).compose Machine.bitAt
  let positions := (index.pairOutput table).compose Machine.batchAt
  let tailMask := ((positions.compose Machine.keepFrameContext).pairOutput paths).compose Machine.batchAt
  let headMask := ((positions.compose Machine.takeFramePayload).pairOutput paths).compose Machine.batchAt
  let diff := (headMask.pairOutput tailMask).compose (Machine.zipMasks (fun x y => x && !y))
  (Machine.selectMaskQuery active diff zero).compose Machine.frameEntry

private def referenceData (G : Graph) (r : V G) (D : Pair G) (T : Edges G) : Word :=
  frameWord (wordBatch ((arcOrder G).map (endpointFrame G)))
    (frameWord (arcPoolWord G D T) (frameWord (wordBatch (List.ofFn fun v : V G => setWord (G.path T r v))) (setWord T)))

private lemma runs_readSegment (G : Graph) (r : V G) (D : Pair G) (T : Edges G) (i : Fin (arcOrder G).length) :
    readSegment.runs (frameWord (List.replicate i.val true) (referenceData G r D T))
      (batchEntryWord (setWord (referenceSegment G r D T i))) := by
  classical
  let arc := referenceArc i
  let table := wordBatch ((arcOrder G).map (endpointFrame G))
  let flags := arcPoolWord G D T
  let paths := wordBatch (List.ofFn fun v : V G => setWord (G.path T r v))
  let tree := setWord T
  let treeData := frameWord paths tree
  let rest := frameWord flags treeData
  let dataWord := referenceData G r D T
  let index := List.replicate i.val true
  let word := frameWord index dataWord
  have hd := Machine.runs_takeFramePayload index dataWord
  have hi := Machine.runs_keepFrameContext index dataWord
  have ht := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext table rest)
  have hr := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload table rest)
  have hf := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_keepFrameContext flags treeData)
  have hs := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_takeFramePayload flags treeData)
  have hp := Machine.runs_compose _ _ _ _ _ hs (Machine.runs_keepFrameContext paths tree)
  have hT := Machine.runs_compose _ _ _ _ _ hs (Machine.runs_takeFramePayload paths tree)
  have hZero := Machine.runs_mapWord (fun _ => [false]) [] tree
  have hEmpty : tree.flatMap (fun _ => [false]) ++ [] = setWord (∅ : Edges G) := by
    simp [tree,← List.map_eq_flatMap,setWord,List.map_ofFn,Function.comp_def]
  rw [hEmpty] at hZero
  have ha := Machine.runs_bitAt flags i.val (by simp [flags,arcPoolWord])
  have ha' : Machine.bitAt.runs (frameWord index flags) [decide (arc ∈ D.1 ∪ D.2 ∧ arc.1 ∉ T)] := by
    simpa only [index,flags,arcPoolWord,List.getElem_map,referenceArc,arc,List.get_eq_getElem] using ha
  have hActive := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ word _ _ hi hf) ha'
  have he := Machine.runs_batchAt ((arcOrder G).map (endpointFrame G)) i.val (by simp)
  simp only [List.getElem_map] at he
  have hEnd := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ word _ _ hi ht) he
  let u := (G.arcEnds arc).1
  let v := (G.arcEnds arc).2
  have hLow := Machine.runs_compose _ _ _ _ _ hEnd
    (Machine.runs_keepFrameContext (List.replicate u.val true) (List.replicate v.val true))
  have hHigh := Machine.runs_compose _ _ _ _ _ hEnd
    (Machine.runs_takeFramePayload (List.replicate u.val true) (List.replicate v.val true))
  have hL := Machine.runs_batchAt (List.ofFn fun z : V G => setWord (G.path T r z)) u.val (by simp)
  have hR := Machine.runs_batchAt (List.ofFn fun z : V G => setWord (G.path T r z)) v.val (by simp)
  simp only [List.getElem_ofFn,Fin.eta] at hL hR
  have hTail := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ word _ _ hLow hp) hL
  have hHead := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ word _ _ hHigh hp) hR
  have hZip := Machine.runs_zipMasks (fun x y => x && !y) (setWord (G.path T r v)) (setWord (G.path T r u)) (by simp [setWord])
  rw [zipMasks_setWord _ _ _ (G.path T r v \ G.path T r u) (fun e => by simp [mem_sdiff,Bool.decide_and])] at hZip
  have hDiff := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ word _ _ hHead hTail) hZip
  have hChoose := Machine.runs_selectMaskQuery _ _ _ hActive hDiff
    (Machine.runs_compose _ _ _ _ _ hT hZero) (by simp [setWord])
  have hh : (if decide (arc ∈ D.1 ∪ D.2 ∧ arc.1 ∉ T) then setWord (G.path T r v \ G.path T r u)
      else setWord (∅ : Edges G)) = setWord (referenceSegment G r D T i) := by
    change (if decide (arc ∈ D.1 ∪ D.2 ∧ arc.1 ∉ T) then setWord (G.path T r v \ G.path T r u)
      else setWord (∅ : Edges G)) = setWord (if arc ∈ D.1 ∪ D.2 ∧ arc.1 ∉ T then
        G.path T r v \ G.path T r u else ∅)
    by_cases h : arc ∈ D.1 ∪ D.2 ∧ arc.1 ∉ T
    · simp only [decide_eq_true h,ite_true,ite_eq_left h]
    · simp only [decide_eq_false h,Bool.false_eq_true,ite_false,ite_eq_right h]
  rw [hh] at hChoose
  have hframe := Machine.runs_frameEntry (setWord (referenceSegment G r D T i))
  simpa only [readSegment,word,index,dataWord,frameWord,batchEntryWord,List.append_nil] using
    Machine.runs_compose _ _ _ _ _ hChoose hframe

private noncomputable def readReferenceData : Machine :=
  Machine.arcEndpointTable.pairOutput
    (Machine.readReferenceArcBank.pairOutput (referenceRootPaths.pairOutput Machine.readReferenceTree))

private lemma runs_readReferenceData (G : Graph) (r : V G) (D : Pair G) (Q : Edges G)
    (hT : G.tree (G.free ∪ Q)) :
    readReferenceData.runs (referenceInput G r D Q) (referenceData G r D (G.free ∪ Q)) := by
  have hArc : Machine.arcEndpointTable.runs (referenceInput G r D Q) (wordBatch ((arcOrder G).map (endpointFrame G))) := by
    simpa only [referenceInput,List.append_assoc] using
      Machine.runs_arcEndpointTable G (natWord r.val ++ (G.pairWord D ++ setWord Q))
  exact Machine.runs_pairOutput _ _ _ _ _ hArc
    (Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_readReferenceArcBank G r D Q)
      (Machine.runs_pairOutput _ _ _ _ _ (runs_referenceRootPaths G r D Q hT) (Machine.runs_readReferenceTree G r D Q)))

private noncomputable def readReferenceWidth : Machine :=
  Machine.edgeCount.compose (Machine.mapWord (fun _ => [true,true]) [])

private lemma runs_readReferenceWidth (G : Graph) (suffix : Word) :
    readReferenceWidth.runs (graphWord G ++ suffix) (List.replicate (arcOrder G).length true) := by
  have hn := Machine.runs_edgeCount G suffix
  have h := Machine.runs_mapWord (fun _ => [true,true]) [] (List.replicate G.m true)
  have hf (m : ℕ) : (List.replicate m true).flatMap (fun _ : Bool => [true,true]) = List.replicate (m+m) true := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show m+1+(m+1) = m+m+1+1 by omega]
      simp only [List.replicate_succ,List.flatMap_cons,List.cons_append,List.nil_append,ih]
  rw [hf,List.append_nil,← arcOrder_length] at h
  exact Machine.runs_compose _ _ _ _ _ hn h

private noncomputable def readReferenceTable : Machine :=
  readReferenceWidth.pairOutput
    ((readReferenceWidth.pairOutput readReferenceData).compose (Machine.indexedBatch readSegment))

private lemma runs_readReferenceTable (G : Graph) (r : V G) (D : Pair G) (Q : Edges G)
    (hT : G.tree (G.free ∪ Q)) :
    readReferenceTable.runs (referenceInput G r D Q) (coverMaskTable (referenceSegment G r D (G.free ∪ Q))) := by
  have hn : readReferenceWidth.runs (referenceInput G r D Q) (List.replicate (arcOrder G).length true) := by
    simpa only [referenceInput,List.append_assoc] using
      runs_readReferenceWidth G (natWord r.val ++ (G.pairWord D ++ setWord Q))
  have hp := Machine.runs_pairOutput _ _ _ _ _ hn (runs_readReferenceData G r D Q hT)
  have h := Machine.runs_indexedBatch readSegment (arcOrder G).length (referenceData G r D (G.free ∪ Q))
    (fun i => batchEntryWord (setWord (referenceSegment G r D (G.free ∪ Q) i)))
    (fun i => runs_readSegment G r D (G.free ∪ Q) i)
  have ho : (List.ofFn fun i => batchEntryWord (setWord (referenceSegment G r D (G.free ∪ Q) i))).flatten =
      wordBatch (List.ofFn fun i => setWord (referenceSegment G r D (G.free ∪ Q) i)) := by
    simp only [wordBatch,List.flatMap_def,List.map_ofFn,Function.comp_def]
  rw [ho] at h
  exact Machine.runs_pairOutput _ _ _ _ _ hn (Machine.runs_compose _ _ _ _ _ hp h)

noncomputable def Machine.initialCoverState : Machine := referencePathContext.pairOutput readReferenceTable

theorem Machine.runs_initialCoverState (G : Graph) (r : V G) (D : Pair G) (Q : Edges G)
    (hT : G.tree (G.free ∪ Q)) :
    Machine.initialCoverState.runs (referenceInput G r D Q)
      (coverMemory (G.free ∪ Q) r (referenceSegment G r D (G.free ∪ Q))) :=
  Machine.runs_pairOutput _ _ _ _ _ (runs_referencePathContext G r D Q hT) (runs_readReferenceTable G r D Q hT)

end BoundedWeights
