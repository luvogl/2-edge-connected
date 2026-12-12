module

public import Model
public import Solution.Graph.ArcEncoding
import Solution.Graph.Connectivity
import Solution.Graph.FreeEncoding
import Solution.Machines.BinaryFields
import Solution.Machines.BoundedIndices
import Solution.Machines.Composition
import Solution.Machines.CountedWords
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.GraphPrefix
import Solution.Machines.GraphRows
import Solution.Machines.MaskOperations
import Solution.Machines.SharedBatches
import Solution.Machines.WordTransforms

/-! Read the root, the selected tree, and the eligible arcs of a packed pair. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph

@[expose] def referenceInput (G : Graph) (r : V G) (D : Pair G) (Q : Edges G) : Word :=
  graphWord G ++ natWord r.val ++ G.pairWord D ++ setWord Q

lemma arcsWord_eq_map (G : Graph) (A : Arcs G) :
    G.arcsWord A = (arcOrder G).map (fun arc => decide (arc ∈ A)) := by
  simp only [Graph.arcsWord,arcOrder,setWord,List.map_append,List.map_ofFn,Function.comp_def,mem_filter,mem_univ,true_and]

private lemma arcsWord_length (G : Graph) (A : Arcs G) : (G.arcsWord A).length = G.m + G.m := by
  rw [arcsWord_eq_map,List.length_map,arcOrder_length]

private noncomputable def readReferenceArgs : Machine :=
  Machine.edgeCount.pairOutput (Machine.dropGraph.compose Machine.dropNatWord)

private lemma runs_readReferenceArgs (G : Graph) (r : V G) (D : Pair G) (Q : Edges G) :
    readReferenceArgs.runs (referenceInput G r D Q)
      (frameWord (List.replicate G.m true) (G.arcsWord D.1 ++ (G.arcsWord D.2 ++ setWord Q))) := by
  let tail := G.arcsWord D.1 ++ (G.arcsWord D.2 ++ setWord Q)
  have h₁ := Machine.runs_dropGraph G (natWord r.val ++ tail)
  have h₂ := Machine.runs_dropNatWord r.val tail
  have hn := Machine.runs_edgeCount G (natWord r.val ++ tail)
  simpa only [referenceInput,tail,List.append_assoc,pairWord,readReferenceArgs] using
    Machine.runs_pairOutput _ _ _ _ _ hn (Machine.runs_compose _ _ _ _ _ h₁ h₂)

private noncomputable def arcWidth : Machine :=
  Machine.keepFrameContext.compose (Machine.mapWord (fun _ => [true,true]) [])

private lemma runs_arcWidth (m : ℕ) (w : Word) :
    arcWidth.runs (frameWord (List.replicate m true) w) (List.replicate (m+m) true) := by
  have hf (m : ℕ) : (List.replicate m true).flatMap (fun _ : Bool => [true,true]) = List.replicate (m+m) true := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show m+1+(m+1) = m+m+1+1 by omega]
      simp only [List.replicate_succ,List.flatMap_cons,List.cons_append,List.nil_append,ih]
  have h := Machine.runs_mapWord (fun _ : Bool => [true,true]) [] (List.replicate m true)
  rw [List.append_nil,hf] at h
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext (List.replicate m true) w) h

private noncomputable def firstArcMask : Machine :=
  (arcWidth.pairOutput Machine.takeFramePayload).compose Machine.takeCountedPrefix

private noncomputable def remainingArgs : Machine :=
  (arcWidth.pairOutput Machine.takeFramePayload).compose Machine.dropCountedPrefix

private noncomputable def secondArcMask : Machine :=
  (arcWidth.pairOutput remainingArgs).compose Machine.takeCountedPrefix

private noncomputable def treeMaskArg : Machine :=
  (arcWidth.pairOutput remainingArgs).compose Machine.dropCountedPrefix

private lemma runs_arc_args (G : Graph) (D : Pair G) (Q : Edges G) :
    let input := frameWord (List.replicate G.m true) (G.arcsWord D.1 ++ (G.arcsWord D.2 ++ setWord Q))
    firstArcMask.runs input (G.arcsWord D.1) ∧ secondArcMask.runs input (G.arcsWord D.2) ∧ treeMaskArg.runs input (setWord Q) := by
  let a := G.arcsWord D.1
  let b := G.arcsWord D.2
  let q := setWord Q
  let width := List.replicate G.m true
  let input := frameWord width (a ++ (b ++ q))
  have h₁ := Machine.runs_pairOutput _ _ input _ _ (runs_arcWidth G.m (a ++ (b ++ q)))
    (Machine.runs_takeFramePayload width (a ++ (b ++ q)))
  have hFront := Machine.runs_takeCountedPrefix a (b ++ q)
  have hDrop := Machine.runs_dropCountedPrefix a (b ++ q)
  rw [arcsWord_length] at hFront hDrop
  have hrest := Machine.runs_compose _ _ _ _ _ h₁ hDrop
  have h₂ := Machine.runs_pairOutput _ _ input _ _ (runs_arcWidth G.m (a ++ (b ++ q))) hrest
  have hb := Machine.runs_takeCountedPrefix b q
  have hq := Machine.runs_dropCountedPrefix b q
  rw [arcsWord_length] at hb hq
  exact ⟨Machine.runs_compose _ _ _ _ _ h₁ hFront,Machine.runs_compose _ _ _ _ _ h₂ hb,
    Machine.runs_compose _ _ _ _ _ h₂ hq⟩

noncomputable def Machine.readReferenceRoot : Machine :=
  (Machine.dropGraph.concatOutput Machine.graphPrefix).compose (boundedBinaryIndexMachine.compose Machine.takeUnaryPrefix)

theorem Machine.runs_readReferenceRoot (G : Graph) (r : V G) (D : Pair G) (Q : Edges G) :
    Machine.readReferenceRoot.runs (referenceInput G r D Q) (List.replicate r.val true) := by
  let suffix := G.pairWord D ++ setWord Q
  let padding := suffix ++ graphWord G
  have h : G.n ≤ (graphWord G).length := by simp [graphWord]
  have hlen : r.val ≤ padding.length := r.isLt.le.trans (h.trans (by simp [padding]))
  have h₀ := Machine.runs_concatOutput _ _ _ _ _
    (Machine.runs_dropGraph G (natWord r.val ++ suffix)) (Machine.runs_graphPrefix G (natWord r.val ++ suffix))
  have h₁ := Machine.runs_boundedBinaryIndex r.val padding hlen
  have h₂ := Machine.runs_takeUnaryPrefix r.val padding
  have h₀' : _ := h₀
  rw [List.append_assoc] at h₀'
  have hin : unaryIndexWord r.val ++ padding = List.replicate r.val true ++ false :: padding := by
    simp only [unaryIndexWord,List.append_assoc,List.singleton_append]
  rw [← hin] at h₂
  simpa only [Machine.readReferenceRoot,referenceInput,suffix,List.append_assoc] using
    Machine.runs_compose _ _ _ _ _ h₀' (Machine.runs_compose _ _ _ _ _ h₁ h₂)

noncomputable def Machine.readReferenceTree : Machine :=
  (Machine.graphFreeMask.pairOutput (readReferenceArgs.compose treeMaskArg)).compose (Machine.zipMasks (· || ·))

theorem Machine.runs_readReferenceTree (G : Graph) (r : V G) (D : Pair G) (Q : Edges G) :
    Machine.readReferenceTree.runs (referenceInput G r D Q) (setWord (G.free ∪ Q)) := by
  have hf := Machine.runs_graphFreeMask G (natWord r.val ++ (G.pairWord D ++ setWord Q))
  have hf' : Machine.graphFreeMask.runs (referenceInput G r D Q) (setWord G.free) := by
    simpa only [referenceInput,List.append_assoc] using hf
  have hQ := Machine.runs_compose _ _ _ _ _ (runs_readReferenceArgs G r D Q) (runs_arc_args G D Q).2.2
  have h := Machine.runs_zipMasks (· || ·) (setWord G.free) (setWord Q) (by simp [setWord])
  rw [zipMasks_setWord _ G.free Q (G.free ∪ Q) (fun e => by simp [mem_union,Bool.decide_or])] at h
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hf' hQ) h

noncomputable def Machine.readReferenceArcBank : Machine :=
  let pool := readReferenceArgs.compose
    ((firstArcMask.pairOutput secondArcMask).compose (Machine.zipMasks (· || ·)))
  let tree := Machine.readReferenceTree
  (pool.pairOutput (tree.concatOutput tree)).compose (Machine.zipMasks (fun x y => x && !y))

theorem Machine.runs_readReferenceArcBank (G : Graph) (r : V G) (D : Pair G) (Q : Edges G) :
    Machine.readReferenceArcBank.runs (referenceInput G r D Q)
      ((arcOrder G).map fun a => decide (a ∈ D.1 ∪ D.2 ∧ a.1 ∉ G.free ∪ Q)) := by
  classical
  let T := G.free ∪ Q
  let A := arcOrder G
  have h₀ := runs_readReferenceArgs G r D Q
  have h₁ := Machine.runs_pairOutput _ _ _ _ _ (runs_arc_args G D Q).1 (runs_arc_args G D Q).2.1
  have h₂ := Machine.runs_zipMasks (· || ·) (G.arcsWord D.1) (G.arcsWord D.2) (by rw [arcsWord_length,arcsWord_length])
  have hZip : List.zipWith (· || ·) (G.arcsWord D.1) (G.arcsWord D.2) = A.map (fun a => decide (a ∈ D.1 ∪ D.2)) := by
    simp [arcsWord_eq_map,A,mem_union,Bool.decide_or]
  rw [hZip] at h₂
  have hPool := Machine.runs_compose _ _ _ _ _ h₀ (Machine.runs_compose _ _ _ _ _ h₁ h₂)
  have hT := Machine.runs_readReferenceTree G r D Q
  have hDup := Machine.runs_concatOutput _ _ _ _ _ hT hT
  have hMask : setWord T ++ setWord T = A.map (fun a => decide (a.1 ∈ T)) := by
    simp only [A,arcOrder,List.map_append,List.map_ofFn,Function.comp_def,setWord]
  rw [hMask] at hDup
  have hd := Machine.runs_zipMasks (fun x y => x && !y) (A.map fun a => decide (a ∈ D.1 ∪ D.2))
    (A.map fun a => decide (a.1 ∈ T)) (by simp)
  have hDiff : List.zipWith (fun x y => x && !y) (A.map fun a => decide (a ∈ D.1 ∪ D.2))
      (A.map fun a => decide (a.1 ∈ T)) =
      A.map (fun a => decide (a ∈ D.1 ∪ D.2 ∧ a.1 ∉ T)) := by
    simp [List.zipWith_self,Bool.decide_and]
  rw [hDiff] at hd
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hPool hDup) hd

end BoundedWeights
