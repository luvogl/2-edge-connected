module

public import Model
public import Solution.Graph.ArcEncoding
import Solution.Graph.Connectivity
import Solution.Machines.BinaryFields
import Solution.Machines.BoundedIndices
import Solution.Machines.Composition
import Solution.Machines.CountedWords
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.GraphPrefix
import Solution.Machines.GraphRows
import Solution.Machines.MaskOperations
import Solution.Machines.WordTransforms

/-! Read the root, the selected tree, and the eligible arcs of a packed pair. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

open Graph

@[expose] def referenceInput (G : Graph) (r : V G) (D : Arcs G) (Q : Edges G) : Word :=
  graphWord G ++ natWord r.val ++ G.arcsWord D ++ setWord Q

lemma arcsWord_eq_map (G : Graph) (A : Arcs G) :
    G.arcsWord A = (arcOrder G).map (fun arc => decide (arc ∈ A)) := by
  simp only [Graph.arcsWord,arcOrder,setWord,List.map_append,List.map_ofFn,Function.comp_def,mem_filter,mem_univ,true_and]

private lemma arcsWord_length (G : Graph) (A : Arcs G) : (G.arcsWord A).length = G.m + G.m := by
  rw [arcsWord_eq_map,List.length_map,arcOrder_length]

private noncomputable def readReferenceArgs : Machine :=
  Machine.edgeCount.pairOutput (Machine.dropGraph.compose Machine.dropNatWord)

private lemma runs_readReferenceArgs (G : Graph) (r : V G) (D : Arcs G) (T : Edges G) :
    readReferenceArgs.runs (referenceInput G r D T) (frameWord (List.replicate G.m true) (G.arcsWord D ++ setWord T)) := by
  let tail := G.arcsWord D ++ setWord T
  have h₁ := Machine.runs_dropGraph G (natWord r.val ++ tail)
  have h₂ := Machine.runs_dropNatWord r.val tail
  have hn := Machine.runs_edgeCount G (natWord r.val ++ tail)
  simpa only [referenceInput,tail,List.append_assoc,readReferenceArgs] using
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

private noncomputable def referenceArcMask : Machine :=
  readReferenceArgs.compose ((arcWidth.pairOutput Machine.takeFramePayload).compose Machine.takeCountedPrefix)

private theorem runs_referenceArcMask (G : Graph) (r : V G) (D : Arcs G) (T : Edges G) :
    referenceArcMask.runs (referenceInput G r D T) (G.arcsWord D) := by
  let tail := G.arcsWord D ++ setWord T
  have h := Machine.runs_takeCountedPrefix (G.arcsWord D) (setWord T)
  rw [arcsWord_length] at h
  exact Machine.runs_compose _ _ _ _ _ (runs_readReferenceArgs G r D T) (Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ _ _ _ (runs_arcWidth G.m tail)
      (Machine.runs_takeFramePayload (List.replicate G.m true) tail)) h)

noncomputable def Machine.readReferenceRoot : Machine :=
  (Machine.dropGraph.concatOutput Machine.graphPrefix).compose (boundedBinaryIndexMachine.compose Machine.takeUnaryPrefix)

theorem Machine.runs_readReferenceRoot (G : Graph) (r : V G) (D : Arcs G) (Q : Edges G) :
    Machine.readReferenceRoot.runs (referenceInput G r D Q) (List.replicate r.val true) := by
  let suffix := G.arcsWord D ++ setWord Q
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
  readReferenceArgs.compose ((arcWidth.pairOutput Machine.takeFramePayload).compose Machine.dropCountedPrefix)

theorem Machine.runs_readReferenceTree (G : Graph) (r : V G) (D : Arcs G) (T : Edges G) :
    Machine.readReferenceTree.runs (referenceInput G r D T) (setWord T) := by
  let tail := G.arcsWord D ++ setWord T
  have h := Machine.runs_dropCountedPrefix (G.arcsWord D) (setWord T)
  rw [arcsWord_length] at h
  exact Machine.runs_compose _ _ _ _ _ (runs_readReferenceArgs G r D T) (Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ _ _ _ (runs_arcWidth G.m tail)
      (Machine.runs_takeFramePayload (List.replicate G.m true) tail)) h)

noncomputable def Machine.readReferenceArcBank : Machine :=
  let tree := Machine.readReferenceTree
  (referenceArcMask.pairOutput (tree.concatOutput tree)).compose (Machine.zipMasks (fun x y => x && !y))

theorem Machine.runs_readReferenceArcBank (G : Graph) (r : V G) (D : Arcs G) (T : Edges G) :
    Machine.readReferenceArcBank.runs (referenceInput G r D T)
      ((arcOrder G).map fun a => decide (a ∈ D ∧ a.1 ∉ T)) := by
  classical
  let A := arcOrder G
  have hP := runs_referenceArcMask G r D T
  rw [arcsWord_eq_map] at hP
  have hT := Machine.runs_readReferenceTree G r D T
  have hDup := Machine.runs_concatOutput _ _ _ _ _ hT hT
  have hMask : setWord T ++ setWord T = A.map (fun a => decide (a.1 ∈ T)) := by
    simp only [A,arcOrder,List.map_append,List.map_ofFn,Function.comp_def,setWord]
  rw [hMask] at hDup
  have hd := Machine.runs_zipMasks (fun x y => x && !y) (A.map fun a => decide (a ∈ D))
    (A.map fun a => decide (a.1 ∈ T)) (by simp)
  have hDiff : List.zipWith (fun x y => x && !y) (A.map fun a => decide (a ∈ D))
      (A.map fun a => decide (a.1 ∈ T)) = A.map (fun a => decide (a ∈ D ∧ a.1 ∉ T)) := by
    simp [List.zipWith_self,Bool.decide_and]
  rw [hDiff] at hd
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hP hDup) hd

end WeightedECSS
