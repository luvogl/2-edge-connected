module

public import Solution.Exchanges.MoveHeadRows
public import Solution.Exchanges.MoveFaceOptimization
import Solution.Machines.Composition
import Solution.Machines.CountedWords
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameFields
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.UnaryArithmetic
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Append the move constraints to the same extended formulation used for rooted-flow faces. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

theorem arcsWord_ofFn (G : Graph) (D : Arcs G) :
    G.arcsWord D = List.ofFn (fun e => decide (G.bidirectedArc e ∈ D)) := by
  change G.arcsWord D = List.ofFn ((fun a => decide (a ∈ D)) ∘ G.bidirectedArc)
  rw [G.ofFn_bidirectedArc (fun a => decide (a ∈ D))]
  simp only [Graph.arcsWord,setWord,mem_filter,mem_univ,true_and]

@[expose] def moveFaceInput (G : Graph) (r : V G) (D : Arcs G) (p : Fin (G.m+G.m) → ℚ) (w : ℚ) : Word :=
  frameFields [graphWord G,natWord r.val,G.arcsWord D] ((G.packingNetwork r).faceState p w)

noncomputable def Machine.encodeMoveFace : Machine :=
  let graph := Machine.frameField 0
  let root := Machine.frameField 1
  let D := Machine.frameField 2
  let face := Machine.dropFrameFields 3
  let lp := face.compose (Machine.prepareFaceInput.compose Machine.encodeFaceLP)
  let cols := (lp.compose Machine.readLPFields).compose Machine.keepFrameContext
  let m := (face.compose Machine.keepFrameContext).compose Machine.rootedArcCount
  let n := graph.compose Machine.takeUnaryPrefix
  let pad := (m.pairOutput cols).compose Machine.dropCountedPrefix
  let table := graph.compose Machine.arcEndpointTable
  let heads := (n.pairOutput (pad.pairOutput (m.pairOutput (table.pairOutput root)))).compose Machine.moveHeadRows
  let outside := D.compose (Machine.mapWord (fun bit => [!bit]) [])
  let extra := (pad.pairOutput ((Machine.constantWord (ratWord (1/2))).pairOutput outside)).compose Machine.moveEquation
  let count := n.compose (Machine.unaryLengthAffine 2 2)
  (lp.pairOutput (count.pairOutput (heads.concatOutput extra))).compose Machine.appendLPRows

set_option maxHeartbeats 650000 in
theorem Machine.runs_encodeMoveFace (G : Graph) (r : V G) (D : Arcs G) (p : Fin (G.m+G.m) → ℚ) (w : ℚ) :
    let N := G.packingNetwork r
    Machine.encodeMoveFace.runs (moveFaceInput G r D p w) (G.moveFaceLP r D p w (N.faceEpsilon p w)).word := by
  let N := G.packingNetwork r
  let t := N.faceEpsilon p w
  let P := N.faceLP p w t
  let k := N.lp.1.length+N.lp.1.length
  let fields := [graphWord G,natWord r.val,G.arcsWord D]
  let rest := N.faceState p w
  let x := moveFaceInput G r D p w
  have hg := Machine.runs_frameField fields rest 0 (by simp [fields])
  have hr := Machine.runs_frameField fields rest 1 (by simp [fields])
  have hD := Machine.runs_frameField fields rest 2 (by simp [fields])
  have hf := Machine.runs_dropFrameFields fields rest 3 (by simp [fields])
  change (Machine.frameField 0).runs x (graphWord G) at hg
  change (Machine.frameField 1).runs x (natWord r.val) at hr
  change (Machine.frameField 2).runs x (G.arcsWord D) at hD
  change (Machine.dropFrameFields 3).runs x rest at hf
  have hlp := Machine.runs_compose _ _ _ _ _ hf (Machine.runs_compose _ _ _ _ _
    (Machine.runs_prepareFaceInput N p w) (Machine.runs_encodeFaceLP N p w t))
  have hfields := Machine.runs_compose _ _ _ _ _ hlp (Machine.runs_readLPFields P)
  have hc := Machine.runs_compose _ _ _ _ _ hfields
    (Machine.runs_keepFrameContext (List.replicate P.1.length true)
      (frameWord (List.replicate P.2.length true) (P.records.flatMap ratWord)))
  have hK : P.1.length = k := N.faceLP_columns p w t
  rw [hK] at hc
  have hnet := Machine.runs_compose _ _ _ _ _ hf (Machine.runs_keepFrameContext N.word
    (frameWord (ratWord w) (N.capacityWord p)))
  have hm := Machine.runs_compose _ _ _ _ _ hnet (Machine.runs_rootedArcCount N)
  have hwidth : G.m+G.m ≤ k := N.capacityColumns_le.trans (Nat.le_add_right _ _)
  have heq : List.replicate (G.m+G.m) true ++ List.replicate (k-(G.m+G.m)) true = List.replicate k true := by
    rw [List.replicate_append_replicate,Nat.add_sub_of_le hwidth]
  have hpad := Machine.runs_dropCountedPrefix (List.replicate (G.m+G.m) true) (List.replicate (k-(G.m+G.m)) true)
  rw [heq,List.length_replicate] at hpad
  have hPad := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ x _ _ hm hc) hpad
  have hn : Machine.takeUnaryPrefix.runs (graphWord G) (List.replicate G.n true) := by
    simpa only [graphWord,List.append_assoc,List.singleton_append,List.cons_append] using Machine.runs_takeUnaryPrefix G.n _
  have hN := Machine.runs_compose _ _ _ _ _ hg hn
  have ht := Machine.runs_arcEndpointTable G []
  rw [List.append_nil] at ht
  have htable := Machine.runs_compose _ _ _ _ _ hg ht
  have hHeads := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ x _ _ hN
    (Machine.runs_pairOutput _ _ x _ _ hPad (Machine.runs_pairOutput _ _ x _ _ hm
      (Machine.runs_pairOutput _ _ x _ _ htable hr)))) (Machine.runs_moveHeadRows G r k)
  have hO := Machine.runs_mapWord (fun b => [!b]) [] (G.arcsWord D)
  have hOutside : (G.arcsWord D).flatMap (fun b => [!b]) ++ [] =
      List.ofFn (fun e => decide (G.bidirectedArc e ∉ D)) := by
    rw [List.append_nil,← List.map_eq_flatMap,arcsWord_ofFn]
    simp only [List.map_ofFn,Function.comp_def,decide_not]
  rw [hOutside] at hO
  have hTail := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ x _ _ hPad
    (Machine.runs_pairOutput _ _ x _ _ (Machine.runs_constantWord x (ratWord (1/2)))
      (Machine.runs_compose _ _ _ _ _ hD hO))) (Machine.runs_moveEquation G k _ _)
  have hr' := Machine.runs_concatOutput _ _ x _ _ hHeads hTail
  have hRows : (G.moveFaceRows r D).length = G.n * 2 + 2 := by
    simp only [Graph.moveFaceRows,Graph.moveEquation,List.length_append,List.length_cons,List.length_nil,
      List.length_flatMap,List.map_const',List.length_finRange,List.sum_replicate,nsmul_eq_mul]
    rfl
  have hn' := Machine.runs_unaryLengthAffine 2 2 (List.replicate G.n true)
  rw [List.length_replicate,← hRows] at hn'
  have hCount := Machine.runs_compose _ _ _ _ _ hN hn'
  have hRows' := Machine.runs_pairOutput _ _ x _ _ hCount hr'
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ x _ _ hlp (by
    simpa only [Graph.moveFaceRows,List.flatMap_append] using hRows'))
      (Machine.runs_appendLPRows P (G.moveFaceRows r D))

end WeightedECSS
