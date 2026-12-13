module

public import Solution.Rounding.GuideProjection
public import Solution.Rounding.DiamondWire
public import Solution.Rounding.OddRowNormal
import Solution.Machines.GraphValues
import Solution.Machines.GraphPrefix
import Solution.Graph.QueryOperations
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.BinaryFields
import Solution.Machines.BitFolds
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Turn the rounding oracle's certificate into the exact linear
coefficients of the separating cut. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000

namespace WeightedECSS.Rounding
open Graph

structure DiamondCutInput where
  G : Graph
  g : Guide G
  w : Word

@[expose] def DiamondCutInput.word (a : DiamondCutInput) : Word :=
  frameWord (graphWord a.G ++ guideWord a.g) a.w

private def DiamondCutInput.graph : WordQuery DiamondCutInput.word (fun a => graphWord a.G) :=
  (WordQuery.id DiamondCutInput.word).left.mapOutput Machine.graphPrefix fun a =>
    Machine.runs_graphPrefix a.G (guideWord a.g)

private def thinNormalQuery : WordQuery DiamondCutInput.word (fun a => vectorWord (fun e => -a.G.c e)) :=
  let graph := DiamondCutInput.graph
  let price := graph.mapOutput Machine.graphPriceVector (fun a => by simpa using Machine.runs_graphPriceVector a.G [])
  negVectorQuery (graph.edgeTicks (G := DiamondCutInput.G)) price

private def upperNormalQuery : WordQuery PriceWitness.word (fun s => vectorWord (fun e => -s.a.G.upper s.a.d s.a.p e)) :=
  let raw := WordQuery.id PriceWitness.word
  let graph := raw.left.mapOutput Machine.graphPrefix (fun s => Machine.runs_graphPrefix s.a.G (guideWord s.a.g))
  negVectorQuery (graph.edgeTicks (G := fun s : PriceWitness => s.a.G)) PriceWitness.upper

private def oddInput : Machine :=
  let graph := (Machine.keepFrameContext.compose Machine.graphPrefix)
  let cert := PriceWitness.payload.machine.compose Machine.dropBit
  graph.pairOutput cert

private def oddNormalMachine : Machine :=
  let graph := Machine.keepFrameContext
  let m := graph.compose Machine.edgeCount
  let pos := OddRowPacket.normal.machine
  (m.pairOutput pos).compose (negVectorQuery (A := OddRowPacket)
      (word := fun a => frameWord (List.replicate a.G.m true) (vectorWord (a.G.terminalNormal a.T a.U a.J)))
      (n := fun a => a.G.m)
      (a := fun a => a.G.terminalNormal a.T a.U a.J)
      (WordQuery.id _).left (WordQuery.id _).right).machine

private def pricedCut : Machine :=
  let tag := PriceWitness.payload.machine.compose Machine.firstBit
  tag.chooseQuery upperNormalQuery.machine (oddInput.compose oddNormalMachine)

private def dropRowTag : Machine :=
  Machine.keepFrameContext.pairOutput (Machine.takeFramePayload.compose Machine.dropBit)

def diamondCutNormal : Machine :=
  let tag := Machine.takeFramePayload.compose Machine.firstBit
  tag.chooseQuery (dropRowTag.compose pricedCut) thinNormalQuery.machine

theorem diamond_cut_normal_runs (assembly : Machine) (a : DiamondCutInput)
    (hx : a.G.context (realPoint a.g)) (h : a.G.separatesDiamond assembly (realPoint a.g) a.w) :
    ∃ d : Guide a.G, diamondCutNormal.runs a.word (vectorWord d) ∧
      ∀ y, a.G.diamond assembly y → a.G.dot d y < a.G.dot d (realPoint a.g) := by
  let G := a.G
  rcases h with ⟨v,hw,hv⟩ | ⟨d,p,v,hd,hp,hw,hrest⟩
  · have hTag := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (graphWord G ++ guideWord a.g) a.w)
        (show Machine.firstBit.runs a.w [false] from hw.symm ▸ Machine.runs_firstBit false v)
    exact ⟨_,Machine.runs_chooseQuery _ _ _ hTag (by simp) (fun _ => thinNormalQuery.runs a),
      fun y hy => thin_normal G hv hy⟩
  · let s : PriceWitness := ⟨⟨G,a.g,d,p,hx,hd,hp⟩,v⟩
    have hTag := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (graphWord G ++ guideWord a.g) a.w)
      (show Machine.firstBit.runs a.w [true] from hw.symm ▸ Machine.runs_firstBit true (guideWord d ++ p.word ++ v))
    have hDrop := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (graphWord G ++ guideWord a.g) a.w)
      (show Machine.dropBit.runs a.w (guideWord d ++ p.word ++ v) from hw.symm ▸ Machine.runs_dropBit true _)
    have hPrice : dropRowTag.runs a.word s.word := Machine.runs_pairOutput _ _ _ _ _
      (Machine.runs_keepFrameContext (graphWord G ++ guideWord a.g) a.w) hDrop
    have emit (d' : Guide G) (hr : pricedCut.runs s.word (vectorWord d')) :
        diamondCutNormal.runs a.word (vectorWord d') :=
      Machine.runs_chooseQuery _ _ _ hTag (fun _ => Machine.runs_compose _ _ _ _ _ hPrice hr) (by simp)
    rcases hrest with ⟨T,u,hT,hv,hOdd⟩ | ⟨hk,H,hRun,hv,hBad⟩
    · obtain ⟨U,J,hU,hFail,hu⟩ := hOdd
      let cert : OddRowPacket := ⟨G,T,U,J,show 0 < a.G.n from Nat.zero_lt_of_lt hx.1,hU.1⟩
      have hv' : v = false :: (G.terminalWord T ++ familyWord U ++ setWord J) := by rw [hv,hu,List.append_assoc]
      have hTest := Machine.runs_compose _ _ _ _ _ (PriceWitness.payload.runs s)
        (show Machine.firstBit.runs v [false] from hv'.symm ▸ Machine.runs_firstBit false _)
      have hRead := Machine.runs_compose _ _ _ _ _ (PriceWitness.payload.runs s)
        (show Machine.dropBit.runs v _ from hv'.symm ▸ Machine.runs_dropBit false _)
      have hGraph : (Machine.keepFrameContext.compose Machine.graphPrefix).runs s.word (graphWord G) :=
        Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext (graphWord G ++ guideWord a.g) _) (Machine.runs_graphPrefix G _)
      have hO : oddInput.runs s.word cert.word := Machine.runs_pairOutput _ _ _ _ _ hGraph hRead
      let neg := negVectorQuery (A := OddRowPacket)
        (word := fun a => frameWord (List.replicate a.G.m true) (vectorWord (a.G.terminalNormal a.T a.U a.J)))
        (n := fun a => a.G.m) (a := fun a => a.G.terminalNormal a.T a.U a.J)
        (WordQuery.id _).left (WordQuery.id _).right
      have hWidth := Machine.runs_compose _ _ _ _ _
        (Machine.runs_keepFrameContext (graphWord G) (G.terminalWord T ++ familyWord U ++ setWord J))
        (by simpa only [List.append_nil] using Machine.runs_edgeCount G [])
      have hN : oddNormalMachine.runs cert.word (vectorWord (fun e => -G.terminalNormal T U J e)) :=
        Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hWidth (OddRowPacket.normal.runs cert)) (neg.runs cert)
      exact ⟨_,emit _ (Machine.runs_chooseQuery _ _ _ hTest (by simp)
        (fun _ => Machine.runs_compose _ _ _ _ _ hO hN)),fun y hy => terminal_normal G hd hp hT hU hFail hy⟩
    · have hTest := Machine.runs_compose _ _ _ _ _ (PriceWitness.payload.runs s)
        (show Machine.firstBit.runs v [true] from hv.symm ▸ Machine.runs_firstBit true (setWord H))
      exact ⟨_,emit _ (Machine.runs_chooseQuery _ _ _ hTest (fun _ => upperNormalQuery.runs s) (by simp)),
        fun y hy => upper_normal G hd hp hk hRun hBad hy⟩

end WeightedECSS.Rounding
