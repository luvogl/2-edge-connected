module

public import Solution.Exchanges.MoveEndpoint
public import Solution.Flow.MixtureBounds
import Solution.Flow.PeelAmountMachine
import Solution.Flow.PeelCapacityEncoding
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameFields
import Solution.Machines.FrameOperations
import Solution.Machines.RationalComparison
import Solution.Machines.WordTransforms
import Solution.Optimization.RationalArithmetic
import Mathlib.Tactic

/-! Peel one neighboring packing and append its coefficient to the move list. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

open Flow

@[expose] def moveItem (G : Graph) (item : Arcs G × ℚ) : Word :=
  frameWord (G.arcsWord item.1) (ratWord item.2)

@[expose] def moveState (G : Graph) (r : V G) (p : Fin (G.m+G.m) → ℚ) (w : ℚ) (done : Mix (Arcs G)) : Word :=
  frameWord (frameWord (ratWord w) ((G.packingNetwork r).capacityWord p)) (wordBatch (done.map (moveItem G)))

@[expose] def moveJob (G : Graph) (r : V G) (D : Arcs G) (pad : Word) : Word :=
  frameFields [graphWord G,natWord r.val,G.arcsWord D,(G.packingNetwork r).word] pad

private noncomputable def activeMoves : Machine :=
  let state := Machine.keepFrameContext
  let fields := state.compose Machine.keepFrameContext
  let mass := fields.compose Machine.keepFrameContext
  ((Machine.constantWord (ratWord 0)).concatOutput mass).compose Machine.lessRat

private theorem runs_activeMoves (G : Graph) (r : V G) (D : Arcs G) (p : Fin (G.m+G.m) → ℚ)
    (w : ℚ) (done : Mix (Arcs G)) (pad : Word) :
    activeMoves.runs (frameWord (moveState G r p w done) (moveJob G r D pad)) [decide (0 < w)] := by
  let data := frameWord (ratWord w) ((G.packingNetwork r).capacityWord p)
  let rest := wordBatch (done.map (moveItem G))
  let state := moveState G r p w done
  let job := moveJob G r D pad
  let x := frameWord state job
  have hs := Machine.runs_keepFrameContext state job
  have hdata := Machine.runs_compose _ _ _ _ _ hs (Machine.runs_keepFrameContext data rest)
  have hw := Machine.runs_compose _ _ _ _ _ hdata (Machine.runs_keepFrameContext (ratWord w) ((G.packingNetwork r).capacityWord p))
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ x _ _ (Machine.runs_constantWord x (ratWord 0)) hw)
    (Machine.runs_lessRat 0 w)

private noncomputable def extendMoves : Machine :=
  let job := Machine.takeFramePayload
  let graph := job.compose (Machine.frameField 0)
  let root := job.compose (Machine.frameField 1)
  let D := job.compose (Machine.frameField 2)
  let network := job.compose (Machine.frameField 3)
  let count := network.compose Machine.rootedArcCount
  let state := Machine.keepFrameContext
  let current := state.compose Machine.keepFrameContext
  let mass := current.compose Machine.keepFrameContext
  let p := current.compose Machine.takeFramePayload
  let done := state.compose Machine.takeFramePayload
  let netState := network.pairOutput current
  let selected := (graph.pairOutput (root.pairOutput (D.pairOutput netState))).compose Machine.chooseMove
  let y := selected.compose Machine.keepFrameContext
  let mask := selected.compose Machine.takeFramePayload
  let peel := (network.pairOutput (mass.pairOutput (p.pairOutput y))).compose Machine.peelAmount
  let nextW := (mass.pairOutput peel).compose Machine.subtractRat
  let nextP := (count.pairOutput (peel.pairOutput (p.pairOutput y))).compose Machine.releaseCapacity
  let item := (mask.pairOutput peel).compose Machine.frameEntry
  (nextW.pairOutput nextP).pairOutput (done.concatOutput item)

noncomputable def Machine.moveTick : Machine := activeMoves.chooseQuery extendMoves Machine.keepFrameContext

set_option maxHeartbeats 650000 in
theorem Machine.runs_moveTick_positive (G : Graph) (r : V G) (D : Arcs G) (hD : G.packing r D)
    (p : Fin (G.m+G.m) → ℚ) (w : ℚ) (hw : 0 < w) (hp : G.moveScaled r D w p)
    (done : Mix (Arcs G)) (pad : Word) :
    ∃ Y, G.neighbor r D Y ∧ (G.moveCuts r).inFace w p (G.moveCandidate D Y) ∧
      let a := (G.moveCuts r).peelAmount w p (G.moveCandidate D Y)
      Machine.moveTick.runs (frameWord (moveState G r p w done) (moveJob G r D pad))
        (moveState G r (fun e => p e-a*G.moveCandidate D Y e) (w-a) (done ++ [(Y,a)])) := by
  let N := G.packingNetwork r
  let fields := [graphWord G,natWord r.val,G.arcsWord D,N.word]
  let pWord := N.capacityWord p
  let mass := ratWord w
  let doneWord := wordBatch (done.map (moveItem G))
  let current := frameWord mass pWord
  let state := moveState G r p w done
  let job := moveJob G r D pad
  let input := frameWord state job
  have hEnabled : ∀ a, N.enabled a = true := by intro a; simp [N,Graph.packingNetwork,Graph.bidirectedPurchase]
  have hPrice : ∀ a, N.price a = 0 := by intro a; simp [N,Graph.packingNetwork,Graph.bidirectedPurchase]
  have hJob := Machine.runs_takeFramePayload state job
  have hG := Machine.runs_compose _ _ _ _ _ hJob (Machine.runs_frameField fields pad 0 (by simp [fields]))
  have hRoot := Machine.runs_compose _ _ _ _ _ hJob (Machine.runs_frameField fields pad 1 (by simp [fields]))
  have hD' := Machine.runs_compose _ _ _ _ _ hJob (Machine.runs_frameField fields pad 2 (by simp [fields]))
  have hN := Machine.runs_compose _ _ _ _ _ hJob (Machine.runs_frameField fields pad 3 (by simp [fields]))
  change (Machine.takeFramePayload.compose (Machine.frameField 0)).runs input (graphWord G) at hG
  change (Machine.takeFramePayload.compose (Machine.frameField 1)).runs input (natWord r.val) at hRoot
  change (Machine.takeFramePayload.compose (Machine.frameField 2)).runs input (G.arcsWord D) at hD'
  change (Machine.takeFramePayload.compose (Machine.frameField 3)).runs input N.word at hN
  have hC := Machine.runs_compose _ _ _ _ _ hN (Machine.runs_rootedArcCount N)
  have hState := Machine.runs_keepFrameContext state job
  have hCurrent := Machine.runs_compose _ _ _ _ _ hState (Machine.runs_keepFrameContext current doneWord)
  have hW := Machine.runs_compose _ _ _ _ _ hCurrent (Machine.runs_keepFrameContext mass pWord)
  have hP := Machine.runs_compose _ _ _ _ _ hCurrent (Machine.runs_takeFramePayload mass pWord)
  have hDone := Machine.runs_compose _ _ _ _ _ hState (Machine.runs_takeFramePayload current doneWord)
  obtain ⟨Y,hY,hFace,hRun⟩ := Machine.runs_chooseMove G r D hD p w hw hp
  let y := G.moveCandidate D Y
  let a := (G.moveCuts r).peelAmount w p y
  let item := moveItem G (Y,a)
  have hsel := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hG
    (Machine.runs_pairOutput _ _ input _ _ hRoot (Machine.runs_pairOutput _ _ input _ _ hD'
      (Machine.runs_pairOutput _ _ input _ _ hN hCurrent)))) hRun
  have hy := Machine.runs_compose _ _ _ _ _ hsel (Machine.runs_keepFrameContext (N.capacityWord y) (G.arcsWord Y))
  have hmask := Machine.runs_compose _ _ _ _ _ hsel (Machine.runs_takeFramePayload (N.capacityWord y) (G.arcsWord Y))
  have hPeel := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hN
    (Machine.runs_pairOutput _ _ input _ _ hW (Machine.runs_pairOutput _ _ input _ _ hP hy)))
    (Machine.runs_peelAmount N hEnabled hPrice p y w hw hp.1 hFace)
  have hNextW := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hW hPeel)
    (Machine.runs_subtractRat w a)
  have hNextP := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hC
    (Machine.runs_pairOutput _ _ input _ _ hPeel (Machine.runs_pairOutput _ _ input _ _ hP hy)))
    (Machine.runs_releaseCapacity N p y a)
  have hFrame : Machine.frameEntry.runs item (batchEntryWord item) := by
    simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry item
  have hItem := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hmask hPeel) hFrame
  have h := Machine.runs_pairOutput _ _ input _ _ (Machine.runs_pairOutput _ _ input _ _ hNextW hNextP)
    (Machine.runs_concatOutput _ _ input _ _ hDone hItem)
  have hT := Machine.runs_chooseQuery activeMoves extendMoves Machine.keepFrameContext
    (runs_activeMoves G r D p w done pad) (fun _ => h) (fun hn => (of_decide_eq_false hn hw).elim)
  refine ⟨Y,hY,hFace,?_⟩
  change Machine.moveTick.runs input _
  have he : moveState G r (fun e => p e-a*y e) (w-a) (done ++ [(Y,a)]) =
      frameWord (frameWord (ratWord (w-a)) (N.capacityWord fun e => p e-a*y e)) (doneWord ++ batchEntryWord item) := by
    simp only [moveState,List.map_append,List.map_cons,List.map_nil,wordBatch,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,doneWord,item,N]
    rfl
  change Machine.moveTick.runs input (moveState G r (fun e => p e-a*y e) (w-a) (done ++ [(Y,a)]))
  rw [he]
  exact hT

theorem Machine.runs_moveTick_zero (G : Graph) (r : V G) (D : Arcs G) (p : Fin (G.m+G.m) → ℚ)
    (done : Mix (Arcs G)) (pad : Word) :
    Machine.moveTick.runs (frameWord (moveState G r p 0 done) (moveJob G r D pad))
      (moveState G r p 0 done) :=
  Machine.runs_chooseQuery _ _ _ (runs_activeMoves G r D p 0 done pad)
    (fun h => ((lt_irrefl (0:ℚ)) (of_decide_eq_true h)).elim)
    (fun _ => Machine.runs_keepFrameContext _ _)

end WeightedECSS
