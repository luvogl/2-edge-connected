module

public import Solution.Flow.FaceVertexMachine
public import Solution.Flow.PeelCapacityEncoding
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FrameOperations
import Solution.Machines.RationalComparison
import Solution.Machines.WordTransforms
import Solution.Optimization.RationalArithmetic

/-! One encoded iteration of the rooted cut mixture decomposition. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

open Flow

abbrev RootedPurchaseNetwork.PeelItem (N : RootedPurchaseNetwork) := (Fin N.m → ℚ) × ℚ

@[expose] def RootedPurchaseNetwork.peelItemWord (N : RootedPurchaseNetwork) (item : N.PeelItem) : Word :=
  frameWord (setWord (N.capMask item.1)) (ratWord item.2)

@[expose] def RootedPurchaseNetwork.mixtureState (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) (w : ℚ)
    (done : List N.PeelItem) : Word :=
  frameWord (frameWord (ratWord w) (N.capacityWord p)) (wordBatch (done.map N.peelItemWord))

private noncomputable def activeMixture : Machine :=
  let state := Machine.keepFrameContext
  let current := state.compose Machine.keepFrameContext
  let mass := current.compose Machine.keepFrameContext
  let zero := Machine.mapWord (fun _ => []) (ratWord 0)
  (zero.concatOutput mass).compose Machine.lessRat

private lemma runs_activeMixture (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) (w : ℚ) (done : List N.PeelItem) (job : Word) :
    activeMixture.runs (frameWord (N.mixtureState p w done) job) [decide (0 < w)] := by
  let doneWord := wordBatch (done.map N.peelItemWord)
  let dataWord := frameWord (ratWord w) (N.capacityWord p)
  let state := N.mixtureState p w done
  let input := frameWord state job
  have hState := Machine.runs_keepFrameContext state job
  have hData := Machine.runs_compose _ _ _ _ _ hState (Machine.runs_keepFrameContext dataWord doneWord)
  have hW := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_keepFrameContext (ratWord w) (N.capacityWord p))
  have hz := Machine.runs_mapWord (fun _ => []) (ratWord 0) input
  rw [List.flatMap_eq_nil_iff.mpr (by simp),List.nil_append] at hz
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ input _ _ hz hW) (Machine.runs_lessRat 0 w)

private noncomputable def extendMixture : Machine :=
  let job := Machine.takeFramePayload
  let network := job.compose Machine.keepFrameContext
  let count := network.compose Machine.rootedArcCount
  let state := Machine.keepFrameContext
  let current := state.compose Machine.keepFrameContext
  let mass := current.compose Machine.keepFrameContext
  let p := current.compose Machine.takeFramePayload
  let done := state.compose Machine.takeFramePayload
  let y := (network.pairOutput current).compose Machine.chooseFaceVertex
  let peel := (network.pairOutput (mass.pairOutput (p.pairOutput y))).compose Machine.peelAmount
  let nextW := (mass.pairOutput peel).compose Machine.subtractRat
  let nextP := (count.pairOutput (peel.pairOutput (p.pairOutput y))).compose Machine.releaseCapacity
  let mask := (count.pairOutput y).compose Machine.capacityMask
  let item := (mask.pairOutput peel).compose Machine.frameEntry
  (nextW.pairOutput nextP).pairOutput (done.concatOutput item)

noncomputable def Machine.mixtureTick : Machine := activeMixture.chooseQuery extendMixture Machine.keepFrameContext

theorem Machine.runs_mixtureTick_positive (N : RootedPurchaseNetwork)
    (hEnabled : ∀ e, N.enabled e = true) (hPrice : ∀ e, N.price e = 0) (hDemand : N.demand = 2)
    (p : Fin N.m → ℚ) (w : ℚ) (hw : 0 < w) (hp : N.cutSystem.scaledFeasible w p)
    (done : List N.PeelItem) (pad : Word) :
    ∃ y : Fin N.m → ℚ, (∀ e, y e = 0 ∨ y e = 1) ∧ N.cutSystem.inFace w p y ∧
      let a := N.cutSystem.peelAmount w p y
      Machine.mixtureTick.runs (frameWord (N.mixtureState p w done) (frameWord N.word pad))
        (N.mixtureState (fun e => p e-a*y e) (w-a) (done ++ [(y,a)])) := by
  let pWord := N.capacityWord p
  let mass := ratWord w
  let doneWord := wordBatch (done.map N.peelItemWord)
  let current := frameWord mass pWord
  let state := N.mixtureState p w done
  let job := frameWord N.word pad
  let input := frameWord state job
  have hJob := Machine.runs_takeFramePayload state job
  have hN := Machine.runs_compose _ _ _ _ _ hJob (Machine.runs_keepFrameContext N.word pad)
  have hC := Machine.runs_compose _ _ _ _ _ hN (Machine.runs_rootedArcCount N)
  have hState := Machine.runs_keepFrameContext state job
  have hCurrent := Machine.runs_compose _ _ _ _ _ hState (Machine.runs_keepFrameContext current doneWord)
  have hW := Machine.runs_compose _ _ _ _ _ hCurrent (Machine.runs_keepFrameContext mass pWord)
  have hP := Machine.runs_compose _ _ _ _ _ hCurrent (Machine.runs_takeFramePayload mass pWord)
  have hDone := Machine.runs_compose _ _ _ _ _ hState (Machine.runs_takeFramePayload current doneWord)
  obtain ⟨y,hBinary,hFace,hY⟩ := Machine.runs_chooseFaceVertex N hEnabled hPrice hDemand p w hw hp
  let a := N.cutSystem.peelAmount w p y
  let append := N.peelItemWord (y,a)
  have hy := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hN hCurrent) hY
  have hPeel := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hN
    (Machine.runs_pairOutput _ _ input _ _ hW (Machine.runs_pairOutput _ _ input _ _ hP hy)))
    (Machine.runs_peelAmount N hEnabled hPrice p y w hw hp hFace)
  have hNextW := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hW hPeel) (Machine.runs_subtractRat w a)
  have hNextP := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hC
    (Machine.runs_pairOutput _ _ input _ _ hPeel (Machine.runs_pairOutput _ _ input _ _ hP hy)))
    (Machine.runs_releaseCapacity N p y a)
  have hMask := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hC hy) (Machine.runs_capacityMask N y)
  have hFrame : Machine.frameEntry.runs append (batchEntryWord append) := by
    simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry append
  have hItem := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hMask hPeel) hFrame
  have h := Machine.runs_pairOutput _ _ input _ _ (Machine.runs_pairOutput _ _ input _ _ hNextW hNextP)
    (Machine.runs_concatOutput _ _ input _ _ hDone hItem)
  have hChoose := Machine.runs_chooseQuery activeMixture extendMixture Machine.keepFrameContext
    (runs_activeMixture N p w done job)
    (fun _ => h) (fun hn => (of_decide_eq_false hn hw).elim)
  exact ⟨y,hBinary,hFace,by simpa only [Machine.mixtureTick,RootedPurchaseNetwork.mixtureState,List.map_append,List.map_cons,List.map_nil,
    wordBatch,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,append,a,job,doneWord] using hChoose⟩

theorem Machine.runs_mixtureTick_zero (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) (done : List N.PeelItem) (pad : Word) :
    Machine.mixtureTick.runs (frameWord (N.mixtureState p 0 done) (frameWord N.word pad)) (N.mixtureState p 0 done) :=
  Machine.runs_chooseQuery _ _ _ (runs_activeMixture N p 0 done (frameWord N.word pad))
    (fun h => ((lt_irrefl (0:ℚ)) (of_decide_eq_true h)).elim)
    (fun _ => Machine.runs_keepFrameContext _ _)

end BoundedWeights
