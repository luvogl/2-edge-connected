module

public import Solution.Paths.MatchingPeelEncoding
public import Solution.Flow.PeelCapacityEncoding
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameOperations
import Solution.Machines.RationalComparison
import Solution.Machines.WordTransforms

/-! Use one optimal matching face vertex to advance the mixture state. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

abbrev MatchingPeelItem (m : ℕ) := (Fin m → ℚ) × ℚ

@[expose] def matchingItemWord {m : ℕ} (item : MatchingPeelItem m) : Word :=
  frameWord (setWord (positiveVectorMask item.1)) (ratWord item.2)

@[expose] def matchingMixtureState {m : ℕ} (p : Fin m → ℚ) (w : ℚ) (done : List (MatchingPeelItem m)) : Word :=
  frameWord (frameWord (ratWord w) (vectorWord p)) (wordBatch (done.map matchingItemWord))

private noncomputable def matchingMixtureActive : Machine :=
  let mass := (Machine.keepFrameContext.compose Machine.keepFrameContext).compose Machine.keepFrameContext
  ((Machine.constantWord (ratWord 0)).concatOutput mass).compose Machine.lessRat

private lemma runs_matchingMixtureActive {m : ℕ} (p : Fin m → ℚ) (w : ℚ)
    (done : List (MatchingPeelItem m)) (job : Word) :
    matchingMixtureActive.runs (frameWord (matchingMixtureState p w done) job) [decide (0 < w)] := by
  let past := wordBatch (done.map matchingItemWord)
  let current := frameWord (ratWord w) (vectorWord p)
  let state := matchingMixtureState p w done
  let input := frameWord state job
  have hs := Machine.runs_keepFrameContext state job
  have hCur := Machine.runs_compose _ _ _ _ _ hs (Machine.runs_keepFrameContext current past)
  have hMass := Machine.runs_compose _ _ _ _ _ hCur (Machine.runs_keepFrameContext (ratWord w) (vectorWord p))
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ input _ _
    (Machine.runs_constantWord input (ratWord 0)) hMass) (Machine.runs_lessRat 0 w)

private noncomputable def extendMatchingMixture : Machine :=
  let table := Machine.takeFramePayload.compose Machine.keepFrameContext
  let width := table.compose Machine.keepFrameContext
  let state := Machine.keepFrameContext
  let cur := state.compose Machine.keepFrameContext
  let w := cur.compose Machine.keepFrameContext
  let p := cur.compose Machine.takeFramePayload
  let past := state.compose Machine.takeFramePayload
  let y := (table.pairOutput cur).compose (Machine.matchingFaceLP.compose Machine.optimizeLinearProgram)
  let a := (table.pairOutput (w.pairOutput (p.pairOutput y))).compose Machine.matchingPeelAmount
  let nextW := (w.pairOutput a).compose Machine.subtractRat
  let nextP := (width.pairOutput (a.pairOutput (p.pairOutput y))).compose Machine.releaseCapacity
  let mask := (width.pairOutput y).compose Machine.capacityMask
  let item := (mask.pairOutput a).compose Machine.frameEntry
  (nextW.pairOutput nextP).pairOutput (past.concatOutput item)

noncomputable def Machine.matchingMixtureTick : Machine :=
  matchingMixtureActive.chooseQuery extendMatchingMixture Machine.keepFrameContext

theorem Machine.runs_matchingMixtureTick {m n : ℕ} {L R : Type} [Fintype L] [Fintype R]
    (B : MatchingSystem (Fin m) L R) (order : Fin n ≃ MatchingSystem.Row (A := Fin m) (L := L) (R := R))
    (w : ℚ) (p : Fin m → ℚ) (hw : 0 < w) (hp : B.scaledFeasible w p)
    (done : List (MatchingPeelItem m)) (pad : Word) :
    ∃ y : Fin m → ℚ, B.inFace w p y ∧ (∀ e, y e = 0 ∨ y e = 1) ∧
      let a := B.peelAmount w p y
      Machine.matchingMixtureTick.runs (frameWord (matchingMixtureState p w done) (frameWord (B.matchingTable order) pad))
        (matchingMixtureState (fun e => p e-a*y e) (w-a) (done ++ [(y,a)])) := by
  let width := List.replicate m true
  let table := B.matchingTable order
  let cols := vectorWord p
  let mass := ratWord w
  let current := frameWord mass cols
  let past := wordBatch (done.map matchingItemWord)
  let state := matchingMixtureState p w done
  let job := frameWord table pad
  let input := frameWord state job
  have hTable := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload state job)
    (Machine.runs_keepFrameContext table pad)
  have hWidth := Machine.runs_compose _ _ _ _ _ hTable (Machine.runs_keepFrameContext width
    (frameWord (List.replicate n true) (wordBatch (List.ofFn fun i => B.affineRecord (order i)))))
  have hState := Machine.runs_keepFrameContext state job
  have hCur := Machine.runs_compose _ _ _ _ _ hState (Machine.runs_keepFrameContext current past)
  have hW := Machine.runs_compose _ _ _ _ _ hCur (Machine.runs_keepFrameContext mass cols)
  have hP := Machine.runs_compose _ _ _ _ _ hCur (Machine.runs_takeFramePayload mass cols)
  have hPast := Machine.runs_compose _ _ _ _ _ hState (Machine.runs_takeFramePayload current past)
  obtain ⟨y,hFace,hBinary,hSolve⟩ := B.optimize_face order w p hw hp
  let a := B.peelAmount w p y
  let item := matchingItemWord (y,a)
  have hLP := Machine.runs_matchingFaceLP B order w p hp
  have hY := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hTable hCur)
    (Machine.runs_compose _ _ _ _ _ hLP hSolve)
  have hA := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hTable
    (Machine.runs_pairOutput _ _ input _ _ hW (Machine.runs_pairOutput _ _ input _ _ hP hY)))
    (Machine.runs_matchingPeelAmount B order w p y hp hFace hBinary)
  have hNextW := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hW hA) (Machine.runs_subtractRat w a)
  have hNextP := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hWidth
    (Machine.runs_pairOutput _ _ input _ _ hA (Machine.runs_pairOutput _ _ input _ _ hP hY)))
    (Machine.runs_releaseVector p y a)
  have hMask := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hWidth hY) (Machine.runs_positiveVectorMask y)
  have hItem := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hMask hA)
    (Machine.runs_frameEntry item)
  have hBatch : frameWord item [] = batchEntryWord item := by simp only [frameWord,batchEntryWord,List.append_nil]
  rw [hBatch] at hItem
  have h := Machine.runs_pairOutput _ _ input _ _ (Machine.runs_pairOutput _ _ input _ _ hNextW hNextP)
    (Machine.runs_concatOutput _ _ input _ _ hPast hItem)
  have hRun := Machine.runs_chooseQuery matchingMixtureActive extendMatchingMixture Machine.keepFrameContext
    (runs_matchingMixtureActive p w done job)
    (fun _ => h) (fun hh => (of_decide_eq_false hh hw).elim)
  exact ⟨y,hFace,hBinary,by simpa only [Machine.matchingMixtureTick,extendMatchingMixture,
    matchingMixtureState,List.map_append,List.map_cons,List.map_nil,wordBatch,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,a,item,job,past] using hRun⟩

theorem Machine.runs_matchingMixtureTick_done {m : ℕ} (p : Fin m → ℚ)
    (done : List (MatchingPeelItem m)) (job : Word) :
    Machine.matchingMixtureTick.runs (frameWord (matchingMixtureState p 0 done) job)
      (matchingMixtureState p 0 done) :=
  Machine.runs_chooseQuery _ _ _ (runs_matchingMixtureActive p 0 done job)
    (fun h => ((lt_irrefl (0:ℚ)) (of_decide_eq_true h)).elim)
    (fun _ => Machine.runs_keepFrameContext _ _)

end BoundedWeights
