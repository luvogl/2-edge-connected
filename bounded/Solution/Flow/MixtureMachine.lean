module

public import Solution.Flow.MixtureTrace
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.UnaryArithmetic
import Solution.Machines.WordTransforms

/-! Encode the full polynomial-time rooted cut mixture decomposition. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

open Flow

private noncomputable def prepareMixture : Machine :=
  let network := Machine.keepFrameContext
  let p := Machine.takeFramePayload
  let m := network.compose Machine.rootedArcCount
  let count := m.compose (Machine.unaryLengthAffine 1 1)
  let grid := ((m.compose (Machine.unaryLengthAffine 1 3)).pairOutput count).compose Machine.repeatWord
  let bits := (p.compose (Machine.unaryLengthAffine 1 0)).concatOutput grid
  let width := bits.compose (Machine.unaryLengthAffine 4 20)
  let copies := m.compose (Machine.unaryLengthAffine 2 10)
  let pad := (copies.pairOutput width).compose Machine.repeatWord
  let job := (network.pairOutput pad).compose Machine.frameEntry
  let jobs := (count.pairOutput job).compose Machine.repeatWord
  let one := Machine.mapWord (fun _ => []) (ratWord 1)
  let initial := (one.pairOutput p).compose Machine.frameEntry
  initial.pairOutput jobs

private lemma runs_prepareMixture (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) :
    prepareMixture.runs (frameWord N.word (N.capacityWord p))
      (frameWord (N.mixtureState p 1 []) (wordBatch (List.replicate (N.m+1) (N.mixtureJob p)))) := by
  let pWord := N.capacityWord p
  let w := frameWord N.word pWord
  let m := List.replicate N.m true
  let b := N.mixtureBound p
  let job := N.mixtureJob p
  have hN := Machine.runs_keepFrameContext N.word pWord
  have hp := Machine.runs_takeFramePayload N.word pWord
  have hm := Machine.runs_compose _ _ _ _ _ hN (Machine.runs_rootedArcCount N)
  have hCount₀ := Machine.runs_unaryLengthAffine 1 1 m
  have hGrid₀ := Machine.runs_unaryLengthAffine 1 3 m
  have hCopies₀ := Machine.runs_unaryLengthAffine 2 10 m
  have hBits₀ := Machine.runs_unaryLengthAffine 1 0 pWord
  simp only [m,List.length_replicate,Nat.mul_one,Nat.mul_comm N.m 2] at hCount₀ hGrid₀ hCopies₀
  simp only [Nat.mul_one,Nat.add_zero] at hBits₀
  have hCount := Machine.runs_compose _ _ _ _ _ hm hCount₀
  have hGridM := Machine.runs_compose _ _ _ _ _ hm hGrid₀
  have hCopies := Machine.runs_compose _ _ _ _ _ hm hCopies₀
  have hBitsP := Machine.runs_compose _ _ _ _ _ hp hBits₀
  have hGrid := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hGridM hCount)
    (Machine.runs_multiplyUnary (N.m+3) (N.m+1))
  have hBits := Machine.runs_concatOutput _ _ w _ _ hBitsP hGrid
  rw [List.replicate_append_replicate] at hBits
  have hWidth₀ := Machine.runs_unaryLengthAffine 4 20 (List.replicate b true)
  simp only [List.length_replicate,Nat.mul_comm b 4] at hWidth₀
  have hWidth := Machine.runs_compose _ _ _ _ _ hBits hWidth₀
  have hPad := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hCopies hWidth)
    (Machine.runs_multiplyUnary (2*N.m+10) (4*b+20))
  have hEntry : Machine.frameEntry.runs job (batchEntryWord job) := by
    simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry job
  have hJob := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hN hPad) hEntry
  have hRepeat := Machine.runs_repeatWord (N.m+1) (batchEntryWord job)
  have hOut : (List.replicate (N.m+1) (batchEntryWord job)).flatten = wordBatch (List.replicate (N.m+1) job) := by
    simp only [wordBatch,List.flatMap_replicate]
  rw [hOut] at hRepeat
  have hJobs := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hCount hJob) hRepeat
  have hOne := Machine.runs_mapWord (fun _ => []) (ratWord 1) w
  rw [List.flatMap_eq_nil_iff.mpr (by simp),List.nil_append] at hOne
  have hInit := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hOne hp) (Machine.runs_frameEntry _)
  exact Machine.runs_pairOutput _ _ w _ _ hInit hJobs

noncomputable def Machine.cutMixture : Machine :=
  prepareMixture.compose ((Machine.foldWords Machine.mixtureTick).compose Machine.takeFramePayload)

theorem Machine.runs_cutMixture (N : RootedPurchaseNetwork)
    (hEnabled : ∀ e, N.enabled e = true) (hPrice : ∀ e, N.price e = 0) (hDemand : N.demand = 2)
    (p : Fin N.m → ℚ) (hp : N.cutSystem.scaledFeasible 1 p) :
    ∃ xs : List N.PeelItem, xs.length ≤ N.m+1 ∧ N.validMixture xs 1 p ∧
      Machine.cutMixture.runs (frameWord N.word (N.capacityWord p)) (wordBatch (xs.map N.peelItemWord)) := by
  obtain ⟨xs,hLen,h,hTrace⟩ := N.mixture_trace_start hEnabled hPrice hDemand p hp
  have hRun := Machine.runs_foldWords_inputBounded _ _ _ _ hTrace
  have hFinal := Machine.runs_takeFramePayload (frameWord (ratWord 0) (N.capacityWord (fun _ => 0)))
    (wordBatch (xs.map N.peelItemWord))
  exact ⟨xs,hLen,h,Machine.runs_compose _ _ _ _ _ (runs_prepareMixture N p)
    (Machine.runs_compose _ _ _ _ _ hRun hFinal)⟩

end BoundedWeights
