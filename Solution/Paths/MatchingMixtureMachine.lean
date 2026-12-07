module

public import Solution.Paths.MatchingMixtureTrace
import Solution.Machines.Composition
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameOperations
import Solution.Machines.UnaryArithmetic
import Solution.Machines.WordTransforms

/-! Run the polynomially bounded matching-mixture fold. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

private noncomputable def prepareMatchingMixture : Machine :=
  let table := Machine.keepFrameContext
  let p := Machine.takeFramePayload
  let dim := table.compose Machine.keepFrameContext
  let rows := table.compose (Machine.takeFramePayload.compose Machine.keepFrameContext)
  let first := dim.compose (Machine.unaryLengthAffine 2 10)
  let second := p.compose (Machine.unaryLengthAffine 4 20)
  let pad := (first.pairOutput second).compose Machine.repeatWord
  let job := (table.pairOutput pad).compose Machine.frameEntry
  let count := rows.compose (Machine.unaryLengthAffine 1 1)
  let state := ((Machine.constantWord (ratWord 1)).pairOutput p).compose Machine.frameEntry
  state.pairOutput ((count.pairOutput job).compose Machine.repeatWord)

private lemma runs_prepareMatchingMixture {m n : ℕ} {L R : Type}
    (B : MatchingSystem (Fin m) L R) (order : Fin n ≃ MatchingSystem.Row (A := Fin m) (L := L) (R := R))
    (p : Fin m → ℚ) :
    prepareMatchingMixture.runs (frameWord (B.matchingTable order) (vectorWord p))
      (frameWord (matchingMixtureState p 1 []) (wordBatch (List.replicate (n+1) (B.mixtureJob order p)))) := by
  let q := vectorWord p
  let table := B.matchingTable order
  let rest := frameWord (List.replicate n true) (wordBatch (List.ofFn fun i => B.affineRecord (order i)))
  let input := frameWord table q
  let job := B.mixtureJob order p
  have hTable := Machine.runs_keepFrameContext table q
  have hP := Machine.runs_takeFramePayload table q
  have hDim := Machine.runs_compose _ _ _ _ _ hTable (Machine.runs_keepFrameContext (List.replicate m true) rest)
  have hPrefix := Machine.runs_compose _ _ _ _ _ hTable
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (List.replicate m true) rest)
      (Machine.runs_keepFrameContext (List.replicate n true) (wordBatch (List.ofFn fun i => B.affineRecord (order i)))))
  have hFirst := Machine.runs_unaryLengthAffine 2 10 (List.replicate m true)
  simp only [List.length_replicate,mul_comm m] at hFirst
  have hSecond := Machine.runs_unaryLengthAffine 4 20 q
  rw [mul_comm q.length 4] at hSecond
  have hPad := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _
    (Machine.runs_compose _ _ _ _ _ hDim hFirst) (Machine.runs_compose _ _ _ _ _ hP hSecond))
    (Machine.runs_multiplyUnary (2*m+10) (4*q.length+20))
  have hJob := Machine.runs_pairOutput _ _ input _ _ hTable hPad
  have hj := Machine.runs_frameEntry job
  have hj' : frameWord job [] = batchEntryWord job := by simp only [frameWord,batchEntryWord,List.append_nil]
  rw [hj'] at hj
  have hEntry := Machine.runs_compose _ _ _ _ _ hJob hj
  have hCount := Machine.runs_unaryLengthAffine 1 1 (List.replicate n true)
  simp only [List.length_replicate,Nat.mul_one] at hCount
  have hRep := Machine.runs_compose _ _ _ _ _ hPrefix hCount
  have hJobs := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hRep hEntry)
    (Machine.runs_repeatWord (n+1) (batchEntryWord job))
  have hWord : (List.replicate (n+1) (batchEntryWord job)).flatten =
      wordBatch (List.replicate (n+1) job) := by simp only [wordBatch,List.flatMap_def,List.map_replicate]
  rw [hWord] at hJobs
  have hStart := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _
    (Machine.runs_constantWord input (ratWord 1)) hP) (Machine.runs_frameEntry (frameWord (ratWord 1) q))
  exact Machine.runs_pairOutput _ _ input _ _ hStart hJobs

noncomputable def Machine.matchingMixture : Machine :=
  prepareMatchingMixture.compose ((Machine.foldWords Machine.matchingMixtureTick).compose Machine.takeFramePayload)

theorem Machine.runs_matchingMixture {m n : ℕ} {L R : Type} [Fintype L] [Fintype R]
    (B : MatchingSystem (Fin m) L R) (order : Fin n ≃ MatchingSystem.Row (A := Fin m) (L := L) (R := R))
    (p : Fin m → ℚ) (hp : B.scaledFeasible 1 p) :
    ∃ xs, xs.length ≤ n+1 ∧ MatchingLaw B xs 1 p ∧
      Machine.matchingMixture.runs (frameWord (B.matchingTable order) (vectorWord p)) (wordBatch (xs.map matchingItemWord)) := by
  obtain ⟨xs,hl,hm,ht⟩ := B.mixture_trace_start order p hp
  have hFold := Machine.runs_foldWords_inputBounded Machine.matchingMixtureTick _ _ _ ht
  have hOut := Machine.runs_takeFramePayload (frameWord (ratWord 0) (vectorWord (fun _ : Fin m => 0)))
    (wordBatch (xs.map matchingItemWord))
  exact ⟨xs,hl,hm,Machine.runs_compose _ _ _ _ _ (runs_prepareMatchingMixture B order p)
    (Machine.runs_compose _ _ _ _ _ hFold hOut)⟩

end BoundedWeights
