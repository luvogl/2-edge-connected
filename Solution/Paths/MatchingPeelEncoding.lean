module

public import Solution.Paths.MatchingFaceEncoding
public import Solution.Paths.MatchingPeel
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameOperations
import Solution.Machines.PositiveMinimum
import Solution.Machines.RationalComparison
import Solution.Machines.WordTransforms

/-! Evaluate the active matching slacks and take their least positive value. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

private noncomputable def matchingBottleneckRow : Machine :=
  let dim := Machine.keepFrameContext
  let raw := Machine.takeFramePayload
  let args := raw.compose Machine.keepFrameContext
  let w := args.compose Machine.keepFrameContext
  let pair := args.compose Machine.takeFramePayload
  let p := pair.compose Machine.keepFrameContext
  let y := pair.compose Machine.takeFramePayload
  let row := (raw.compose Machine.takeFramePayload).compose Machine.keepFrameContext
  let slackP := (dim.pairOutput (w.pairOutput (p.pairOutput row))).compose Machine.affineValue
  let unitMass := Machine.constantWord (ratWord 1)
  let slackY := (dim.pairOutput (unitMass.pairOutput (y.pairOutput row))).compose Machine.affineValue
  let active := ((Machine.constantWord (ratWord 0)).concatOutput slackY).compose Machine.lessRat
  (active.chooseQuery slackP w).compose Machine.frameEntry

private lemma runs_matchingBottleneckRow {m : ℕ} {L R : Type} (B : MatchingSystem (Fin m) L R)
    (w : ℚ) (p y : Fin m → ℚ) (hy : B.scaledFeasible 1 y) (hBinary : ∀ a, y a = 0 ∨ y a = 1)
    (i : MatchingSystem.Row (A := Fin m) (L := L) (R := R)) :
    matchingBottleneckRow.runs (frameWord (List.replicate m true)
      (frameWord (frameWord (ratWord w) (frameWord (vectorWord p) (vectorWord y))) (B.affineRecord i)))
      (batchEntryWord (ratWord (B.peelCandidate w p y i))) := by
  let mWord := List.replicate m true
  let pWord := vectorWord p
  let yWord := vectorWord y
  let pair := frameWord pWord yWord
  let args := frameWord (ratWord w) pair
  let record := B.affineRecord i
  let c := MatchingSystem.rowConstant i
  let d := B.rowCoefficient i
  let row := affineRowWord c d
  let raw := frameWord args record
  let input := frameWord mWord raw
  have hm := Machine.runs_keepFrameContext mWord raw
  have hRaw := Machine.runs_takeFramePayload mWord raw
  have hArg := Machine.runs_compose _ _ _ _ _ hRaw (Machine.runs_keepFrameContext args record)
  have hw := Machine.runs_compose _ _ _ _ _ hArg (Machine.runs_keepFrameContext (ratWord w) pair)
  have hPair := Machine.runs_compose _ _ _ _ _ hArg (Machine.runs_takeFramePayload (ratWord w) pair)
  have hp := Machine.runs_compose _ _ _ _ _ hPair (Machine.runs_keepFrameContext pWord yWord)
  have hY := Machine.runs_compose _ _ _ _ _ hPair (Machine.runs_takeFramePayload pWord yWord)
  have hRecord := Machine.runs_compose _ _ _ _ _ hRaw (Machine.runs_takeFramePayload args record)
  have hr := Machine.runs_compose _ _ _ _ _ hRecord
    (Machine.runs_keepFrameContext row (frameWord (affineRowWord (-c) d) (affineRowWord c (fun a => -d a))))
  have slackP := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hm
    (Machine.runs_pairOutput _ _ input _ _ hw (Machine.runs_pairOutput _ _ input _ _ hp hr)))
    (Machine.runs_matchingSlack B w p i)
  have slackY := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hm
    (Machine.runs_pairOutput _ _ input _ _ (Machine.runs_constantWord input (ratWord 1))
      (Machine.runs_pairOutput _ _ input _ _ hY hr))) (Machine.runs_matchingSlack B 1 y i)
  have hTest := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ input _ _
    (Machine.runs_constantWord input (ratWord 0)) slackY) (Machine.runs_lessRat 0 (B.slack 1 y i))
  have hPick := Machine.runs_chooseQuery _ _ _ (out := ratWord (B.peelCandidate w p y i)) hTest
    (fun h => by
      have hOne := (B.binary_slack hy hBinary i).resolve_left (of_decide_eq_true h).ne'
      simpa only [MatchingSystem.peelCandidate,ite_eq_left hOne] using slackP)
    (fun h => by
      have hNot : B.slack 1 y i ≠ 1 := fun he => (of_decide_eq_false h) (he.symm ▸ zero_lt_one)
      simpa only [MatchingSystem.peelCandidate,ite_eq_right hNot] using hw)
  have hEntry := Machine.runs_frameEntry (ratWord (B.peelCandidate w p y i))
  exact Machine.runs_compose _ _ _ _ _ hPick (by simpa only [batchEntryWord,frameWord,List.append_nil] using hEntry)

private noncomputable def peelBottleneckAt : Machine := Machine.matchingRowArgs.compose matchingBottleneckRow

noncomputable def Machine.matchingPeelAmount : Machine :=
  let system := Machine.keepFrameContext
  let dim := system.compose Machine.keepFrameContext
  let rows := system.compose Machine.takeFramePayload
  let count := rows.compose Machine.keepFrameContext
  let table := rows.compose Machine.takeFramePayload
  let args := Machine.takeFramePayload
  (count.pairOutput (dim.pairOutput (args.pairOutput table))).compose
    ((Machine.indexedBatch peelBottleneckAt).compose Machine.minimumPositiveRat)

theorem Machine.runs_matchingPeelAmount {m n : ℕ} {L R : Type} [Fintype L] [Fintype R]
    (B : MatchingSystem (Fin m) L R) (order : Fin n ≃ MatchingSystem.Row (A := Fin m) (L := L) (R := R))
    (w : ℚ) (p y : Fin m → ℚ) (hp : B.scaledFeasible w p) (hy : B.inFace w p y) (hBinary : ∀ a, y a = 0 ∨ y a = 1) :
    Machine.matchingPeelAmount.runs
      (frameWord (B.matchingTable order) (frameWord (ratWord w) (frameWord (vectorWord p) (vectorWord y))))
      (ratWord (B.peelAmount w p y)) := by
  let rows := fun i => B.affineRecord (order i)
  let table := wordBatch (List.ofFn rows)
  let width := List.replicate m true
  let count := List.replicate n true
  let args := frameWord (ratWord w) (frameWord (vectorWord p) (vectorWord y))
  let system := frameWord width (frameWord count table)
  let input := frameWord system args
  have hSys := Machine.runs_keepFrameContext system args
  have hD := Machine.runs_compose _ _ _ _ _ hSys (Machine.runs_keepFrameContext width (frameWord count table))
  have hT := Machine.runs_compose _ _ _ _ _ hSys (Machine.runs_takeFramePayload width (frameWord count table))
  have hN := Machine.runs_compose _ _ _ _ _ hT (Machine.runs_keepFrameContext count table)
  have hTable := Machine.runs_compose _ _ _ _ _ hT (Machine.runs_takeFramePayload count table)
  have hArgs := Machine.runs_takeFramePayload system args
  have hPrep := Machine.runs_pairOutput _ _ input _ _ hN (Machine.runs_pairOutput _ _ input _ _ hD
    (Machine.runs_pairOutput _ _ input _ _ hArgs hTable))
  let candidates := List.ofFn (fun i => B.peelCandidate w p y (order i))
  have hBatch := Machine.runs_indexedBatch peelBottleneckAt n (frameWord width (frameWord args table)) _
    (fun i => Machine.runs_compose _ _ _ _ _ (Machine.runs_matchingRowArgs rows width args i)
      (runs_matchingBottleneckRow B w p y hy.1 hBinary (order i)))
  have hWord : (List.ofFn fun i => batchEntryWord (ratWord (B.peelCandidate w p y (order i)))).flatten =
      wordBatch (candidates.map ratWord) := by
    simp only [candidates,wordBatch,List.flatMap_def,List.map_ofFn,Function.comp_def]
  rw [hWord] at hBatch
  have hValues : ∀ v, v ∈ candidates ↔ ∃ i, B.peelCandidate w p y i = v := by
    intro v
    simp only [candidates,List.mem_ofFn]
    exact ⟨fun ⟨i,hi⟩ => ⟨order i,hi⟩,fun ⟨i,hi⟩ => ⟨order.symm i,by rw [order.apply_symm_apply,hi]⟩⟩
  have hm : candidates.min? = some (B.peelAmount w p y) := by
    apply List.min?_eq_some_iff.mpr
    exact ⟨(hValues _).mpr (B.peelAmount_mem w p y),fun v hv => by
      obtain ⟨i,rfl⟩ := (hValues v).mp hv
      exact B.peelAmount_le w p y i⟩
  have hPos (v : ℚ) (hv : v ∈ candidates) : 0 < v := by
    obtain ⟨i,rfl⟩ := (hValues v).mp hv
    exact (B.peelAmount_spec hp hy hBinary).1.trans_le (B.peelAmount_le w p y i)
  have hMin := Machine.runs_minimumPositiveRat candidates
  rw [minimumPositiveRat_eq_min hPos hm] at hMin
  exact Machine.runs_compose _ _ _ _ _ hPrep (Machine.runs_compose _ _ _ _ _ hBatch hMin)

end BoundedWeights
