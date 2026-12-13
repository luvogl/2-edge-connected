module

public import Solution.Exchanges.MoveTick
import Solution.Machines.BinaryFields
import Solution.Machines.BoundedIndices
import Solution.Machines.Composition
import Solution.Machines.CountedWords
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.UnaryArithmetic
import Solution.Machines.UnaryLookups
import Solution.Machines.WordFolds
import Mathlib.Tactic

/-! Read a length-prefixed list of fixed-width masks paired with self-delimiting rationals. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

private def weightedRecord {α : Type} (enc : α → Word) (a : α × ℚ) : Word := enc a.1 ++ ratWord a.2

@[expose] def weightedMaskItem {α : Type} (enc : α → Word) (a : α × ℚ) : Word :=
  frameWord (enc a.1) (ratWord a.2)

private def weightedListJob (n : ℕ) : Word :=
  frameWord (List.replicate n true) [false,false,false]

private def readWeightedRecord : Machine :=
  let state := Machine.keepFrameContext
  let job := Machine.takeFramePayload
  let source := state.compose Machine.keepFrameContext
  let width := job.compose Machine.keepFrameContext
  let fields := (width.pairOutput source).compose Machine.frameCountedPrefix
  let mask := fields.compose Machine.keepFrameContext
  let afterMask := fields.compose Machine.takeFramePayload
  let weight := afterMask.compose Machine.readRatWord
  let afterWeight := afterMask.compose Machine.dropRatWord
  let done := state.compose Machine.takeFramePayload
  let row := (mask.pairOutput weight).compose Machine.frameEntry
  afterWeight.pairOutput (done.concatOutput row)

private theorem runs_readWeightedRecord {α : Type} (enc : α → Word) (n : ℕ)
    (a : α × ℚ) (rest done : Word) (hWidthEq : (enc a.1).length = n) :
    readWeightedRecord.runs (frameWord (frameWord (weightedRecord enc a ++ rest) done) (weightedListJob n))
      (frameWord rest (done ++ batchEntryWord (weightedMaskItem enc a))) := by
  let source := weightedRecord enc a ++ rest
  let state := frameWord source done
  let job := weightedListJob n
  let x := frameWord state job
  have hs := Machine.runs_keepFrameContext state job
  have hJob := Machine.runs_takeFramePayload state job
  have hWidth := Machine.runs_compose _ _ _ _ _ hJob
    (Machine.runs_keepFrameContext (List.replicate n true) [false,false,false])
  have hSrc := Machine.runs_compose _ _ _ _ _ hs (Machine.runs_keepFrameContext source done)
  have hDone := Machine.runs_compose _ _ _ _ _ hs (Machine.runs_takeFramePayload source done)
  have hFields := Machine.runs_frameCountedPrefix (enc a.1) (ratWord a.2 ++ rest)
  rw [hWidthEq,← List.append_assoc] at hFields
  have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ x _ _ hWidth hSrc) hFields
  have hMask := Machine.runs_compose _ _ _ _ _ h (Machine.runs_keepFrameContext (enc a.1) (ratWord a.2 ++ rest))
  have hTail := Machine.runs_compose _ _ _ _ _ h (Machine.runs_takeFramePayload (enc a.1) (ratWord a.2 ++ rest))
  have hWeight := Machine.runs_compose _ _ _ _ _ hTail (Machine.runs_readRatWord a.2 rest)
  have hNext := Machine.runs_compose _ _ _ _ _ hTail (Machine.runs_dropRatWord a.2 rest)
  have hEntry : Machine.frameEntry.runs (weightedMaskItem enc a) (batchEntryWord (weightedMaskItem enc a)) := by
    simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry (weightedMaskItem enc a)
  have hRow := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ x _ _ hMask hWeight) hEntry
  exact Machine.runs_pairOutput _ _ x _ _ hNext (Machine.runs_concatOutput _ _ x _ _ hDone hRow)

private theorem weightedListTrace {α : Type} (enc : α → Word) (n : ℕ)
    (xs : Mix α) (done : Word) (hlen : ∀ a, (enc a).length = n) :
    InputBoundedWordFold readWeightedRecord (frameWord (xs.flatMap (weightedRecord enc)) done)
      (List.replicate xs.length (weightedListJob n)) (frameWord [] (done ++ wordBatch (xs.map (weightedMaskItem enc)))) := by
  induction xs generalizing done with
  | nil => simpa only [List.flatMap_nil,List.length_nil,List.replicate_zero,List.map_nil,wordBatch,List.append_nil] using
      WordFoldTrace.nil (frameWord [] done)
  | cons a xs ih =>
    have h := runs_readWeightedRecord enc n a (xs.flatMap (weightedRecord enc)) done (hlen a.1)
    have hWidth : (frameWord (xs.flatMap (weightedRecord enc)) (done ++ batchEntryWord (weightedMaskItem enc a))).length ≤
        (frameWord (weightedRecord enc a ++ xs.flatMap (weightedRecord enc)) done).length + (weightedListJob n).length := by
      simp only [frameWord_length,List.length_append,weightedRecord,weightedMaskItem,weightedListJob,batch_entry_word_length,
        hlen,List.length_replicate,List.length_cons,List.length_nil]
      omega
    simpa only [List.flatMap_cons,List.map_cons,List.length_cons,List.replicate_succ,wordBatch,List.append_assoc] using
      WordFoldTrace.cons h hWidth (ih (done ++ batchEntryWord (weightedMaskItem enc a)))

private def prepareWeightedList : Machine :=
  let width := Machine.keepFrameContext
  let raw := Machine.takeFramePayload
  let count := raw.compose (boundedBinaryIndexMachine.compose Machine.takeUnaryPrefix)
  let rest := raw.compose Machine.dropNatWord
  let done := Machine.constantWord []
  let job := width.pairOutput (Machine.constantWord [false,false,false])
  let jobs := (count.pairOutput (job.compose Machine.frameEntry)).compose Machine.repeatWord
  (rest.pairOutput done).pairOutput jobs

private theorem runs_prepareWeightedList {α : Type} (enc : α → Word) (n : ℕ) (xs : Mix α) :
    prepareWeightedList.runs (frameWord (List.replicate n true) (mixWord enc xs))
      (frameWord (frameWord (xs.flatMap (weightedRecord enc)) []) (wordBatch (List.replicate xs.length (weightedListJob n)))) := by
  let after := xs.flatMap (weightedRecord enc)
  let raw := mixWord enc xs
  let width := List.replicate n true
  let job := weightedListJob n
  let w := frameWord width raw
  have hLen : xs.length ≤ after.length := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      change xs.length+1 ≤ (weightedRecord enc a ++ xs.flatMap (weightedRecord enc)).length
      change xs.length ≤ (xs.flatMap (weightedRecord enc)).length at ih
      have h0 : 1 ≤ (ratWord a.2).length := by simp [ratWord]
      simp only [List.length_append,weightedRecord]
      omega
  have hRaw := Machine.runs_takeFramePayload width raw
  have hWidth := Machine.runs_keepFrameContext width raw
  have hDrop := Machine.runs_compose _ _ _ _ _ hRaw (Machine.runs_dropNatWord xs.length after)
  have hi := Machine.runs_boundedBinaryIndex xs.length after hLen
  have hu := Machine.runs_takeUnaryPrefix xs.length after
  have hCount := Machine.runs_compose _ _ _ _ _ hRaw (Machine.runs_compose _ _ _ _ _ hi
    (by simpa only [unaryIndexWord,List.append_assoc,List.singleton_append] using hu))
  have hJob := Machine.runs_pairOutput _ _ w _ _ hWidth (Machine.runs_constantWord w [false,false,false])
  have hFrame : Machine.frameEntry.runs job (batchEntryWord job) := by
    simpa only [frameWord,batchEntryWord,List.append_nil] using Machine.runs_frameEntry job
  have hJobs := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hCount
    (Machine.runs_compose _ _ _ _ _ hJob hFrame)) (Machine.runs_repeatWord xs.length (batchEntryWord job))
  have hJobs' : (List.replicate xs.length (batchEntryWord job)).flatten = wordBatch (List.replicate xs.length job) := by
    simp only [wordBatch,List.flatMap_replicate]
  rw [hJobs'] at hJobs
  exact Machine.runs_pairOutput _ _ w _ _
    (Machine.runs_pairOutput _ _ w _ _ hDrop (Machine.runs_constantWord w [])) hJobs

def Machine.frameWeightedMasks : Machine :=
  prepareWeightedList.compose ((Machine.foldWords readWeightedRecord).compose Machine.takeFramePayload)

theorem Machine.runs_frameWeightedMasks {α : Type} (enc : α → Word) (n : ℕ) (xs : Mix α)
    (hlen : ∀ a, (enc a).length = n) :
    Machine.frameWeightedMasks.runs (frameWord (List.replicate n true) (mixWord enc xs))
      (wordBatch (xs.map (weightedMaskItem enc))) := by
  have hTrace := weightedListTrace enc n xs [] hlen
  rw [List.nil_append] at hTrace
  exact Machine.runs_compose _ _ _ _ _ (runs_prepareWeightedList enc n xs)
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_foldWords_inputBounded _ _ _ _ hTrace)
      (Machine.runs_takeFramePayload [] (wordBatch (xs.map (weightedMaskItem enc)))))

def Machine.framePackingList : Machine := Machine.frameWeightedMasks

theorem Machine.runs_framePackingList (G : Graph) (xs : Mix (Arcs G)) :
    Machine.framePackingList.runs (frameWord (List.replicate (G.m+G.m) true) (mixWord G.arcsWord xs))
      (wordBatch (xs.map (moveItem G))) :=
  Machine.runs_frameWeightedMasks G.arcsWord (G.m+G.m) xs (fun a => by simp only [arcsWord_ofFn,List.length_ofFn])

end WeightedECSS
