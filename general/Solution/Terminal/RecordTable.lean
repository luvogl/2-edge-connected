module

public import Solution.Terminal.Records
import Solution.Machines.BinaryFields
import Solution.Machines.Composition
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameOperations
import Solution.Machines.TrimSuffix
import Solution.Machines.UnaryArithmetic
import Solution.Machines.WordFolds
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Turn length-prefixed variable-width records into a batch of framed records. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

private def recordTableTick (drop : Machine) : Machine :=
  let state := Machine.keepFrameContext
  let job := Machine.takeFramePayload
  let source := state.compose Machine.keepFrameContext
  let shared := job.compose Machine.keepFrameContext
  let tail := (shared.pairOutput source).compose drop
  let record := ((tail.pairOutput source).compose Machine.trimSuffix).compose Machine.frameEntry
  let acc := state.compose Machine.takeFramePayload
  tail.pairOutput (acc.concatOutput record)

private theorem runs_recordTableTick (drop : Machine) (shared record tail acc : Word)
    (hDrop : drop.runs (frameWord shared (record++tail)) tail) :
    (recordTableTick drop).runs (frameWord (frameWord (record++tail) acc) (frameWord shared []))
      (frameWord tail (acc++batchEntryWord record)) := by
  let input := frameWord (frameWord (record++tail) acc) (frameWord shared [])
  have hState := Machine.runs_keepFrameContext (frameWord (record++tail) acc) (frameWord shared [])
  have hJob := Machine.runs_takeFramePayload (frameWord (record++tail) acc) (frameWord shared [])
  have hShared := Machine.runs_compose _ _ _ _ _ hJob (Machine.runs_keepFrameContext shared [])
  have hSource := Machine.runs_compose _ _ _ _ _ hState (Machine.runs_keepFrameContext (record++tail) acc)
  have hAcc := Machine.runs_compose _ _ _ _ _ hState (Machine.runs_takeFramePayload (record++tail) acc)
  have hTail := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hShared hSource) hDrop
  have hPrefix := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hTail hSource)
    (Machine.runs_trimSuffix tail record tail rfl)
  have hFrame : Machine.frameEntry.runs record (batchEntryWord record) := by
    simpa only [frameWord,batchEntryWord,List.append_nil] using Machine.runs_frameEntry record
  have hRec := Machine.runs_compose _ _ _ _ _ hPrefix hFrame
  exact Machine.runs_pairOutput _ _ input _ _ hTail (Machine.runs_concatOutput _ _ input _ _ hAcc hRec)

private theorem record_table_fold (drop : Machine) (shared : Word) (records : List Word) (suffix acc : Word)
    (hDrop : ∀ a ∈ records, ∀ tail, drop.runs (frameWord shared (a++tail)) tail) :
    InputBoundedWordFold (recordTableTick drop) (frameWord (records.flatten++suffix) acc)
      (List.replicate records.length (frameWord shared [])) (frameWord suffix (acc++wordBatch records)) := by
  induction records generalizing acc with
  | nil =>
    have h : InputBoundedWordFold (recordTableTick drop) (frameWord suffix acc) [] (frameWord suffix acc) := .nil _
    simpa only [List.flatten_nil,List.nil_append,List.length_nil,List.replicate_zero,wordBatch,
      List.flatMap_nil,List.append_nil] using h
  | cons a xs ih =>
    let tail := xs.flatten++suffix
    have hTick := runs_recordTableTick drop shared a tail acc (hDrop a List.mem_cons_self tail)
    have hNext := ih (acc++batchEntryWord a) (fun b hb => hDrop b (List.mem_cons_of_mem _ hb))
    have hWidth : (frameWord tail (acc++batchEntryWord a)).length ≤
        (frameWord (a++tail) acc).length + (frameWord shared []).length := by
      simp only [frameWord_length,List.length_append,batch_entry_word_length,List.length_nil]
      omega
    simpa only [List.flatten_cons,List.length_cons,List.replicate_succ,List.append_assoc,wordBatch,List.flatMap_cons] using
      WordFoldTrace.cons hTick hWidth hNext

private def recordTablePrepare : Machine :=
  let shared := Machine.keepFrameContext
  let source := Machine.takeFramePayload
  let count := source.compose Machine.listCount
  let initial := (source.compose Machine.dropNatWord).pairOutput (Machine.constantWord [])
  let job := shared.pairOutput (Machine.constantWord [])
  let ticks := (count.pairOutput (job.compose Machine.frameEntry)).compose Machine.repeatWord
  initial.pairOutput ticks

private theorem runs_recordTablePrepare (shared : Word) (records : List Word) (suffix : Word)
    (hSize : records.length ≤ (records.flatten++suffix).length) :
    recordTablePrepare.runs (frameWord shared (natWord records.length ++ (records.flatten++suffix)))
      (frameWord (frameWord (records.flatten++suffix) []) (wordBatch (List.replicate records.length (frameWord shared [])))) := by
  let dataWord := records.flatten++suffix
  let raw := natWord records.length ++ dataWord
  let w := frameWord shared raw
  let job := frameWord shared []
  have hRaw := Machine.runs_takeFramePayload shared raw
  have hShared := Machine.runs_keepFrameContext shared raw
  have hCount := Machine.runs_compose _ _ _ _ _ hRaw (Machine.runs_listCount records.length dataWord hSize)
  have hData := Machine.runs_compose _ _ _ _ _ hRaw (Machine.runs_dropNatWord records.length dataWord)
  have hJob := Machine.runs_pairOutput _ _ w _ _ hShared (Machine.runs_constantWord w [])
  have hFrame : Machine.frameEntry.runs job (batchEntryWord job) := by
    simpa only [frameWord,batchEntryWord,List.append_nil] using Machine.runs_frameEntry job
  have hTicks := Machine.runs_repeatWord records.length (batchEntryWord job)
  have he : (List.replicate records.length (batchEntryWord job)).flatten =
      wordBatch (List.replicate records.length job) := by simp only [wordBatch,List.flatMap_def,List.map_replicate]
  rw [he] at hTicks
  exact Machine.runs_pairOutput _ _ w _ _
    (Machine.runs_pairOutput _ _ w _ _ hData (Machine.runs_constantWord w []))
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hCount
      (Machine.runs_compose _ _ _ _ _ hJob hFrame)) hTicks)

def Machine.frameRecordTable (drop : Machine) : Machine :=
  recordTablePrepare.compose (Machine.foldWords (recordTableTick drop))

theorem Machine.runs_frameRecordTable (drop : Machine) (shared : Word) (records : List Word) (suffix : Word)
    (hSize : records.length ≤ (records.flatten++suffix).length)
    (hDrop : ∀ a ∈ records, ∀ tail, drop.runs (frameWord shared (a++tail)) tail) :
    (Machine.frameRecordTable drop).runs
      (frameWord shared (natWord records.length ++ (records.flatten++suffix)))
      (frameWord suffix (wordBatch records)) := by
  have hFold := record_table_fold drop shared records suffix [] hDrop
  simp only [List.nil_append] at hFold
  exact Machine.runs_compose _ _ _ _ _ (runs_recordTablePrepare shared records suffix hSize)
    (Machine.runs_foldWords_inputBounded _ _ _ _ hFold)

end WeightedECSS
