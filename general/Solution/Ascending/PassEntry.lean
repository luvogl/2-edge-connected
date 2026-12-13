module

public import Solution.Ascending.PassLoop
import Solution.Ascending.SavingEncoding
import Solution.Graph.FreeEncoding
import Solution.Machines.UnaryArithmetic
import Solution.Machines.UnaryPolynomial
import Mathlib.Tactic

/-! Install the free forest and encode the initial trace and iteration jobs. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph Climb

structure PassEntry where
  x : AscendingInput
  r : ℕ
  bound : r < periodB
  minimal : ∀ s < periodB, x.climb.resetBound r ≤ x.climb.resetBound s

@[expose] def PassEntry.word (s : PassEntry) : Word := frameWord (frameWord s.x.word s.x.context) (natWord s.r)

@[expose] def PassEntry.initialTrace (s : PassEntry) : Trace s.x.G :=
  ⟨fun _ => s.x.G.free, fun _ => s.x.G.free, fun _ => ∅, s.x.climb.savingColor s.x.climb.savingSide,
    fun _ _ => ∅,fun _ _ => ∅,s.r⟩

@[reducible, expose] def PassEntry.initialPrefix (s : PassEntry) : PrefixInput where
  x := s.x
  i := 0
  bound := Nat.zero_le _
  t := s.initialTrace
  plan := s.x.climb.saving_plan_valid s.x.valid s.minimal rfl
  hist := ⟨s.bound,rfl,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  saving_eq := rfl

private def initialInput : WordQuery PassEntry.word (fun s => true :: s.initialPrefix.payload) :=
  let raw := WordQuery.id PassEntry.word
  let graph := raw.left.right.climbGraph (x := PassEntry.x)
  let bought := graph.mapOutput Machine.graphFreeMask (fun s => by
    simpa only [List.append_nil] using Machine.runs_graphFreeMask s.x.G [])
  let empty := (WordQuery.const PassEntry.word (natWord 0)).castOutput
    (right := fun s => familyWord (∅ : Finset (Shore s.x.G))) (fun _ => by simp [familyWord,listWord])
  let table := raw.left.right.pipe (savingFamilies.reindex PassEntry.x)
  let initialSaving := (WordQuery.const PassEntry.word []).batchLookup
    (i := fun s : PassEntry => (⟨0,s.x.valid.2.2.1.2.2.1⟩ : Fin s.x.p.count))
    (record := fun s i => familyWord (s.x.climb.savingColor s.x.climb.savingSide i.val)) table
  let entry := bought.append (bought.append (empty.append initialSaving))
  let body := raw.right.append ((WordQuery.const PassEntry.word (natWord 0)).append entry)
  ((WordQuery.const PassEntry.word [true]).append ((WordQuery.const PassEntry.word []).pair body)).castOutput fun s => by
    simp only [PrefixInput.payload,PassEntry.initialPrefix,PassEntry.initialTrace,traceWord_parts,listWord,List.range_zero,
      List.flatMap_nil,List.length_nil,List.append_nil,traceEntryWord,List.append_assoc,List.replicate_zero,List.singleton_append]

private def makeJob : WordQuery PassEntry.word (fun s => s.x.job) :=
  let raw := WordQuery.id PassEntry.word
  let graph := raw.left.right.climbGraph (x := PassEntry.x)
  let pad := graph.mapOutput (Machine.unaryPolynomial passPadding)
    (fun s => Machine.runs_unaryPolynomial passPadding (graphWord s.x.G))
  raw.left.pair pad

private def planJobs : WordQuery PassEntry.word (fun s => wordBatch (List.replicate s.x.p.count s.x.job)) :=
  let raw := WordQuery.id PassEntry.word
  ((raw.left.right.climbCount (x := PassEntry.x)).pair makeJob.frame).mapOutput Machine.repeatWord fun s => by
    simpa only [wordBatch,List.flatMap_replicate] using Machine.runs_repeatWord s.x.p.count (batchEntryWord s.x.job)

def setupPass : WordQuery PassEntry.word (fun s =>
    frameWord (true :: s.initialPrefix.payload) (wordBatch (List.replicate s.x.p.count s.x.job))) :=
  initialInput.pair planJobs

end WeightedECSS
