module

public import Solution.Ascending.ClimbInput
public import Solution.Ascending.SavingPlan
public import Solution.Ascending.TraceExtension
public import Solution.Terminal.TraceLookup
import Solution.Ascending.EligibilityEncoding
import Solution.Machines.BinaryFields
import Solution.Machines.TrimSuffix
import Solution.Terminal.TraceBatch
import Mathlib.Tactic

/-! Read the current prefix and isolate the completed records from the
unprocessed entry. -/

public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

namespace WeightedECSS
open Graph

structure PrefixInput where
  x : AscendingInput
  i : ℕ
  bound : i ≤ x.p.count
  t : Trace x.G
  plan : x.climb.plan t
  hist : x.climb.history t i
  saving_eq : t.saving = x.climb.savingColor x.climb.savingSide

@[expose] def PrefixInput.word (d : PrefixInput) : Word :=
  frameWord d.x.context (frameWord (List.replicate d.i true) (d.x.climb.traceWord d.t d.i))

theorem PrefixInput.positive (d : PrefixInput) : 0 < d.x.G.n := by have := d.x.valid.1.1; omega

def prefixGraph : WordQuery PrefixInput.word (fun d => graphWord d.x.G) :=
  (WordQuery.id PrefixInput.word).left.climbGraph (x := PrefixInput.x)

def prefixGuide : WordQuery PrefixInput.word (fun d => guideWord d.x.g) :=
  (WordQuery.id PrefixInput.word).left.climbGuide (x := PrefixInput.x)

def prefixIndex : WordQuery PrefixInput.word (fun d => List.replicate d.i true) :=
  (WordQuery.id PrefixInput.word).right.left

def prefixWire : WordQuery PrefixInput.word (fun d => d.x.climb.traceWord d.t d.i) :=
  (WordQuery.id PrefixInput.word).right.right

def prefixFields : WordQuery PrefixInput.word (fun d => d.x.climb.traceFields d.t d.i) :=
  let m := prefixGraph.edgeTicks (G := fun d : PrefixInput => d.x.G)
  let n := prefixGraph.vertexTicks (G := fun d : PrefixInput => d.x.G)
  (m.pair (n.pair (prefixIndex.pair prefixWire))).mapOutput Machine.frameTrace
    (fun d => Machine.runs_frameTrace d.x.G d.x.climb d.t d.i d.positive)

def prefixBought : WordQuery PrefixInput.word (fun d => setWord (d.t.bought d.i)) :=
  prefixFields.right.right.left

def prefixEntry : WordQuery PrefixInput.word (fun d => setWord (d.t.entry d.i)) :=
  prefixFields.right.right.right.left

def prefixFlags : WordQuery PrefixInput.word (fun d => familyWord (d.t.flags d.i)) :=
  prefixFields.right.right.right.right.left

def prefixSaving : WordQuery PrefixInput.word (fun d => familyWord (d.t.saving d.i)) :=
  prefixFields.right.right.right.right.right

def prefixBatches : WordQuery PrefixInput.word (fun d => d.x.climb.historyTable d.t d.i) :=
  prefixFields.traceTable

def prefixBands : WordQuery PrefixInput.word (fun d => d.x.climb.bandTable (d.i+2)) :=
  let raw := WordQuery.id PrefixInput.word
  let d := raw.left.climbPrice (x := PrefixInput.x)
  let top := raw.left.right.right.right.right.left
  (prefixIndex.nextTicks.nextTicks.pair (prefixGraph.pair (d.pair top))).mapOutput
    Machine.bandTable (fun d => Machine.runs_bandTable d.x.climb (d.i+2))

def prefixPast : WordQuery PrefixInput.word (fun d => (List.range d.i).flatMap (d.x.climb.traceBandWord d.t)) :=
  let body := prefixWire.mapOutput Machine.dropNatWord (output := fun d =>
      listWord (d.x.climb.traceBandWord d.t) (List.range d.i) ++ traceEntryWord d.x.G d.t d.i)
      fun d => by
        rw [d.x.climb.traceWord_parts,List.append_assoc]
        exact Machine.runs_dropNatWord _ _
  let bands := body.mapOutput Machine.dropNatWord (output := fun d =>
      (List.range d.i).flatMap (d.x.climb.traceBandWord d.t) ++ traceEntryWord d.x.G d.t d.i)
      fun d => by
        simp only [listWord,List.length_range,List.append_assoc]
        exact Machine.runs_dropNatWord _ _
  let entry : WordQuery PrefixInput.word (fun d => traceEntryWord d.x.G d.t d.i) :=
    prefixBought.append (prefixEntry.append (prefixFlags.append prefixSaving)) |>.castOutput
      fun d => by simp only [traceEntryWord,List.append_assoc]
  (entry.pair bands).mapOutput Machine.trimSuffix fun d => Machine.runs_trimSuffix _ _ _ rfl

end WeightedECSS
