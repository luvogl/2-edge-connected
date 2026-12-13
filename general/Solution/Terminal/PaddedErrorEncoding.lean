module

public import Solution.Terminal.PaddedError
public import Solution.Terminal.PaddedGuideEncoding
import all Solution.Terminal.PaddedGraphEncoding
import all Solution.Terminal.PaddedGuideEncoding
import all Solution.Terminal.PaddedPorts
import all Solution.Terminal.ProfileEncoding
import all Solution.Terminal.TrimEncoding
import Solution.Machines.QueryFields
import Solution.Machines.RecordProducts
import Solution.Machines.WordTransforms
import Solution.Optimization.RationalQueries
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Nodup
import Mathlib.Tactic

/-! Encode the slot errors and the unit charge on each unused padded slot. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

private def gadgetR (a : PaddedInput) (v : Shore a.args.G) : ℚ := Graph.terminalPenaltyValue (a.args.T.penalty v) a.args.x

private def testErrorPoint (a : PaddedInput) : V (paddedGadget a.args.T a.valid) → ℚ :=
  paddedTestError a.args.T a.valid a.args.x (gadgetR a)

private abbrev SlotErrorRow := (a : PaddedInput) × TerminalBlock a.args.T

private def slotErrorWord (a : SlotErrorRow) : Word :=
  frameWord (terminalProfileWord a.1.args a.2) (vectorWord a.1.y)

private def slotErrorNumerator (a : SlotErrorRow) : ℚ :=
  2 * gadgetR a.1 a.2 + a.1.args.G.terminalOverload a.1.args.T a.1.args.x a.2 +
    (a.1.args.G.terminalDegree a.1.args.T a.1.args.x a.2 -
      a.1.args.G.terminalDegree a.1.args.T a.1.y a.2)

private def slotError (a : SlotErrorRow) : ℚ := slotErrorNumerator a / a.1.args.T.demand a.2

private def slotErrorQuery : WordQuery slotErrorWord (fun a => ratWord (slotError a)) :=
  let raw := WordQuery.id slotErrorWord
  let row := raw.left
  let demand := row.right.left.ratNaturals
  let cut := row.right.right.left
  let d := row.right.right.right.left
  let r := row.right.right.right.right.left
  let yMass := cut.sumOn raw.right
  let loss := d.subRat yMass
  let rawOver := d.subRat demand
  let z := WordQuery.const slotErrorWord (ratWord 0)
  let overload : WordQuery slotErrorWord (fun a => ratWord (a.1.args.G.terminalOverload a.1.args.T a.1.args.x a.2)) :=
    ((z.lessRat rawOver).choose rawOver z).castOutput fun a => by
      unfold Graph.terminalOverload
      split
      · rename_i h
        rw [max_eq_right (le_of_lt (of_decide_eq_true h))]
      · rename_i h
        rw [max_eq_left (le_of_not_gt (fun hp => h (decide_eq_true hp)))]
  let n := (((WordQuery.const slotErrorWord (ratWord 2)).mulRat r).addRat overload).addRat loss
  (n.pair demand).mapOutput Machine.divideRat fun a =>
    Machine.runs_divideRat (slotErrorNumerator a) (a.1.args.T.demand a.2 : ℚ) (by
      exact_mod_cast (terminal_demand_pos a.1.args.T a.1.valid a.2).ne')

private def slotTestValue (a : SlotErrorRow) (j : Fin 2) : ℚ :=
  if j.val < a.1.args.T.demand a.2 then slotError a else 1

private def slotTestQuery (j : Fin 2) : WordQuery slotErrorWord (fun a => ratWord (slotTestValue a j)) :=
  let raw := WordQuery.id slotErrorWord
  let demand := raw.left.right.left
  let index := WordQuery.const slotErrorWord (natWord j.val)
  ((index.compareNat demand).choose slotErrorQuery (WordQuery.const slotErrorWord (ratWord 1))).castOutput fun a => by
    simp only [slotTestValue,decide_eq_true_eq]
    split <;> rfl

private def slotTests (a : SlotErrorRow) : Word := ratWord (slotTestValue a 0) ++ ratWord (slotTestValue a 1)

private def slotTestsQuery : WordQuery slotErrorWord slotTests := (slotTestQuery 0).append (slotTestQuery 1)

private def blockAt (a : PaddedInput) (i : Fin (a.args.G.orderedTerminals a.args.T).length) : TerminalBlock a.args.T :=
  ⟨(a.args.G.orderedTerminals a.args.T).get i,(a.args.G.orderedTerminals_mem a.args.T _).mp (List.get_mem _ _)⟩

private theorem terminalBlockIndex_blockAt (a : PaddedInput) (i : Fin (a.args.G.orderedTerminals a.args.T).length) :
    terminalBlockIndex a.args.T (blockAt a i) = i := by
  apply Fin.ext
  exact List.get_idxOf (a.args.G.orderedTerminals_nodup a.args.T) i

private def blockRecords (a : PaddedInput) : Word :=
  (List.ofFn fun i => slotTests ⟨a,blockAt a i⟩).flatten

private def paddedBlockTests : WordQuery PaddedInput.word blockRecords :=
  let raw := WordQuery.id PaddedInput.word
  (raw.right.right.pair raw.right.left).mapOutput (Machine.mapSharedRecords slotTestsQuery.machine) fun a => by
    let B := List.ofFn (blockAt a)
    have h := Machine.runs_mapSharedRecords slotTestsQuery.machine (vectorWord a.y) B
      (fun v => terminalProfileWord a.args v.val) (fun v => slotTests ⟨a,v⟩) (fun v _ => slotTestsQuery.runs ⟨a,v⟩)
    have hB : B.map (fun v => terminalProfileWord a.args v.val) =
        (a.args.G.orderedTerminals a.args.T).map (terminalProfileWord a.args) := by
      have hh := congrArg (List.map (terminalProfileWord a.args)) (List.ofFn_get (a.args.G.orderedTerminals a.args.T))
      simp only [List.map_ofFn,Function.comp_def] at hh
      simpa only [B,List.map_ofFn,Function.comp_def,blockAt] using hh
    rw [hB] at h
    simpa only [profileTable,blockRecords,B,List.flatMap_def,List.map_ofFn,Function.comp_def] using h

private theorem padded_vertex_lists {A : Type} (a : PaddedInput) (f : Fin (paddedGadgetVertices a.args.T) → A) :
    List.ofFn f =
      (List.ofFn fun i : Fin (a.args.G.orderedTerminals a.args.T).length =>
        [f (paddedSlot a.args.T i.castSucc 0),f (paddedSlot a.args.T i.castSucc 1)]).flatten ++
      [f (paddedSlot a.args.T (Fin.last _) 0),f (paddedSlot a.args.T (Fin.last _) 1)] ++
      (List.ofFn fun e : E a.args.G =>
        [f (paddedPrivate a.args.T e false),f (paddedPrivate a.args.T e true)]).flatten := by
  let k := (a.args.G.orderedTerminals a.args.T).length
  let q : Fin (2*(k+1+a.args.G.m)) → A := fun i => f ⟨i.val,i.isLt⟩
  have h := List.ofFn_mul' (m := 2) (n := k+1+a.args.G.m) q
  change List.ofFn q = _
  rw [h,List.ofFn_add,List.ofFn_add]
  simp only [List.flatten_append]
  rw [List.ofFn_succ,List.ofFn_zero]
  rfl

private def dummySlotTest : Word := ratWord 1 ++ ratWord 1

private abbrev TrimmedPaddedInput := {a : PaddedInput // a.y = a.args.G.trimmedTerminal a.args.T a.args.x}

private def paddedTestErrors : WordQuery (PaddedInput.word ∘ (Subtype.val : TrimmedPaddedInput → PaddedInput))
    (fun a => vectorWord (testErrorPoint a.val)) :=
  let zeros := gadgetPhysicalTicks.mapOutput (Machine.mapWord (fun _ => ratWord 0 ++ ratWord 0) []) fun a =>
    Machine.runs_mapWord (fun _ => ratWord 0 ++ ratWord 0) [] (List.replicate a.args.G.m true)
  (((paddedBlockTests.append (WordQuery.const PaddedInput.word dummySlotTest)).append zeros).reindex
    (Subtype.val : TrimmedPaddedInput → PaddedInput)).castOutput fun ⟨a,hy⟩ => by
    simp only [vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def]
    rw [padded_vertex_lists a (fun x => ratWord (testErrorPoint a x)),List.flatten_append,List.flatten_append]
    simp only [testErrorPoint,padded_test_error_dummy,padded_test_error_private]
    have hBlock (i : Fin (a.args.G.orderedTerminals a.args.T).length) (j : Fin 2) :
        paddedTestError a.args.T a.valid a.args.x (gadgetR a) (paddedSlot a.args.T i.castSucc j) =
          slotTestValue ⟨a,blockAt a i⟩ j := by
      have hh := padded_test_error_slot a.args.T a.valid a.args.x (gadgetR a) (blockAt a i) j
      rw [terminalBlockIndex_blockAt] at hh
      simpa only [slotTestValue,slotError,slotErrorNumerator,terminalSlotError,terminalLoss,hy] using hh
    simp only [hBlock,blockRecords,slotTests,dummySlotTest,List.flatten_cons,List.flatten_nil,
      List.append_nil,List.ofFn_const,List.flatten_flatten,List.map_ofFn,List.map_replicate,Function.comp_def]

def Machine.encodePaddedErrors : Machine := paddedTestErrors.machine

end WeightedECSS
