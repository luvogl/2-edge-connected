module

public import Solution.Machines.Framing
import Solution.Machines.Batch
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FilterWords
import Solution.Machines.FrameOperations
import Solution.Machines.WordTransforms

/-! Execute a word transformation only when its input passes a Boolean query. -/

public section
set_option autoImplicit false

namespace BoundedWeights

noncomputable def Machine.runWhen (query m : Machine) : Machine :=
  (query.concatOutput Machine.frameEntry).compose (Machine.keepWhenBit.compose (Machine.batch m))

theorem Machine.runs_runWhen (query m : Machine) {w out : Word} {b : Bool}
    (h : query.runs w [b]) (hm : b = true → m.runs w out) :
    (query.runWhen m).runs w (if b then out else []) := by
  have hf : Machine.frameEntry.runs w (batchEntryWord w) := by
    simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry w
  have hp := Machine.runs_concatOutput _ _ _ _ _ h hf
  have hk := Machine.runs_keepWhenBit b (batchEntryWord w)
  cases b
  · exact Machine.runs_compose _ _ _ _ _ hp (Machine.runs_compose _ _ _ _ _ hk (by
      simpa only [wordBatch,List.flatMap_nil,List.flatten_nil,Bool.false_eq_true,ite_false] using
        Machine.runs_batch m [] [] (by constructor)))
  · exact Machine.runs_compose _ _ _ _ _ hp (Machine.runs_compose _ _ _ _ _ hk (by
      have hs := Machine.runs_batch m [w] [out] (List.Forall₂.cons (hm rfl) List.Forall₂.nil)
      simpa only [wordBatch,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.flatten_cons,List.flatten_nil,
        ite_true] using hs))

/-- Run exactly one branch on the original input. -/
noncomputable def Machine.chooseQuery (query yes no : Machine) : Machine :=
  (query.runWhen yes).concatOutput (query.negateBit.runWhen no)

theorem Machine.runs_chooseQuery (query yes no : Machine) {w out : Word} {b : Bool}
    (h : query.runs w [b]) (hy : b = true → yes.runs w out) (hn : b = false → no.runs w out) :
    (query.chooseQuery yes no).runs w out := by
  have ha := Machine.runs_runWhen query yes h hy
  have hb := Machine.runs_runWhen query.negateBit no (Machine.runs_negateBit _ h)
    (fun h' => hn (by cases b <;> simp_all))
  have hOut := Machine.runs_concatOutput _ _ _ _ _ ha hb
  cases b <;> simpa only [Machine.chooseQuery,ite_true,ite_false,Bool.false_eq_true,Bool.not_false,
    Bool.not_true,List.nil_append,List.append_nil] using hOut

end BoundedWeights
