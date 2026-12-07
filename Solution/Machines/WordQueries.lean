module

public import Solution.Machines.IndexedBatches
public import Solution.Machines.FrameOperations
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.WordTransforms

/-! Compose machines together with their input and output specifications. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

structure WordQuery {A : Type} (input output : A → Word) where
  machine : Machine
  runs : ∀ x, machine.runs (input x) (output x)

namespace WordQuery

variable {A B : Type} {input first second output : A → Word}

def reindex (q : WordQuery input output) (f : B → A) : WordQuery (input ∘ f) (output ∘ f) :=
  ⟨q.machine, fun x => q.runs (f x)⟩

def mapOutput (q : WordQuery input first) (machine : Machine) (h : ∀ x, machine.runs (first x) (output x)) :
    WordQuery input output :=
  ⟨q.machine.compose machine,fun x => Machine.runs_compose _ _ _ _ _ (q.runs x) (h x)⟩

def pipe (q : WordQuery input first) (r : WordQuery first output) : WordQuery input output :=
  q.mapOutput r.machine r.runs

def pair (q : WordQuery input first) (r : WordQuery input second) :
    WordQuery input (fun x => frameWord (first x) (second x)) :=
  ⟨q.machine.pairOutput r.machine,fun x => Machine.runs_pairOutput _ _ _ _ _ (q.runs x) (r.runs x)⟩

def append (q : WordQuery input first) (r : WordQuery input second) :
    WordQuery input (fun x => first x ++ second x) :=
  ⟨q.machine.concatOutput r.machine,fun x => Machine.runs_concatOutput _ _ _ _ _ (q.runs x) (r.runs x)⟩

def id (input : A → Word) : WordQuery input input :=
  ⟨Machine.identityWord,fun x => Machine.runs_identityWord (input x)⟩

def const (input : A → Word) (w : Word) : WordQuery input (fun _ => w) :=
  ⟨Machine.constantWord w,fun x => Machine.runs_constantWord (input x) w⟩

def left (q : WordQuery input (fun x => frameWord (first x) (second x))) : WordQuery input first :=
  q.mapOutput Machine.keepFrameContext (fun x => Machine.runs_keepFrameContext (first x) (second x))

def right (q : WordQuery input (fun x => frameWord (first x) (second x))) : WordQuery input second :=
  q.mapOutput Machine.takeFramePayload (fun x => Machine.runs_takeFramePayload (first x) (second x))

def frame (q : WordQuery input output) : WordQuery input (fun x => batchEntryWord (output x)) :=
  q.mapOutput Machine.frameEntry (fun x => by
    simpa only [frameWord,batchEntryWord,List.append_nil] using (Machine.runs_frameEntry (output x)))

def choose {p : A → Bool} (test : WordQuery input (fun x => [p x]))
    (q : WordQuery input first) (r : WordQuery input second) :
    WordQuery input (fun x => if p x then first x else second x) :=
  ⟨test.machine.chooseQuery q.machine r.machine,fun x => Machine.runs_chooseQuery _ _ _ (test.runs x)
    (fun h => by simpa only [h,ite_true] using q.runs x)
    (fun h => by simpa only [h,Bool.false_eq_true,ite_false] using r.runs x)⟩

def indexed {n : A → ℕ} {dataWord : A → Word} {entry : (a : A) → Fin (n a) → Word}
    (q : WordQuery input (fun a => frameWord (List.replicate (n a) true) (dataWord a)))
    (r : WordQuery (fun x : (a : A) × Fin (n a) => frameWord (List.replicate x.2.val true) (dataWord x.1))
      (fun x => entry x.1 x.2)) :
    WordQuery input (fun a => (List.ofFn (entry a)).flatten) :=
  q.mapOutput (Machine.indexedBatch r.machine) fun a =>
    Machine.runs_indexedBatch r.machine (n a) (dataWord a) (entry a) (fun i => r.runs ⟨a,i⟩)

def indexedFramed {n : A → ℕ} {dataWord : A → Word} {entry : (a : A) → Fin (n a) → Word}
    (q : WordQuery input (fun a => frameWord (List.replicate (n a) true) (dataWord a)))
    (r : WordQuery (fun x : (a : A) × Fin (n a) => frameWord (List.replicate x.2.val true) (dataWord x.1))
      (fun x => entry x.1 x.2)) :
    WordQuery input (fun a => wordBatch (List.ofFn (entry a))) := by
  simpa only [wordBatch,List.flatMap_def,List.map_ofFn,Function.comp_def] using q.indexed r.frame

end WordQuery
end BoundedWeights
