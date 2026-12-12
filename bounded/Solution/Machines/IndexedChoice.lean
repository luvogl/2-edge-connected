module

public import Solution.Machines.IndexedBatches
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FrameOperations
import Solution.Machines.WordTransforms

/-! Select the first passing index in unary enumeration order. -/

public section
set_option autoImplicit false

namespace BoundedWeights

private lemma find_filter_head {α β : Type} (p : α → Bool) (f : α → β)
    (xs : List α) : ((xs.filter p).map f).head? = (xs.find? p).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hp : p x <;> simp [hp,ih]

noncomputable def Machine.indexedFirst (query record : Machine) : Machine :=
  (Machine.indexedBatch (query.runWhen (record.compose Machine.frameEntry))).compose Machine.keepFrameContext

theorem Machine.runs_indexedFirst (query record : Machine) (n : ℕ) (context : Word)
    (p : Fin n → Bool) (f : Fin n → Word) (i : Fin n)
    (hq : ∀ j, query.runs (frameWord (List.replicate j.val true) context) [p j])
    (hr : ∀ j, p j = true → record.runs (frameWord (List.replicate j.val true) context) (f j))
    (hi : (List.finRange n).find? p = some i) :
    (Machine.indexedFirst query record).runs (frameWord (List.replicate n true) context) (f i) := by
  have hEntry (j : Fin n) (hj : p j = true) := Machine.runs_compose _ _ _ _ _ (hr j hj)
    (by simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry (f j))
  have h := Machine.runs_indexedBatch (query.runWhen (record.compose Machine.frameEntry)) n context
    (fun j => if p j then batchEntryWord (f j) else []) (fun j => Machine.runs_runWhen _ _ (hq j) (hEntry j))
  have hOut : (List.ofFn fun j => if p j then batchEntryWord (f j) else []).flatten =
      wordBatch (((List.finRange n).filter p).map f) := by
    rw [show (List.ofFn fun j => if p j then batchEntryWord (f j) else []) =
      (List.finRange n).map (fun j => if p j then batchEntryWord (f j) else []) by
        simp only [← List.ofFn_id,List.map_ofFn,Function.comp_def,id_eq]]
    rw [List.flatten_eq_flatMap,List.flatMap_map]
    simp only [id_eq]
    generalize List.finRange n = xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      unfold wordBatch at ih ⊢
      cases hp : p x <;> simp [List.flatMap_cons,hp,ih]
  rw [hOut] at h
  have hf := (find_filter_head p f (List.finRange n)).trans (congrArg (Option.map f) hi)
  cases he : ((List.finRange n).filter p).map f with
  | nil => simp [he] at hf
  | cons a as =>
    have ha : a = f i := by simpa [he] using hf
    subst a
    rw [he] at h
    exact Machine.runs_compose _ _ _ _ _ h
      (by simpa only [wordBatch,List.flatMap_cons,batchEntryWord,frameWord,List.append_assoc,List.cons_append] using
        Machine.runs_keepFrameContext (f i) (wordBatch as))

end BoundedWeights
