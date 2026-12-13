module

public import Solution.Machines.Batch
public import Solution.Machines.Framing
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.SharedBatches
import Solution.Machines.WordTransforms
import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Map or take the Cartesian product of framed record lists. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

lemma ofFn_prod {A : Type} {m n : ℕ} (f : Fin m × Fin n → A) :
    List.ofFn (f ∘ finProdFinEquiv.symm) = (List.finRange m).flatMap
      (fun i => List.ofFn (fun j : Fin n => f (i,j))) := by
  rw [List.ofFn_mul,← List.ofFn_id]
  have hPair (i : Fin m) (j : Fin n) : (⟨i.val*n+j.val,by
    calc
      _ < (i.val+1)*n := by rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
      _ ≤ m*n := Nat.mul_le_mul_right _ i.isLt⟩ : Fin (m*n)) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    change _ = j.val+n*i.val
    ac_rfl
  simp only [List.flatMap_def,List.map_ofFn,Function.comp_def,hPair,Equiv.symm_apply_apply]
  rfl

noncomputable def Machine.mapRecords (m : Machine) : Machine := Machine.batch (m.compose Machine.frameEntry)

theorem Machine.runs_mapRecords (m : Machine) {A : Type} (xs : List A) (enc f : A → Word)
    (h : ∀ x ∈ xs, m.runs (enc x) (f x)) :
    (Machine.mapRecords m).runs (wordBatch (xs.map enc)) (wordBatch (xs.map f)) := by
  have hRun := Machine.runs_batch_map (m.compose Machine.frameEntry) xs enc (batchEntryWord ∘ f)
    (fun x hx => Machine.runs_compose _ _ _ _ _ (h x hx) (by
      simpa only [batchEntryWord,frameWord,List.append_nil,Function.comp_apply] using (Machine.runs_frameEntry (f x))))
  simpa only [Machine.mapRecords,wordBatch,List.flatMap_map,Function.comp_def] using hRun

private noncomputable def shareRecords : Machine :=
  let w := Machine.keepFrameContext
  let records := Machine.takeFramePayload.compose (Machine.mapRecords Machine.frameEntry)
  (w.pairOutput records).compose Machine.shareBatch

private lemma runs_shareRecords (w : Word) (xs : List Word) :
    shareRecords.runs (frameWord w (wordBatch xs)) (wordBatch (xs.map fun u => frameWord u w)) := by
  have hPre := Machine.runs_mapRecords Machine.frameEntry xs id batchEntryWord (fun x _ => by
    simpa only [batchEntryWord,frameWord,List.append_nil,id_eq] using (Machine.runs_frameEntry x))
  rw [List.map_id] at hPre
  have hCtx := Machine.runs_keepFrameContext w (wordBatch xs)
  have hXs := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload w (wordBatch xs)) hPre
  have hArgs := Machine.runs_pairOutput _ _ _ _ _ hCtx hXs
  have hShare := Machine.runs_shareBatch w (xs.map batchEntryWord)
  have hEq : sharedBatchWord w (xs.map batchEntryWord) = wordBatch (xs.map fun u => frameWord u w) := by
    simp only [sharedBatchWord,List.map_map,Function.comp_def,batchEntryWord,frameWord,List.append_assoc,
      List.cons_append]
  rw [hEq] at hShare
  exact Machine.runs_compose _ _ _ _ _ hArgs hShare

noncomputable def Machine.mapSharedRecords (m : Machine) : Machine := shareRecords.compose (Machine.batch m)

theorem Machine.runs_mapSharedRecords (m : Machine) (w : Word) {A : Type} (xs : List A) (enc f : A → Word)
    (h : ∀ x ∈ xs, m.runs (frameWord (enc x) w) (f x)) :
    (Machine.mapSharedRecords m).runs (frameWord w (wordBatch (xs.map enc))) (xs.flatMap f) := by
  have hr := Machine.runs_batch_map m xs (fun x => frameWord (enc x) w) f h
  have hStart := runs_shareRecords w (xs.map enc)
  simp only [List.map_map,Function.comp_def] at hStart
  exact Machine.runs_compose _ _ _ _ _ hStart hr

private noncomputable def productRow (m : Machine) : Machine := shareRecords.compose (Machine.mapRecords m)

private lemma runs_productRow (m : Machine) (x : Word) (ys : List Word) (f : Word → Word)
    (h : ∀ y ∈ ys, m.runs (frameWord y x) (f y)) :
    (productRow m).runs (frameWord x (wordBatch ys)) (wordBatch (ys.map f)) :=
  Machine.runs_compose _ _ _ _ _ (runs_shareRecords x ys)
    (Machine.runs_mapRecords m ys (fun y => frameWord y x) f h)

noncomputable def Machine.productRecords (m : Machine) : Machine :=
  Machine.swapFrame.compose (shareRecords.compose (Machine.batch (productRow m)))

theorem Machine.runs_productRecords (m : Machine) (xs ys : List Word) (f : Word → Word → Word)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, m.runs (frameWord y x) (f x y)) :
    (Machine.productRecords m).runs (frameWord (wordBatch xs) (wordBatch ys))
      (wordBatch (xs.flatMap fun x => ys.map (f x))) := by
  have hRows := Machine.runs_batch_map (productRow m) xs (fun x => frameWord x (wordBatch ys))
    (fun x => wordBatch (ys.map (f x))) (fun x hx => runs_productRow m x ys (f x) (h x hx))
  have hBatch : wordBatch (xs.flatMap fun x => ys.map (f x)) =
      xs.flatMap (fun x => wordBatch (ys.map (f x))) := by
    simp only [wordBatch,List.flatMap_assoc]
  rw [hBatch]
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_swapFrame (wordBatch xs) (wordBatch ys))
    (Machine.runs_compose _ _ _ _ _ (runs_shareRecords (wordBatch ys) xs) hRows)

theorem Machine.runs_productRecords_map (m : Machine) {A B : Type} (xs : List A) (ys : List B)
    (first : A → Word) (second : B → Word) (f : A → B → Word)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, m.runs (frameWord (second y) (first x)) (f x y)) :
    (Machine.productRecords m).runs (frameWord (wordBatch (xs.map first)) (wordBatch (ys.map second)))
      (wordBatch (xs.flatMap fun x => ys.map (f x))) := by
  have hRows := Machine.runs_mapSharedRecords (productRow m) (wordBatch (ys.map second)) xs first
    (fun x => wordBatch (ys.map (f x))) (fun x hx => by
      have hr := Machine.runs_mapSharedRecords (m.compose Machine.frameEntry) (first x) ys second
        (batchEntryWord ∘ f x) (fun y hy => Machine.runs_compose _ _ _ _ _ (h x hx y hy) (by
          simpa only [batchEntryWord,frameWord,List.append_nil,Function.comp_apply] using Machine.runs_frameEntry (f x y)))
      simpa only [productRow,Machine.mapSharedRecords,Machine.mapRecords,wordBatch,List.flatMap_map,Function.comp_def] using hr)
  have hBatch : wordBatch (xs.flatMap fun x => ys.map (f x)) =
      xs.flatMap (fun x => wordBatch (ys.map (f x))) := by simp only [wordBatch,List.flatMap_assoc]
  rw [hBatch]
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_swapFrame (wordBatch (xs.map first)) (wordBatch (ys.map second))) hRows

end WeightedECSS
