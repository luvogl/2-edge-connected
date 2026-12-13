module

public import Solution.ThinSets.BagStates
public import Solution.Machines.WordQueries
import Solution.Machines.ComponentMasks
import Solution.Machines.Composition
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameOperations
import Solution.Machines.MaskOperations
import Solution.Machines.RecordProducts
import Solution.Machines.WordTransforms
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Enumerate bag masks and flags for a fixed bag width. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

private def emptyBagMask : Machine := Machine.mapWord (fun _ => [false]) []

private lemma runs_emptyBagMask (q : ℕ) :
    emptyBagMask.runs (List.replicate q true) (setWord (∅ : Finset (Fin q))) := by
  have h := Machine.runs_mapWord (fun _ => [false]) [] (List.replicate q true)
  simpa only [emptyBagMask,← List.map_eq_flatMap,List.map_replicate,List.append_nil,
    setWord,notMem_empty,decide_false,List.ofFn_const] using h

private def slotMasks : Machine :=
  let init := Machine.identityWord.pairOutput (Machine.identityWord.pairOutput (Machine.constantWord []))
  let singles := init.compose (Machine.indexedBatch (Machine.singletonMask.compose Machine.frameEntry))
  singles.concatOutput (emptyBagMask.compose Machine.frameEntry)

private lemma runs_slotMasks (q : ℕ) :
    slotMasks.runs (List.replicate q true)
      (wordBatch (List.ofFn fun i : Fin (q+1) => setWord (finSuccEquivLast i).toFinset)) := by
  let w := List.replicate q true
  have hInit := Machine.runs_pairOutput _ _ w _ _ (Machine.runs_identityWord w) (Machine.runs_pairOutput _ _ w _ _
    (Machine.runs_identityWord w) (Machine.runs_constantWord w []))
  have hSingles := Machine.runs_indexedBatch _ q (frameWord w []) (fun i => batchEntryWord (setWord ({i} : Finset (Fin q)))) (fun i =>
    Machine.runs_compose _ _ _ _ _ (Machine.runs_singletonMask i []) (by
      simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry (setWord ({i} : Finset (Fin q)))))
  have hEmpty := Machine.runs_compose _ _ _ _ _ (runs_emptyBagMask q) (by
    simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry (setWord (∅ : Finset (Fin q))))
  have hOut := Machine.runs_concatOutput _ _ w _ _ (Machine.runs_compose _ _ _ _ _ hInit hSingles) hEmpty
  rw [List.ofFn_succ',List.concat_eq_append]
  simpa only [slotMasks,finSuccEquivLast_castSucc,finSuccEquivLast_last,Option.toFinset_some,Option.toFinset_none,
    wordBatch,List.flatMap_def,List.map_append,List.map_cons,List.map_nil,List.flatten_append,List.flatten_cons,
    List.flatten_nil,List.append_nil,List.map_ofFn,Function.comp_def,batchEntryWord] using hOut

@[expose] def slotsMask {q b : ℕ} (f : Fin b → Option (Fin q)) : Finset (Fin q) :=
  BagState.indices (f,false)

lemma slotsMask_cons {q b : ℕ} (h : Option (Fin q)) (t : Fin b → Option (Fin q)) :
    slotsMask (Fin.cons h t) = h.toFinset ∪ slotsMask t := by
  ext i
  simp only [slotsMask,BagState.mem_indices,mem_union,Option.mem_toFinset,← Option.mem_def]
  constructor
  · rintro ⟨j,hj⟩
    refine Fin.cases ?_ (fun k hk => Or.inr ⟨k,hk⟩) j hj
    exact fun hi => Or.inl (by simpa only [Fin.cons_zero] using hi)
  · rintro (h' | ⟨j,hj⟩)
    · exact ⟨0,by simpa only [Fin.cons_zero] using h'⟩
    · exact ⟨j.succ,by simpa only [Fin.cons_succ] using hj⟩

@[expose] def maskList (q b : ℕ) : List Word :=
  List.ofFn fun i : Fin ((q+1)^b) => setWord (slotsMask (bagSlots q b i))

private lemma maskList_succ (q b : ℕ) :
    maskList q (b+1) = (List.ofFn fun d : Fin (q+1) => setWord (finSuccEquivLast d).toFinset).flatMap
      (fun x => (maskList q b).map (List.zipWith (· || ·) x)) := by
  unfold maskList
  rw [List.ofFn_congr (pow_succ' (q+1) b)]
  change List.ofFn ((fun z : Fin (q+1) × Fin ((q+1)^b) => setWord (slotsMask
    (Fin.cons (finSuccEquivLast z.1) (bagSlots q b z.2)))) ∘ finProdFinEquiv.symm) = _
  rw [ofFn_prod]
  simp only [List.flatMap_def,← List.ofFn_id,List.map_ofFn,Function.comp_def,id_eq,slotsMask_cons,
    show ∀ A B : Finset (Fin q), List.zipWith (· || ·) (setWord A) (setWord B) = setWord (A ∪ B) from
      fun A B => zipMasks_setWord _ A B _ (fun i => by simp [mem_union,Bool.decide_or])]

noncomputable def Machine.bagMasks : ℕ → Machine
  | 0 => emptyBagMask.compose Machine.frameEntry
  | b+1 => (slotMasks.pairOutput (Machine.bagMasks b)).compose
      (Machine.productRecords (Machine.swapFrame.compose (Machine.zipMasks (· || ·))))

theorem Machine.runs_bagMasks (q b : ℕ) :
    (Machine.bagMasks b).runs (List.replicate q true) (wordBatch (maskList q b)) := by
  induction b with
  | zero =>
    have h := Machine.runs_compose _ _ _ _ _ (runs_emptyBagMask q) (Machine.runs_frameEntry (setWord (∅ : Finset (Fin q))))
    have hMask : maskList q 0 = [setWord (∅ : Finset (Fin q))] := by
      unfold maskList
      rw [List.ofFn_congr (pow_zero (q+1))]
      simp [List.ofFn_succ,slotsMask,BagState.indices,Finset.univ_eq_empty]
    simpa only [Machine.bagMasks,hMask,wordBatch,List.flatMap_cons,List.flatMap_nil,List.append_nil,batchEntryWord,frameWord] using h
  | succ b ih =>
    let xs := List.ofFn fun d : Fin (q+1) => setWord (finSuccEquivLast d).toFinset
    let ys := maskList q b
    have hLen (w : Word) (hw : w ∈ xs ∨ w ∈ ys) : w.length = q := by
      rcases hw with hx | hy
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
        exact List.length_ofFn
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
        exact List.length_ofFn
    have hP := Machine.runs_productRecords (Machine.swapFrame.compose (Machine.zipMasks (· || ·))) xs ys
      (List.zipWith (· || ·)) (fun x hx y hy => Machine.runs_compose _ _ _ _ _ (Machine.runs_swapFrame y x)
        (Machine.runs_zipMasks _ x y ((hLen x (.inl hx)).trans (hLen y (.inr hy)).symm)))
    rw [← maskList_succ q b] at hP
    exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ (runs_slotMasks q) ih) hP

@[expose] def bagWord {q b : ℕ} (s : BagState q b) : Word :=
  frameWord (setWord s.indices) [s.2]

noncomputable def Machine.bagStates (b : ℕ) : Machine :=
  ((Machine.bagMasks b).pairOutput (Machine.constantWord (wordBatch [[false],[true]]))).compose
    (Machine.productRecords Machine.swapFrame)

theorem Machine.runs_bagStates (q b : ℕ) :
    (Machine.bagStates b).runs (List.replicate q true)
      (wordBatch (List.ofFn (bagWord ∘ bagStateCode q b))) := by
  have hProduct := Machine.runs_productRecords Machine.swapFrame (maskList q b) [[false],[true]]
    frameWord (fun x _ y _ => Machine.runs_swapFrame y x)
  have hList : List.ofFn (bagWord ∘ bagStateCode q b) =
      (maskList q b).flatMap fun x => [[false],[true]].map (frameWord x) := by
    change List.ofFn ((fun z : Fin ((q+1)^b) × Fin 2 => frameWord
      (setWord (slotsMask (bagSlots q b z.1))) [finTwoEquiv z.2]) ∘ finProdFinEquiv.symm) = _
    rw [ofFn_prod]
    simp only [maskList,List.flatMap_def,← List.ofFn_id,List.map_ofFn,Function.comp_def,id_eq]
    rfl
  rw [← hList] at hProduct
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_bagMasks q b)
    (Machine.runs_constantWord _ _)) hProduct

end WeightedECSS
