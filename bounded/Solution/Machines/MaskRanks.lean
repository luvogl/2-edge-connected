module

public import Solution.Machines.Framing
import Solution.Machines.Composition
import Solution.Machines.CountedWords
import Solution.Machines.FlagCounts
import Solution.Machines.WordTransforms
import Mathlib.Data.Finset.Sort

/-! Count selected labels and encode their positions in increasing label order. -/

public section
set_option autoImplicit false
open Finset

namespace BoundedWeights

lemma idxOf_eq_countP_of_sorted {α : Type} [LinearOrder α] [BEq α] [LawfulBEq α] {l : List α}
    (hs : l.Pairwise (· ≤ ·)) {x : α} (hx : x ∈ l) :
    l.idxOf x = l.countP (fun y => decide (y < x)) := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    obtain ⟨hHead,hTail⟩ := List.pairwise_cons.mp hs
    by_cases h : x = a
    · subst x
      have hNone : l.countP (fun y => decide (y < a)) = 0 := by
        rw [List.countP_eq_zero]
        exact fun y hy hlt => (not_lt_of_ge (hHead y hy)) (of_decide_eq_true hlt)
      simp [hNone]
    · have hMem : x ∈ l := (List.mem_cons.mp hx).resolve_left h
      have hlt : a < x := lt_of_le_of_ne (hHead x hMem) (Ne.symm h)
      simp only [List.idxOf_cons_ne _ (Ne.symm h),List.countP_cons,decide_eq_true hlt,ite_true,ih hTail hMem]

lemma filter_lt_index {α : Type} [LinearOrder α] (A : Finset α) (e : α) :
    (A.sort).countP (fun i => decide (i < e)) = (A.filter (· < e)).card := by
  rw [List.countP_eq_length_filter]
  rw [← Multiset.coe_card,← Multiset.filter_coe,A.sort_eq,← filter_val]
  rfl

private lemma sorted_idx_prefix {n : ℕ} (A : Finset (Fin n)) (e : Fin n) (he : e ∈ A) :
    ((setWord A).take e.val).countP id = (A.sort).idxOf e := by
  rw [idxOf_eq_countP_of_sorted (Finset.pairwise_sort _ _) ((Finset.mem_sort (· ≤ ·)).mpr he),filter_lt_index]
  classical
  let flags := ((setWord A).take e.val)
  let small := (List.finRange n).take e.val
  have hs : flags = small.map (fun i => decide (i ∈ A)) := by
    simp only [flags,setWord,List.ofFn_eq_map,← List.map_take,small]
  rw [show ((setWord A).take e.val) = flags from rfl,hs]
  simp only [List.countP_eq_length_filter,List.filter_map,List.length_map,Function.comp_def,id_eq]
  have hNodup : (small.filter (fun i => decide (i ∈ A))).Nodup :=
    ((List.nodup_finRange n).sublist (List.take_sublist ..)).filter _
  rw [← List.toFinset_card_of_nodup hNodup]
  congr 1
  ext i
  simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq,Finset.mem_filter]
  have hm : i ∈ small ↔ i < e := by
    change i ∈ (List.finRange n).take e.val ↔ i < e
    rw [List.mem_take_iff_idxOf_lt (List.mem_finRange i),List.idxOf_finRange]
    rfl
  rw [hm,and_comm]

/-- Return the rank of a selected label as a binary natural-number word. -/
noncomputable def Machine.maskRank : Machine := Machine.takeCountedPrefix.compose Machine.countFlags

theorem Machine.runs_maskPrefixCount (w : Word) (i : ℕ) (hi : i ≤ w.length) :
    Machine.maskRank.runs (frameWord (List.replicate i true) w) (natWord ((w.take i).countP id)) := by
  have h := Machine.runs_takeCountedPrefix (w.take i) (w.drop i)
  rw [List.length_take_of_le hi,List.take_append_drop] at h
  exact Machine.runs_compose _ _ _ _ _ h (Machine.runs_countFlags (w.take i))

theorem Machine.runs_maskRank {n : ℕ} (A : Finset (Fin n)) (e : Fin n) (he : e ∈ A) :
    Machine.maskRank.runs (frameWord (List.replicate e.val true) (setWord A))
      (natWord ((A.sort).idxOf e)) := by
  have h := Machine.runs_maskPrefixCount (setWord A) e.val (by simp [setWord])
  rwa [sorted_idx_prefix A e he] at h

/-- Write a true bit for each selected label, followed by a delimiter. -/
noncomputable def Machine.unaryMaskCount : Machine := Machine.mapWord (fun b => if b then [true] else []) [false]

theorem Machine.runs_unaryMaskCount (w : Word) :
    Machine.unaryMaskCount.runs w (List.replicate (w.countP id) true ++ [false]) := by
  have h : w.flatMap (fun b => if b then [true] else []) = List.replicate (w.countP id) true := by
    induction w with
    | nil => rfl
    | cons b w ih => cases b <;> simp [ih,List.replicate_succ]
  simpa only [Machine.unaryMaskCount,h] using Machine.runs_mapWord (fun b => if b then [true] else []) [false] w

lemma setWord_countP {n : ℕ} (A : Finset (Fin n)) : (setWord A).countP id = A.card := by
  simp only [setWord,List.ofFn_eq_map,List.countP_eq_length_filter,List.filter_map,List.length_map,Function.comp_def,id_eq]
  let l := (List.finRange n).filter fun i => decide (i ∈ A)
  change l.length = _
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext i
  simp

end BoundedWeights
