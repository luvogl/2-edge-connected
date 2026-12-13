module

public import Model
public import Solution.Machines.CountedWords
import Mathlib.Tactic

/-! Prefix and suffix identities for table and mask encodings. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

lemma ofFn_addCases {A : Type} {m n : ℕ} (f : Fin (m+n) → A) :
    List.ofFn f = List.ofFn (fun i : Fin m => f (i.castAdd n)) ++ List.ofFn (fun j : Fin n => f (j.natAdd m)) := by
  rw [← List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [Fin.append_left]
  · intro j
    rw [Fin.append_right]

lemma ofFn_lastCases {A : Type} {n : ℕ} (f : Fin (n+1) → A) :
    List.ofFn f = List.ofFn (fun i : Fin n => f i.castSucc) ++ [f (Fin.last n)] := by
  rw [ofFn_addCases]
  congr

lemma setWord_without_last {n : ℕ} (S : Finset (Fin (n+1))) :
    setWord S = setWord (Finset.univ.filter fun i : Fin n => i.castSucc ∈ S) ++ [decide (Fin.last n ∈ S)] := by
  rw [setWord,ofFn_lastCases]
  congr 1
  unfold setWord
  apply congrArg List.ofFn
  funext i
  exact decide_eq_decide.mpr (by simp)

theorem Machine.runs_takeMaskPrefix {n : ℕ} (S : Finset (Fin (n+1))) :
    Machine.runs Machine.takeCountedPrefix (frameWord (List.replicate n true) (setWord S))
      (setWord (Finset.univ.filter fun i : Fin n => i.castSucc ∈ S)) := by
  have h := Machine.runs_takeCountedPrefix (setWord (Finset.univ.filter fun i : Fin n => i.castSucc ∈ S))
    [decide (Fin.last n ∈ S)]
  rw [← setWord_without_last S] at h
  simpa only [setWord,List.length_ofFn] using h

end WeightedECSS
