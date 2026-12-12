module

public import Solution.Machines.MaskOperations
import Solution.Machines.BitFolds
import Solution.Machines.Composition

/-! Build bit-valued tests for two masks of the same length. -/

public section
set_option autoImplicit false
open Finset

namespace BoundedWeights

noncomputable def Machine.testMasks (p : Bool → Bool → Bool) : Machine :=
  (Machine.zipMasks p).compose Machine.allBits

theorem Machine.runs_testMasks {n : ℕ} (p : Bool → Bool → Bool) (a b : Finset (Fin n)) :
    (Machine.testMasks p).runs (frameWord (setWord a) (setWord b))
      [decide (∀ i : Fin n, p (decide (i ∈ a)) (decide (i ∈ b)) = true)] := by
  classical
  have hz : List.zipWith p (setWord a) (setWord b) = List.ofFn (fun i : Fin n => p (decide (i ∈ a)) (decide (i ∈ b))) := by
    apply List.ext_getElem
    · simp [setWord]
    · intro i hi hj
      simp only [setWord,List.getElem_zipWith,List.getElem_ofFn]
  have h := Machine.runs_zipMasks p (setWord a) (setWord b) (by simp only [setWord,List.length_ofFn])
  have ha := Machine.runs_allBits (List.zipWith p (setWord a) (setWord b))
  have hflag : (List.zipWith p (setWord a) (setWord b)).all id =
      decide (∀ i : Fin n, p (decide (i ∈ a)) (decide (i ∈ b)) = true) := by
    apply Bool.eq_iff_iff.mpr
    rw [hz,List.all_eq_true]
    simp only [List.mem_ofFn,decide_eq_true_eq,id_eq]
    exact ⟨fun hh i => hh _ ⟨i,rfl⟩,fun hh x hx => by obtain ⟨i,rfl⟩ := hx; exact hh i⟩
  rw [hflag] at ha
  exact Machine.runs_compose _ _ _ _ _ h ha

noncomputable def Machine.equalMasks : Machine := Machine.testMasks (· == ·)

theorem Machine.runs_equalMasks {n : ℕ} (a b : Finset (Fin n)) :
    Machine.equalMasks.runs (frameWord (setWord a) (setWord b)) [decide (a = b)] := by
  classical
  have h := Machine.runs_testMasks (· == ·) a b
  have he : (∀ i : Fin n, (decide (i ∈ a) == decide (i ∈ b)) = true) ↔ a = b := by
    simp only [beq_iff_eq,decide_eq_decide]
    exact ⟨Finset.ext,fun he i => he ▸ Iff.rfl⟩
  simpa only [Machine.equalMasks,he] using h

noncomputable def Machine.subsetMask : Machine := Machine.testMasks (fun x y => !x || y)

theorem Machine.runs_subsetMask {n : ℕ} (a b : Finset (Fin n)) :
    Machine.subsetMask.runs (frameWord (setWord a) (setWord b)) [decide (a ⊆ b)] := by
  classical
  have h := Machine.runs_testMasks (fun x y => !x || y) a b
  have he : (∀ i : Fin n, (!decide (i ∈ a) || decide (i ∈ b)) = true) ↔ a ⊆ b := by
    simp only [Bool.or_eq_true,not_decide_eq_true,decide_eq_true_eq,or_iff_not_imp_left,not_not]
    rfl
  simpa only [Machine.subsetMask,he] using h

noncomputable def Machine.disjointMasks : Machine := Machine.testMasks (fun x y => !(x && y))

theorem Machine.runs_disjointMasks {n : ℕ} (a b : Finset (Fin n)) :
    Machine.disjointMasks.runs (frameWord (setWord a) (setWord b)) [decide (Disjoint a b)] := by
  classical
  have h := Machine.runs_testMasks (fun x y => !(x && y)) a b
  have he : (∀ i : Fin n, (!(decide (i ∈ a) && decide (i ∈ b))) = true) ↔ Disjoint a b := by
    simp only [Bool.not_eq_true',Bool.and_eq_false_imp,decide_eq_false_iff_not,decide_eq_true_eq,disjoint_left]
  simpa only [Machine.disjointMasks,he] using h

end BoundedWeights
