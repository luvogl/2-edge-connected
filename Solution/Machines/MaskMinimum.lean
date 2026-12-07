module

public import Solution.Machines.Framing
import Solution.Machines.BitFolds
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.CountedWords
import Solution.Machines.UnaryLookups

/-! Recognize the least selected label in a mask. -/

public section
set_option autoImplicit false
open Finset

namespace BoundedWeights

@[expose] def firstSelected {n : ℕ} (A : Finset (Fin n)) (e : Fin n) : Prop :=
  e ∈ A ∧ ¬ ∃ f ∈ A, f < e

noncomputable def Machine.firstSelectedBit : Machine :=
  Machine.bitAt.andQuery ((Machine.takeCountedPrefix.compose Machine.anyBit).negateBit)

theorem Machine.runs_firstSelectedBit {n : ℕ} (A : Finset (Fin n)) (e : Fin n)
    [Decidable (firstSelected A e)] :
    Machine.firstSelectedBit.runs (frameWord (List.replicate e.val true) (setWord A))
      [decide (firstSelected A e)] := by
  classical
  let w := setWord A
  let front := w.take e.val
  let rest := w.drop e.val
  have hw : w.length = n := List.length_ofFn
  have hl : front.length = e.val := List.length_take_of_le (hw.symm ▸ e.isLt.le)
  have hPrefix := Machine.runs_takeCountedPrefix front rest
  rw [hl,List.take_append_drop] at hPrefix
  have hSet : front.any id = decide (∃ f ∈ A, f < e) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,id_eq,decide_eq_true_eq]
    constructor
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨i,hi,hbit⟩ := List.mem_iff_getElem.mp hb
      have hie : i < e.val := hl ▸ hi
      let f : Fin n := ⟨i,hie.trans e.isLt⟩
      have hf := hbit
      simp only [front,List.getElem_take,w,setWord,List.getElem_ofFn] at hf
      exact ⟨f,of_decide_eq_true hf,hie⟩
    · rintro ⟨f,hf,hfe⟩
      have hi : f.val < front.length := hl.symm ▸ hfe
      refine ⟨front[f.val],List.getElem_mem hi,?_⟩
      simp only [front,List.getElem_take,w,setWord,List.getElem_ofFn,Fin.eta,decide_eq_true hf]
  have ha := Machine.runs_anyBit front
  rw [hSet] at ha
  have hNone := Machine.runs_negateBit _ (Machine.runs_compose _ _ _ _ _ hPrefix ha)
  have hBit := Machine.runs_bitAt w e.val (hw.symm ▸ e.isLt)
  simp only [w,setWord,List.getElem_ofFn,Fin.eta] at hBit
  have h := Machine.runs_andQuery _ _ hBit hNone
  have heq : (decide (e ∈ A) && !decide (∃ f ∈ A, f < e)) = decide (firstSelected A e) := by
    by_cases h₁ : e ∈ A <;> by_cases h₂ : ∃ f ∈ A, f < e <;> simp [firstSelected,h₁,h₂]
  rw [heq] at h
  exact h

end BoundedWeights
