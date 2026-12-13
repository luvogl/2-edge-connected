module

public import Model
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Linearity and order for the finite weighted lists used by the challenge. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace WeightedECSS

variable {α β : Type}

theorem mean_congr_support (l : Mix α) {f g : α → ℝ} (h : ∀ a ∈ l, f a.1 = g a.1) :
    mean l f = mean l g := by
  unfold mean
  rw [List.map_congr_left (fun a ha => congrArg ((a.2 : ℝ) * ·) (h a ha))]

theorem mean_mono_support (l : Mix α) {f g : α → ℝ}
    (hn : ∀ a ∈ l, 0 ≤ a.2) (h : ∀ a ∈ l, f a.1 ≤ g a.1) :
    mean l f ≤ mean l g := by
  induction l with
  | nil => simp [mean]
  | cons a l ih =>
    simp only [mean,List.map_cons,List.sum_cons]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (h a List.mem_cons_self) (by exact_mod_cast hn a List.mem_cons_self))
      (ih (fun a ha => hn a (List.mem_cons_of_mem _ ha)) (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem mean_add (l : Mix α) (f g : α → ℝ) :
    mean l (fun a => f a + g a) = mean l f + mean l g := by
  induction l with
  | nil => simp [mean]
  | cons a l ih =>
    simp only [mean,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem mean_sub (l : Mix α) (f g : α → ℝ) :
    mean l (fun a => f a - g a) = mean l f - mean l g := by
  induction l with
  | nil => simp [mean]
  | cons a l ih =>
    simp only [mean,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem mean_scale (l : Mix α) (f : α → ℝ) (c : ℝ) :
    mean l (fun a => c * f a) = c * mean l f := by
  induction l with
  | nil => simp [mean]
  | cons a l ih =>
    simp only [mean,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem mean_const (l : Mix α) (c : ℝ) : mean l (fun _ => c) = (↑(l.map Prod.snd).sum : ℝ) * c := by
  induction l with
  | nil => simp [mean]
  | cons a l ih =>
    simp only [mean,List.map_cons,List.sum_cons,Rat.cast_add] at ih ⊢
    rw [ih]
    ring

theorem mean_finset_sum (l : Mix α) (A : Finset β) (f : β → α → ℝ) :
    mean l (fun a => ∑ b ∈ A, f b a) = ∑ b ∈ A, mean l (f b) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [mean_const]
  | @insert b A hb ih =>
    simp_rw [sum_insert hb]
    rw [mean_add,ih]

end WeightedECSS
