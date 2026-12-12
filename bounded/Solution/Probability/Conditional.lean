module

public import Model
import Solution.Probability.Expectation
import Solution.Probability.FiniteMean

/-! Average a list of conditional distributions against a distribution on states. -/

public section
noncomputable section
open Finset hiding expect
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable {α β γ : Type}

@[expose] def conditionalLaw (w : List (α × ℝ)) (L : α → Mix β) (outcome : β → γ) : List (γ × ℝ) :=
  w.flatMap fun d => (L d.1).map fun b => (outcome b.1,d.2*(b.2:ℝ))

lemma mem_conditionalLaw {w : List (α × ℝ)} {L : α → Mix β} {outcome : β → γ} {s : γ × ℝ} :
    s ∈ conditionalLaw w L outcome ↔ ∃ d ∈ w, ∃ b ∈ L d.1, (outcome b.1,d.2*(b.2:ℝ)) = s := by
  simp only [conditionalLaw,List.mem_flatMap,List.mem_map]

lemma expect_conditionalLaw (w : List (α × ℝ)) (L : α → Mix β) (outcome : β → γ) (f : γ → ℝ) :
    expect (conditionalLaw w L outcome) f = expect w (fun a => mean (L a) (fun b => f (outcome b))) := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    have h : expect ((L d.1).map fun b => (outcome b.1,d.2*(b.2:ℝ))) f =
        d.2 * mean (L d.1) (fun b => f (outcome b)) := by
      simpa only [expect,mean,List.map_map,Function.comp_def,mul_assoc] using
        List.sum_map_mul_left (L d.1) (fun b => (b.2:ℝ)*f (outcome b.1)) d.2
    change expect ((L d.1).map (fun b => (outcome b.1,d.2*(b.2:ℝ))) ++ conditionalLaw w L outcome) f =
      expect (d :: w) (fun a => mean (L a) (fun b => f (outcome b)))
    simp only [expect,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at h ih ⊢
    rw [h,ih]

lemma conditionalLaw_sum (w : List (α × ℝ)) (L : α → Mix β) (outcome : β → γ)
    (hw : (w.map Prod.snd).sum = 1) (hL : ∀ a, distribution (L a)) :
    ((conditionalLaw w L outcome).map Prod.snd).sum = 1 := by
  have h := expect_conditionalLaw w L outcome (fun _ => 1)
  simp_rw [mean_const _ (hL _) 1] at h
  simpa only [expect,mul_one,hw] using h

lemma exists_le_expect (w : List (α × ℝ)) (hw : ∀ a ∈ w, 0 ≤ a.2) (h1 : (w.map Prod.snd).sum = 1)
    (f : α → ℝ) : ∃ d ∈ w, f d.1 ≤ expect w f := by
  classical
  have hn : w.toFinset.Nonempty := by
    cases w with
    | nil => simp at h1
    | cons a w => exact ⟨a,List.mem_toFinset.mpr List.mem_cons_self⟩
  obtain ⟨d,hd,hmin⟩ := exists_min_image w.toFinset (fun d => f d.1) hn
  refine ⟨d,List.mem_toFinset.mp hd,?_⟩
  rw [← expect_const w h1 (f d.1)]
  exact expect_mono w hw fun a ha => hmin a (List.mem_toFinset.mpr ha)

end BoundedWeights
