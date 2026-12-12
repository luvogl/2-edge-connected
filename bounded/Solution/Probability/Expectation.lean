module

public import Model

/-! Linearity of expectation for finite lists with real weights. -/

public section
noncomputable section
open Finset hiding expect
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable {α : Type}

lemma expect_add (w : List (α × ℝ)) (f g : α → ℝ) :
    expect w (fun s => f s + g s) = expect w f + expect w g := by
  simp only [expect, mul_add, List.sum_map_add]

lemma expect_mul_left (w : List (α × ℝ)) (c : ℝ) (f : α → ℝ) :
    expect w (fun s => c * f s) = c * expect w f := by
  unfold expect
  simpa only [mul_left_comm] using List.sum_map_mul_left w (fun p => p.2 * f p.1) c

lemma expect_sub (w : List (α × ℝ)) (f g : α → ℝ) :
    expect w (fun a => f a - g a) = expect w f - expect w g := by
  rw [show (fun a => f a - g a) = (fun a => f a + (-1 : ℝ) * g a) by
    funext a
    simp [sub_eq_add_neg]]
  rw [expect_add,expect_mul_left,neg_one_mul,sub_eq_add_neg]

lemma expect_congr (w : List (α × ℝ)) {f g : α → ℝ} (h : ∀ a ∈ w, f a.1 = g a.1) :
    expect w f = expect w g := by
  exact congrArg List.sum (List.map_congr_left fun a ha => by rw [h a ha])

lemma expect_mono (w : List (α × ℝ)) (hw : ∀ a ∈ w, 0 ≤ a.2) {f g : α → ℝ}
    (h : ∀ a ∈ w, f a.1 ≤ g a.1) : expect w f ≤ expect w g :=
  List.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (hw a ha)

lemma expect_nonneg (w : List (α × ℝ)) (hw : ∀ a ∈ w, 0 ≤ a.2) {f : α → ℝ}
    (h : ∀ a ∈ w, 0 ≤ f a.1) : 0 ≤ expect w f := by
  have hz := expect_mul_left w 0 (fun _ => 1)
  simp only [zero_mul] at hz
  rw [← hz]
  exact expect_mono w hw h

lemma expect_const (w : List (α × ℝ)) (hw : (w.map Prod.snd).sum = 1) (c : ℝ) :
    expect w (fun _ => c) = c := by
  have h₁ : expect w (fun _ => 1) = 1 := by simpa [expect] using hw
  calc
    _ = expect w (fun _ => c * 1) := by simp
    _ = _ := by rw [expect_mul_left, h₁, mul_one]

lemma expect_sq_le (w : List (α × ℝ)) (hw : ∀ a ∈ w, 0 ≤ a.2)
    (hmass : (w.map Prod.snd).sum = 1) (f : α → ℝ) :
    (expect w f)^2 ≤ expect w (fun s => (f s)^2) := by
  let μ := expect w f
  have hpos : 0 ≤ expect w (fun s => (f s - μ)^2) := expect_nonneg w hw fun _ _ => sq_nonneg _
  have he : (fun s => (f s - μ)^2) = (fun s => (f s)^2 + (-2*μ) * f s + μ^2) := by
    funext s
    ring
  rw [he, expect_add, expect_add, expect_mul_left, expect_const w hmass] at hpos
  change 0 ≤ expect w (fun s => (f s)^2) + (-2*μ) * μ + μ^2 at hpos
  linarith only [hpos]

lemma expect_finset_sum {ι : Type} (w : List (α × ℝ)) (S : Finset ι) (f : ι → α → ℝ) :
    expect w (fun s => ∑ i ∈ S, f i s) = ∑ i ∈ S, expect w (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using expect_mul_left w 0 (fun _ => 0)
  | @insert i S hi ih => simp only [sum_insert hi, expect_add, ih]

lemma expect_indicator (w : List (α × ℝ)) (p : α → Prop) [DecidablePred p] :
    expect w (fun x => if p x then 1 else 0) = ((w.filter fun a => p a.1).map Prod.snd).sum := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases h : p a.1 <;> simp [expect, h] at * <;> exact ih

end BoundedWeights
