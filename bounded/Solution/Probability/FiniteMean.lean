module

public import Model

/-! Linear estimates for finite rationally weighted means. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

variable {α : Type}

lemma mean_congr (w : Mix α) {f g : α → ℝ} (h : ∀ p ∈ w, f p.1 = g p.1) :
    mean w f = mean w g := by
  exact congrArg List.sum (List.map_congr_left fun p hp => by rw [h p hp])

lemma mean_mono (w : Mix α) {f g : α → ℝ} (hw : ∀ p ∈ w, 0 ≤ p.2)
    (hfg : ∀ p ∈ w, f p.1 ≤ g p.1) : mean w f ≤ mean w g := by
  exact List.sum_le_sum fun p hp =>
    mul_le_mul_of_nonneg_left (hfg p hp) (by exact_mod_cast hw p hp)

lemma mean_add (w : Mix α) (f g : α → ℝ) :
    mean w (fun a => f a + g a) = mean w f + mean w g := by
  simp only [mean, mul_add, List.sum_map_add]

lemma mean_mul_left (w : Mix α) (c : ℝ) (f : α → ℝ) :
    mean w (fun a => c * f a) = c * mean w f := by
  unfold mean
  simpa only [mul_left_comm] using List.sum_map_mul_left w (fun p => (p.2 : ℝ) * f p.1) c

lemma mean_sub (w : Mix α) (f g : α → ℝ) :
    mean w (fun a => f a - g a) = mean w f - mean w g := by
  rw [show (fun a => f a - g a) = (fun a => f a + (-1 : ℝ) * g a) by
    funext a
    simp [sub_eq_add_neg]]
  rw [mean_add, mean_mul_left, neg_one_mul, sub_eq_add_neg]

lemma mean_const (w : Mix α) (hw : distribution w) (c : ℝ) :
    mean w (fun _ => c) = c := by
  have hsum (v : Mix α) : mean v (fun _ => 1) = ((v.map Prod.snd).sum : ℝ) := by
    induction v with
    | nil => simp [mean]
    | cons p ps ih =>
      simp only [mean, List.map_cons, List.sum_cons, mul_one, Rat.cast_add] at ih ⊢
      rw [ih]
  calc
    mean w (fun _ => c) = mean w (fun _ => c * 1) := by simp
    _ = c := by rw [mean_mul_left, hsum, hw.2, Rat.cast_one, mul_one]

lemma mean_sum {ι : Type} (w : Mix α) (A : Finset ι) (f : ι → α → ℝ) :
    mean w (fun a => ∑ i ∈ A, f i a) = ∑ i ∈ A, mean w (f i) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    suffices mean w (fun _ => 0) = 0 by simpa using this
    simpa using (mean_mul_left w 0 (fun _ => 0))
  | @insert i A hi ih => simp only [sum_insert hi, mean_add, ih]

lemma exists_le_mean (w : Mix α) (hw : distribution w) (f : α → ℝ) :
    ∃ d ∈ w, f d.1 ≤ mean w f := by
  classical
  have hn : w.toFinset.Nonempty := by
    cases w with
    | nil => simp [distribution] at hw
    | cons d ds => exact ⟨d, List.mem_toFinset.mpr List.mem_cons_self⟩
  obtain ⟨d, hd, hmin⟩ := exists_min_image w.toFinset (fun p => f p.1) hn
  refine ⟨d, List.mem_toFinset.mp hd, ?_⟩
  rw [← mean_const w hw (f d.1)]
  exact mean_mono w hw.1 fun p hp => hmin p (List.mem_toFinset.mpr hp)

end BoundedWeights
