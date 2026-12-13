module

public import Solution.Optimization.PriceIntegral
import Mathlib.Tactic

/-! Add interval boundaries to a price grid while preserving the integral
of a function that is constant on the original half-open intervals. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace PriceIntegral

@[expose] def rectangles (S : Finset ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ w ∈ S, (w - previous S 0 w) * f (previous S 0 w)

theorem previous_nonneg (S : Finset ℝ) (w : ℝ) : 0 ≤ previous S 0 w :=
  lo_le_previous S 0 w

theorem previous_mem (S : Finset ℝ) (w : ℝ) : previous S 0 w = 0 ∨ previous S 0 w ∈ S := by
  rw [previous_eq_max]
  rcases mem_insert.mp (max'_mem (insert 0 (S.filter (· < w))) (insert_nonempty _ _)) with h | h
  · exact Or.inl h
  · exact Or.inr (mem_filter.mp h).1

theorem previous_lt (S : Finset ℝ) {w : ℝ} (hw : 0 < w) : previous S 0 w < w := by
  rw [previous_eq_max]
  rcases mem_insert.mp (max'_mem (insert 0 (S.filter (· < w))) (insert_nonempty _ _)) with h | h
  · simpa only [h] using hw
  · exact (mem_filter.mp h).2

theorem no_price_between (S : Finset ℝ) {p w : ℝ} (hp : p ∈ S) (hw : p < w) :
    p ≤ previous S 0 w :=
  le_previous_of_mem hp hw

theorem sum_widths_between (S : Finset ℝ) (hS : ∀ w ∈ S, 0 ≤ w) {lo hi : ℝ}
    (hlo : lo = 0 ∨ lo ∈ S) (hhi : hi ∈ S) (hle : lo ≤ hi) :
    (∑ w ∈ S, if previous S 0 w ∈ Set.Ico lo hi then w - previous S 0 w else 0) = hi - lo := by
  have he (w : ℝ) :
      (if previous S 0 w ∈ Set.Ico lo hi then w - previous S 0 w else 0) =
      (if previous S 0 w < hi then w - previous S 0 w else 0) -
        (if previous S 0 w < lo then w - previous S 0 w else 0) := by
    by_cases h₁ : previous S 0 w < hi <;> by_cases h₂ : previous S 0 w < lo
    · simp [Set.mem_Ico,h₁,h₂,not_le.mpr h₂]
    · simp [Set.mem_Ico,h₁,h₂,le_of_not_gt h₂]
    · exact (h₁ (h₂.trans_le hle)).elim
    · simp [Set.mem_Ico,h₁,h₂]
  simp_rw [he,sum_sub_distrib,sum_widths_to S hS hhi]
  rcases hlo with rfl | hlo
  · simp [not_lt.mpr (previous_nonneg S _)]
  · rw [sum_widths_to S hS hlo]

theorem rectangles_mono {S : Finset ℝ} {f g : ℝ → ℝ} (hS : ∀ w ∈ S, 0 ≤ w)
    (h : ∀ t, f t ≤ g t) : rectangles S f ≤ rectangles S g := by
  exact sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr (previous_le S (hS w hw)))

theorem rectangles_coarsen {S T : Finset ℝ} {f : ℝ → ℝ} (hST : S ⊆ T)
    (hT : ∀ w ∈ T, 0 ≤ w)
    (hconst : ∀ w ∈ S, ∀ t ∈ Set.Ico (previous S 0 w) w, f t = f (previous S 0 w))
    (hzero : ∀ t, 0 ≤ t → (∀ w ∈ S, w ≤ t) → f t = 0) :
    rectangles T f = rectangles S f := by
  classical
  have hreconstruct (t : ℝ) (ht : 0 ≤ t) :
      f t = ∑ w ∈ S, if t ∈ Set.Ico (previous S 0 w) w then f (previous S 0 w) else 0 := by
    by_cases h : ∃ w ∈ S, t < w
    · obtain ⟨w,hw,hgt⟩ := h
      let S' := S.filter (t < ·)
      let u := S'.min' ⟨w,mem_filter.mpr ⟨hw,hgt⟩⟩
      obtain ⟨hu,hut⟩ := mem_filter.mp (min'_mem S' (H := ⟨w,mem_filter.mpr ⟨hw,hgt⟩⟩))
      have hu₀ : previous S 0 u ≤ t := by
        rw [previous_eq_max]
        apply max'_le
        intro v hv
        rcases mem_insert.mp hv with rfl | hv
        · exact ht
        · obtain ⟨hv,hvu⟩ := mem_filter.mp hv
          by_contra! hvt
          exact (not_le_of_gt hvu) (min'_le S' v (mem_filter.mpr ⟨hv,hvt⟩))
      have huniq (v : ℝ) (hv : v ∈ S) (hvt : t ∈ Set.Ico (previous S 0 v) v) : v = u := by
        have hle : u ≤ v := min'_le S' v (mem_filter.mpr ⟨hv,hvt.2⟩)
        by_contra hne
        have hlt : u < v := lt_of_le_of_ne hle (Ne.symm hne)
        exact (not_lt_of_ge ((le_previous_of_mem (lo := 0) hu hlt).trans hvt.1)) hut
      rw [sum_eq_single u]
      · rw [ite_eq_left (show t ∈ Set.Ico (previous S 0 u) u from ⟨hu₀,hut⟩)]
        exact hconst u hu t ⟨hu₀,hut⟩
      · exact fun v hv hne => ite_eq_right (fun ht => hne (huniq v hv ht))
      · exact fun hn => False.elim (hn hu)
    · rw [hzero t ht (fun w hw => not_lt.mp (fun htw => h ⟨w,hw,htw⟩))]
      symm
      exact sum_eq_zero fun w hw => ite_eq_right (fun ht => h ⟨w,hw,ht.2⟩)
  unfold rectangles
  calc
    _ = ∑ w ∈ T, ∑ u ∈ S,
        if previous T 0 w ∈ Set.Ico (previous S 0 u) u then
          (w - previous T 0 w) * f (previous S 0 u) else 0 := by
      apply sum_congr rfl
      intro w _
      rw [hreconstruct _ (previous_nonneg T w),mul_sum]
      exact sum_congr rfl fun u _ => by split <;> simp_all
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro u hu
      rw [← sum_widths_between T hT ((previous_mem S u).imp_right (fun h => hST h))
        (hST hu) (previous_le S (hT u (hST hu))),sum_mul]
      exact sum_congr rfl fun w _ => by split <;> simp_all

theorem rectangles_const_mul (S : Finset ℝ) (f : ℝ → ℝ) (c : ℝ) :
    rectangles S (fun t => c * f t) = c * rectangles S f := by
  unfold rectangles
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem rectangles_add (S : Finset ℝ) (f g : ℝ → ℝ) :
    rectangles S (fun t => f t + g t) = rectangles S f + rectangles S g := by
  simp only [rectangles,mul_add,sum_add_distrib]

theorem rectangles_sub (S : Finset ℝ) (f g : ℝ → ℝ) :
    rectangles S (fun t => f t - g t) = rectangles S f - rectangles S g := by
  simp only [rectangles,mul_sub,sum_sub_distrib]

theorem previous_scale (S : Finset ℝ) {k : ℝ} (hk : 0 < k) (v : ℝ) :
    previous (S.image (fun w => k*w)) 0 (k*v) = k * previous S 0 v := by
  apply le_antisymm
  · rw [previous_eq_max]
    apply max'_le
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact mul_nonneg hk.le (previous_nonneg S v)
    · obtain ⟨hm,hgt⟩ := mem_filter.mp hp
      obtain ⟨q,hq,he⟩ := mem_image.mp hm
      rw [← he] at hgt ⊢
      exact mul_le_mul_of_nonneg_left (le_previous_of_mem hq ((mul_lt_mul_iff_right₀ hk).mp hgt)) hk.le
  · rw [previous_eq_max]
    obtain ⟨p,hp,he⟩ : ∃ p ∈ insert 0 (S.filter (· < v)), p = (insert 0 (S.filter (· < v))).max' _ :=
      ⟨_,max'_mem _ (insert_nonempty _ _),rfl⟩
    rw [← he]
    rcases mem_insert.mp hp with rfl | hp
    · simpa only [mul_zero] using previous_nonneg (S.image fun p => k*p) (k*v)
    · exact le_previous_of_mem (mem_image_of_mem (fun p => k*p) (mem_filter.mp hp).1)
        ((mul_lt_mul_iff_right₀ hk).mpr (mem_filter.mp hp).2)

theorem rectangles_scale (S : Finset ℝ) {k : ℝ} (hk : 0 < k) (f : ℝ → ℝ) :
    rectangles (S.image (fun w => k*w)) (fun t => f (t/k)) = k * rectangles S f := by
  unfold rectangles
  rw [sum_image (fun _ _ _ _ h => mul_left_cancel₀ hk.ne' h),mul_sum]
  apply sum_congr rfl
  intro w _
  rw [previous_scale S hk]
  dsimp only
  rw [mul_div_cancel_left₀ _ hk.ne']
  ring

end PriceIntegral
end WeightedECSS
