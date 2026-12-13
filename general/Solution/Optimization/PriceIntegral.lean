module

public import Model
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rectangle sums over the distinct prices of a finite label set. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

namespace PriceIntegral

/-- The lower endpoint of the interval ending at `w`, with default `lo`. -/
@[expose] def previous (S : Finset ℝ) (lo w : ℝ) : ℝ :=
  sSup {v | v = lo ∨ (v ∈ S ∧ v < w)}

theorem previous_eq_max (S : Finset ℝ) (lo w : ℝ) :
    previous S lo w = (insert lo (S.filter (· < w))).max' (insert_nonempty _ _) := by
  have he : {v | v = lo ∨ (v ∈ S ∧ v < w)} =
      (↑(insert lo (S.filter (· < w))) : Set ℝ) := by
    ext v
    simp
  unfold previous
  rw [he]
  exact ((Finset.isGreatest_max' _ _).csSup_eq)

theorem le_previous_of_mem {S : Finset ℝ} {a lo w : ℝ} (ha : a ∈ S) (haw : a < w) :
    a ≤ previous S lo w := by
  rw [previous_eq_max]
  exact le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨ha,haw⟩))

theorem lo_le_previous (S : Finset ℝ) (lo w : ℝ) : lo ≤ previous S lo w := by
  rw [previous_eq_max]
  exact le_max' _ _ (mem_insert_self _ _)

theorem previous_le (S : Finset ℝ) {lo w : ℝ} (h : lo ≤ w) :
    previous S lo w ≤ w := by
  rw [previous_eq_max]
  apply max'_le
  intro v hv
  rcases mem_insert.mp hv with rfl | hv
  · exact h
  · exact (mem_filter.mp hv).2.le

private theorem previous_insert_of_le (S : Finset ℝ) {lo w v : ℝ} (h : w ≤ v) :
    previous (insert v S) lo w = previous S lo w := by
  unfold previous
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq, mem_insert]
  constructor
  · rintro (rfl | ⟨rfl | hiS,hiw⟩)
    · exact Or.inl rfl
    · exact (h.not_gt hiw).elim
    · exact Or.inr ⟨hiS,hiw⟩
  · exact fun hi => hi.imp_right fun h' => ⟨Or.inr h'.1,h'.2⟩

private theorem sum_widths (S : Finset ℝ) (hn : ∀ w ∈ S, 0 ≤ w) :
    (∑ w ∈ S, (w - previous S 0 w)) = (insert 0 S).max' (insert_nonempty _ _) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert v S hmax ih =>
    have hv : v ∉ S := fun h => (hmax v h).false
    have hvn := hn v (mem_insert_self _ _)
    have hprevious : previous (insert v S) 0 v = (insert 0 S).max' (insert_nonempty _ _) := by
      rw [previous_insert_of_le S le_rfl, previous_eq_max, filter_eq_self.mpr hmax]
    have hmax' : (insert 0 (insert v S)).max' (insert_nonempty _ _) = v := by
      apply le_antisymm
      · apply max'_le
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact hvn
        rcases mem_insert.mp hw with rfl | hw
        · exact le_rfl
        · exact (hmax w hw).le
      · exact le_max' _ _ (mem_insert_of_mem (mem_insert_self _ _))
    rw [sum_insert hv, hprevious, hmax']
    rw [← ih (fun w hw => hn w (mem_insert_of_mem hw))]
    have hs : (∑ w ∈ S, (w - previous (insert v S) 0 w)) =
        ∑ w ∈ S, (w - previous S 0 w) :=
      sum_congr rfl fun w hw => by rw [previous_insert_of_le S (hmax w hw).le]
    rw [hs]
    ring

theorem sum_widths_to (S : Finset ℝ) (hn : ∀ w ∈ S, 0 ≤ w) {p : ℝ}
    (hp : p ∈ S) :
    (∑ w ∈ S, if previous S 0 w < p then w - previous S 0 w else 0) = p := by
  let W := S.filter (· ≤ p)
  have he : (∑ w ∈ S, if previous S 0 w < p then w - previous S 0 w else 0) =
      ∑ w ∈ W, (w - previous W 0 w) := by
    rw [show W = S.filter (· ≤ p) from rfl, sum_filter]
    apply sum_congr rfl
    intro w hw
    by_cases hwp : w ≤ p
    · have hprev : previous W 0 w = previous S 0 w := by
        unfold previous
        congr 1
        ext t
        simp only [Set.mem_ofPred_eq, W, mem_filter]
        constructor
        · exact fun hh => hh.imp_right (fun ht => ⟨ht.1.1,ht.2⟩)
        · exact fun hh => hh.imp_right (fun ht => ⟨⟨ht.1,ht.2.le.trans hwp⟩,ht.2⟩)
      rw [ite_eq_left hwp, hprev]
      by_cases hprev' : previous S 0 w < p
      · rw [ite_eq_left hprev']
      · rw [ite_eq_right hprev']
        have hle := previous_le S (hn w hw)
        linarith
    · have hprev := le_previous_of_mem (lo := 0) hp (lt_of_not_ge hwp)
      simp [hwp, not_lt.mpr hprev]
  rw [he, sum_widths W (fun w hw => hn w (mem_filter.mp hw).1)]
  apply le_antisymm
  · apply max'_le
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact hn p hp
    · exact (mem_filter.mp hw).2
  · exact le_max' (insert 0 W) p (mem_insert_of_mem (mem_filter.mpr ⟨hp,le_rfl⟩))

/-- The weighted sum is the integral of the unprocessed mass over price intervals. -/
theorem sum_price_mul {ι : Type} (A : Finset ι) (d x : ι → ℝ)
    (S : Finset ℝ) (hS : ∀ w ∈ S, 0 ≤ w) (hA : ∀ e ∈ A, d e ∈ S) :
    (∑ e ∈ A, d e * x e) =
      ∑ w ∈ S, (w - previous S 0 w) * ∑ e ∈ A.filter (fun e => previous S 0 w < d e), x e := by
  classical
  simp only [sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  calc
    d e * x e =
        (∑ w ∈ S, if previous S 0 w < d e then w - previous S 0 w else 0) * x e :=
      congrArg (· * x e) (sum_widths_to S hS (hA e he)).symm
    _ = _ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro w _
      split <;> simp_all

end PriceIntegral

namespace Graph

theorem prevPrice_eq_previous (G : Graph) (lo w : ℝ) :
    G.prevPrice lo w = PriceIntegral.previous G.priceSteps lo w := rfl

theorem priceSteps_nonneg (G : Graph) : ∀ w ∈ G.priceSteps, 0 ≤ w := by
  intro w hw
  obtain ⟨e,_,rfl⟩ := mem_image.mp hw
  exact_mod_cast G.nonneg e

theorem priceIntegral_sum_spend (G : Graph) (A : Edges G) (x : Point G) :
    G.priceIntegral (fun t => G.mass x (A.filter fun e => t < (G.c e : ℝ))) = G.spend x A :=
  (PriceIntegral.sum_price_mul A (fun e => (G.c e : ℝ)) x G.priceSteps G.priceSteps_nonneg
    (fun e _ => mem_image_of_mem _ (mem_univ e))).symm

end Graph
end WeightedECSS
