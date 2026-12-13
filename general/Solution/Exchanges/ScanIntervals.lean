module

public import Solution.Exchanges.BadParts
public import Solution.Exchanges.Scans
public import Solution.Optimization.PriceGrid
import Mathlib.Tactic

/-! Scan intervals are integrated on the common refinement by their
upper endpoints and the original price steps. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph

variable (G : Graph)

@[expose] def samePrices (s t : ℝ) : Prop :=
  ∀ e : E G, ((G.c e : ℝ) ≤ s ↔ (G.c e : ℝ) ≤ t)

theorem cheapArcs_eq_of_samePrices {s t : ℝ} (h : G.samePrices s t) (D : Arcs G) :
    G.cheapArcs D s = G.cheapArcs D t := by
  ext a
  simp only [cheapArcs,mem_filter]
  exact and_congr_right (fun _ => h a.1)

theorem badParts_eq_of_samePrices {s t : ℝ} (h : G.samePrices s t)
    (D : Arcs G) (w : Mix (Arcs G)) (γ : ℝ) :
    G.badParts D w γ s = G.badParts D w γ t := by
  ext S
  simp only [badParts,touched,priceParts,mem_filter,G.cheapArcs_eq_of_samePrices h]

theorem samePrices_of_no_price {s t : ℝ} (hst : s ≤ t)
    (h : ∀ p ∈ G.priceSteps, s < p → t < p) : G.samePrices s t := by
  intro e
  constructor
  · exact fun hp => hp.trans hst
  · intro hp
    by_contra! hno
    exact (h _ (mem_image_of_mem _ (mem_univ e)) hno).not_ge hp

theorem samePrices_on_priceStep {w t : ℝ} (ht : t ∈ Set.Ico (G.prevPrice 0 w) w) :
    G.samePrices (G.prevPrice 0 w) t := by
  apply G.samePrices_of_no_price ht.1
  intro p hp hsp
  by_contra! hpt
  exact hsp.not_ge (PriceIntegral.le_previous_of_mem hp (hpt.trans_lt ht.2))

theorem samePrices_after_priceSteps {s t : ℝ}
    (hs : ∀ w ∈ G.priceSteps, w ≤ s) (ht : ∀ w ∈ G.priceSteps, w ≤ t) :
    G.samePrices s t := by
  intro e
  exact iff_of_true (hs _ (mem_image_of_mem _ (mem_univ e))) (ht _ (mem_image_of_mem _ (mem_univ e)))

theorem priceLength_rectangles (T : Finset ℝ) (hT : ∀ w ∈ T, 0 ≤ w)
    (hGT : G.priceSteps ⊆ T) {lo hi : ℝ} (hlo : lo ∈ T) (hhi : hi ∈ T) (hlohi : lo ≤ hi)
    (P : ℝ → Prop) (hP : ∀ s t, G.samePrices s t → (P s ↔ P t)) :
    G.priceLength lo hi P = PriceIntegral.rectangles T
      (fun t => if t ∈ Set.Ico lo hi ∧ P t then 1 else 0) := by
  classical
  let W := (insert hi G.priceSteps).filter (fun w => lo < w ∧ w ≤ hi)
  let S := insert lo W
  let f : ℝ → ℝ := fun t => if t ∈ Set.Ico lo hi ∧ P t then 1 else 0
  have hW (w : ℝ) (hw : w ∈ W) := (mem_filter.mp hw).2
  have hST : S ⊆ T := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact hlo
    · exact (mem_insert.mp (mem_filter.mp hw).1).elim (fun h => h ▸ hhi) (fun h => hGT h)
  have hlo' : lo ∉ W := fun hw => (lt_irrefl lo) (hW lo hw).1
  have hhi' : hi ∈ S := by
    rcases hlohi.eq_or_lt with he | hlt
    · exact mem_insert.mpr (Or.inl he.symm)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_insert_self _ _,hlt,le_rfl⟩))
  have hprev (w : ℝ) (hw : w ∈ W) :
      PriceIntegral.previous S 0 w = G.prevPrice lo w := by
    rw [G.prevPrice_eq_previous]
    apply le_antisymm
    · rw [PriceIntegral.previous_eq_max]
      apply max'_le
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact (hT lo hlo).trans (PriceIntegral.lo_le_previous _ _ _)
      obtain ⟨hv,hvw⟩ := mem_filter.mp hv
      rcases mem_insert.mp hv with rfl | hv
      · exact PriceIntegral.lo_le_previous _ _ _
      rcases mem_insert.mp (mem_filter.mp hv).1 with rfl | hv
      · exact ((hW w hw).2.not_gt hvw).elim
      · exact PriceIntegral.le_previous_of_mem hv hvw
    · rw [PriceIntegral.previous_eq_max]
      apply max'_le
      intro v hv
      have hlo' := PriceIntegral.le_previous_of_mem (lo := 0)
        (mem_insert_self lo W) (hW w hw).1
      rcases mem_insert.mp hv with rfl | hv
      · exact hlo'
      obtain ⟨hv,hvw⟩ := mem_filter.mp hv
      by_cases hlv : lo < v
      · apply PriceIntegral.le_previous_of_mem _ hvw
        exact mem_insert_of_mem (mem_filter.mpr ⟨mem_insert_of_mem hv,hlv,
          hvw.le.trans (hW w hw).2⟩)
      · exact (le_of_not_gt hlv).trans hlo'
  change G.priceLength lo hi P = PriceIntegral.rectangles T f
  rw [PriceIntegral.rectangles_coarsen hST hT]
  · unfold PriceIntegral.rectangles
    rw [sum_insert hlo']
    have hlo_zero : (lo - PriceIntegral.previous S 0 lo) * f (PriceIntegral.previous S 0 lo) = 0 := by
      have hp := PriceIntegral.previous_le S (hT lo hlo)
      rcases hp.eq_or_lt with h | h
      · simp [h]
      · simp [f,Set.mem_Ico,not_le.mpr h]
    rw [hlo_zero,zero_add]
    change (∑ w ∈ W, if P (G.prevPrice lo w) then w - G.prevPrice lo w else 0) = _
    apply sum_congr rfl
    intro w hw
    rw [hprev w hw]
    have hl : lo ≤ G.prevPrice lo w := PriceIntegral.lo_le_previous G.priceSteps lo w
    have hu := (PriceIntegral.previous_lt S ((hT lo hlo).trans_lt (hW w hw).1)).trans_le (hW w hw).2
    rw [hprev w hw] at hu
    simp only [f,Set.mem_Ico,hl,hu,true_and]
    split <;> simp_all
  · intro w hw t ht
    rcases mem_insert.mp hw with he | hw
    · subst w
      have hlt := ht.1.trans_lt ht.2
      simp [f,Set.mem_Ico,not_le.mpr ht.2,not_le.mpr hlt]
    · have hl : lo ≤ PriceIntegral.previous S 0 w := by
        rw [hprev w hw]
        exact PriceIntegral.lo_le_previous _ _ _
      have hp := G.samePrices_of_no_price ht.1 (fun p hp hlt => by
        by_contra! hpt
        have hp' : p ∈ S := mem_insert_of_mem (mem_filter.mpr ⟨mem_insert_of_mem hp,
          hl.trans_lt hlt,hpt.trans (ht.2.le.trans (hW w hw).2)⟩)
        exact hlt.not_ge (PriceIntegral.le_previous_of_mem hp' (hpt.trans_lt ht.2)))
      have ht' := ht.2.trans_le (hW w hw).2
      simp [f,Set.mem_Ico,hl,hl.trans ht.1,ht',ht.1.trans_lt ht',hP _ _ hp]
  · intro t _ ht
    simp [f,Set.mem_Ico,not_lt.mpr (ht hi hhi')]

theorem priceLength_unrestricted {lo hi : ℝ} (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) :
    G.priceLength lo hi (fun _ => True) = hi - lo := by
  let T := insert lo (insert hi G.priceSteps)
  have hloT : lo ∈ T := mem_insert_self _ _
  have hhiT : hi ∈ T := mem_insert_of_mem (mem_insert_self _ _)
  have hT (v : ℝ) (hv : v ∈ T) : 0 ≤ v := by
    rcases mem_insert.mp hv with rfl | hv
    · exact hlo
    rcases mem_insert.mp hv with rfl | hv
    · exact hlo.trans hlohi
    · exact G.priceSteps_nonneg _ hv
  rw [G.priceLength_rectangles T hT (fun _ h => mem_insert_of_mem (mem_insert_of_mem h))
    hloT hhiT hlohi (fun _ => True) (fun _ _ _ => Iff.rfl)]
  simpa only [PriceIntegral.rectangles,and_true,mul_ite,mul_one,mul_zero] using
    PriceIntegral.sum_widths_between T hT (Or.inr hloT) hhiT hlohi

theorem priceLength_complement {lo hi : ℝ} (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (P : ℝ → Prop) :
    G.priceLength lo hi P + G.priceLength lo hi (fun t => ¬ P t) = hi - lo := by
  rw [← G.priceLength_unrestricted hlo hlohi]
  unfold priceLength
  rw [← sum_add_distrib]
  exact sum_congr rfl fun w _ => by
    dsimp only
    by_cases h : P (G.prevPrice lo w) <;> simp [h]

theorem weightedPriceLengths (T : Finset ℝ) (hT : ∀ w ∈ T, 0 ≤ w)
    (hGT : G.priceSteps ⊆ T) (X : Edges G) (U a : E G → ℝ)
    (hUT : ∀ e ∈ X, U e ∈ T) (hU : ∀ e ∈ X, (G.c e : ℝ) ≤ U e)
    (P : E G → ℝ → Prop) (hP : ∀ e s t, G.samePrices s t → (P e s ↔ P e t)) :
    (∑ e ∈ X, a e * G.priceLength (G.c e) (U e) (P e)) =
      PriceIntegral.rectangles T
        (fun t => ∑ e ∈ X.filter (fun e => (G.c e : ℝ) ≤ t ∧ t < U e ∧ P e t), a e) := by
  calc
    _ = ∑ e ∈ X, a e * PriceIntegral.rectangles T
      (fun t => if t ∈ Set.Ico (G.c e : ℝ) (U e) ∧ P e t then 1 else 0) := by
        apply sum_congr rfl
        intro e he
        rw [G.priceLength_rectangles T hT hGT (hGT (mem_image_of_mem _ (mem_univ e)))
          (hUT e he) (hU e he) (P e) (hP e)]
    _ = _ := by
      unfold PriceIntegral.rectangles
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      rw [sum_filter]
      apply sum_congr rfl
      intro e _
      simp only [Set.mem_Ico,and_assoc,mul_ite,mul_one,mul_zero]
      split <;> simp_all [mul_comm]

theorem priceIntegral_on_grid (T : Finset ℝ) (hT : ∀ w ∈ T, 0 ≤ w)
    (hGT : G.priceSteps ⊆ T) (f : ℝ → ℝ)
    (hf : ∀ s t, G.samePrices s t → f s = f t)
    (hz : ∀ t, 0 ≤ t → (∀ w ∈ G.priceSteps, w ≤ t) → f t = 0) :
    PriceIntegral.rectangles T f = G.priceIntegral f :=
  PriceIntegral.rectangles_coarsen hGT hT
    (fun _ _ _ ht => (hf _ _ (G.samePrices_on_priceStep ht)).symm) hz

theorem priceIntegral_on_scaled_grid (T : Finset ℝ) (hT : ∀ w ∈ T, 0 ≤ w)
    {k : ℝ} (hk : 0 < k) (hGT : G.priceSteps.image (fun w => k*w) ⊆ T) (f : ℝ → ℝ)
    (hf : ∀ s t, G.samePrices s t → f s = f t)
    (hz : ∀ t, 0 ≤ t → (∀ w ∈ G.priceSteps, w ≤ t) → f t = 0) :
    PriceIntegral.rectangles T (fun t => f (t/k)) = k * G.priceIntegral f := by
  rw [PriceIntegral.rectangles_coarsen hGT hT,PriceIntegral.rectangles_scale _ hk]
  · rfl
  · intro w hw t ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    rw [PriceIntegral.previous_scale _ hk,mul_div_cancel_left₀ _ hk.ne']
    exact (hf _ _ (G.samePrices_on_priceStep
      ⟨(le_div_iff₀ hk).mpr (by simpa [G.prevPrice_eq_previous,PriceIntegral.previous_scale _ hk,mul_comm] using ht.1),
        (div_lt_iff₀ hk).mpr (by simpa [mul_comm] using ht.2)⟩)).symm
  · intro t ht hm
    exact hz _ (div_nonneg ht hk.le) (fun w hw =>
      (le_div_iff₀ hk).mpr (by simpa [mul_comm] using hm _ (mem_image_of_mem _ hw)))

theorem scan_integrated_charge {D : Arcs G} {A R : Edges G} {U : E G → ℝ}
    (hs : G.scan D A U R) (P : E G → ℝ → Prop) (f : ℝ → ℝ)
    (hP : ∀ e s t, G.samePrices s t → (P e s ↔ P e t))
    (hf : ∀ s t, G.samePrices s t → f s = f t)
    (hzero : ∀ t, 0 ≤ t → (∀ w ∈ G.priceSteps, w ≤ t) → f t = 0)
    (hbound : ∀ t, ((R.filter fun e => (G.c e : ℝ) ≤ t ∧ t < U e ∧ P e t).card : ℝ) ≤ f t) :
    (∑ e ∈ R, G.priceLength (G.c e) (U e) (P e)) ≤ G.priceIntegral f := by
  let T := G.priceSteps ∪ R.image U
  have hsub : G.priceSteps ⊆ T := subset_union_left
  have hcost (e : E G) (he : e ∈ R) : (G.c e : ℝ) ≤ U e :=
    (hs.1 e (G.scan_subset hs he)).2
  have hT (v : ℝ) (hv : v ∈ T) : 0 ≤ v := by
    rcases mem_union.mp hv with hv | hv
    · exact G.priceSteps_nonneg v hv
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hv
      exact (show 0 ≤ (G.c e : ℝ) by exact_mod_cast G.nonneg e).trans (hcost e he)
  have hsum : (∑ e ∈ R, G.priceLength (G.c e) (U e) (P e)) =
      PriceIntegral.rectangles T
        (fun t => ((R.filter fun e => (G.c e : ℝ) ≤ t ∧ t < U e ∧ P e t).card : ℝ)) := by
    calc
      _ = ∑ e ∈ R, PriceIntegral.rectangles T
        (fun t => if t ∈ Set.Ico (G.c e : ℝ) (U e) ∧ P e t then 1 else 0) := by
          apply sum_congr rfl
          intro e he
          exact G.priceLength_rectangles T hT hsub (hsub (mem_image_of_mem _ (mem_univ e)))
            (mem_union_right _ (mem_image_of_mem U he)) (hcost e he) (P e) (hP e)
      _ = _ := by
        unfold PriceIntegral.rectangles
        rw [sum_comm]
        apply sum_congr rfl
        intro v _
        rw [← mul_sum]
        congr 1
        simp only [Set.mem_Ico,and_assoc,← sum_filter]
        simp
  rw [hsum]
  calc
    _ ≤ PriceIntegral.rectangles T f := PriceIntegral.rectangles_mono hT hbound
    _ = _ := PriceIntegral.rectangles_coarsen hsub hT
      (fun _ _ _ ht => (hf _ _ (G.samePrices_on_priceStep ht)).symm) hzero

end Graph
end WeightedECSS
