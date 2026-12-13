module

public import Solution.Exchanges.OrientationCharge
import Mathlib.Tactic

/-! The three integrands in the orientation bound can be summed on the
joint grid of original and rescaled prices. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph

variable (G : Graph)

theorem cheapArcs_full (D : Arcs G) {t : ℝ} (ht : ∀ p ∈ G.priceSteps, p ≤ t) :
    G.cheapArcs D t = D :=
  filter_eq_self.mpr fun a _ => ht _ (mem_image_of_mem _ (mem_univ a.1))

theorem defect_full {r : V G} {D : Arcs G} (hD : G.packing r D)
    {t : ℝ} (ht : ∀ p ∈ G.priceSteps, p ≤ t) : G.defect D t = 0 := by
  have hc : (G.components (G.proj D)).card = 1 := by
    have h := G.priceParts_full hD ht
    rw [priceParts,G.cheapArcs_full D ht] at h
    simp [h]
  have hr : G.graphicRank D = G.n - 1 := by rw [graphicRank,hc]
  simp [defect,G.cheapArcs_full D ht,hr,G.packing_card hD]

theorem rankGain_full {r : V G} {D : Arcs G} (hD : G.packing r D) (Y : Arcs G)
    {t : ℝ} (ht : ∀ p ∈ G.priceSteps, p ≤ t) : G.rankGain D Y t = 0 := by
  rw [G.rankGain_eq_components,G.priceParts_full hD ht,card_singleton]
  exact Nat.sub_eq_zero_of_le (card_pos.mpr
    ⟨_,(mem_components_iff G _ _).mpr ⟨r,rfl⟩⟩)

theorem priceParts_tail_difference {r : V G} {D : Arcs G} (_hD : G.packing r D) {s t : ℝ}
    (hst : s ≤ t) :
    (((G.priceParts D s).card - (G.priceParts D t).card : ℕ) : ℝ) =
      (((G.priceParts D s).card - 1 : ℕ) : ℝ) - (((G.priceParts D t).card - 1 : ℕ) : ℝ) := by
  have hpos (v : ℝ) : 1 ≤ (G.priceParts D v).card :=
    card_pos.mpr ⟨_,(mem_components_iff G _ _).mpr ⟨r,rfl⟩⟩
  have hle := G.components_card_antitone (G.proj_mono (G.cheapArcs_mono D hst))
  change (G.priceParts D t).card ≤ (G.priceParts D s).card at hle
  rw [Nat.cast_sub hle,Nat.cast_sub (hpos s),Nat.cast_sub (hpos t)]
  ring

theorem rectangles_orientation_bound {r : V G} {x : Point G} {D : Arcs G} (hD : G.packing r D)
    {w : Mix (Arcs G)} (hw : G.dominated x r w) (T : Finset ℝ) (hT : ∀ v ∈ T, 0 ≤ v)
    {k : ℝ} (hk : 1 ≤ k) (hGT : G.priceSteps ⊆ T)
    (hscaled : G.priceSteps.image (fun p => k*p) ⊆ T) (γ : ℝ) :
    PriceIntegral.rectangles T (fun t =>
      4 * mean w (fun Y => (G.rankGain D Y t : ℝ)) +
        2 * γ * (((G.priceParts D (t/k)).card - (G.priceParts D t).card : ℕ) : ℝ) +
        2 * mean w (fun Y => (G.rankGain Y D (t/k) : ℝ)) + mean w (fun Y => G.defect Y (t/k))) =
    4 * mean w (G.mstGain D) + 2 * γ * ((k - 1) * G.packingMST D) +
      2 * k * mean w (G.mstLoss D) + k * mean w (fun Y => G.priceIntegral (G.defect Y)) := by
  let f (t : ℝ) : ℝ := ((G.priceParts D t).card - 1 : ℕ)
  let gainAt (t : ℝ) : ℝ := mean w (fun Y => (G.rankGain D Y t : ℝ))
  let lossAt (t : ℝ) : ℝ := mean w (fun Y => (G.rankGain Y D t : ℝ))
  let defectAt (t : ℝ) : ℝ := mean w (fun Y => G.defect Y t)
  have hk' : 0 < k := zero_lt_one.trans_le hk
  have tail : G.priceIntegral f = G.packingMST D :=
    (G.packingMST_integral D (by have := r.isLt; omega) (G.packing_proj_joined hD)).symm
  have ht (s t : ℝ) (h : G.samePrices s t) : f s = f t := by
    simp only [f,priceParts,G.cheapArcs_eq_of_samePrices h]
  have htz (t : ℝ) (_ : 0 ≤ t) (h : ∀ p ∈ G.priceSteps, p ≤ t) : f t = 0 := by
    simp [f,G.priceParts_full hD h]
  have gainSame (s t : ℝ) (h : G.samePrices s t) : gainAt s = gainAt t := by
    simp only [gainAt,rankGain,G.cheapArcs_eq_of_samePrices h]
  have lossSame (s t : ℝ) (h : G.samePrices s t) : lossAt s = lossAt t := by
    simp only [lossAt,rankGain,G.cheapArcs_eq_of_samePrices h]
  have defectSame (s t : ℝ) (h : G.samePrices s t) : defectAt s = defectAt t := by
    simp only [defectAt,defect,G.cheapArcs_eq_of_samePrices h]
  have gainZero (t : ℝ) (_ : 0 ≤ t) (h : ∀ p ∈ G.priceSteps, p ≤ t) : gainAt t = 0 := by
    simp [gainAt,G.rankGain_full hD _ h,mean_const]
  have lossZero (t : ℝ) (_ : 0 ≤ t) (h : ∀ p ∈ G.priceSteps, p ≤ t) : lossAt t = 0 := by
    calc
      _ = mean w (fun _ => 0) := mean_congr_support w fun a ha => by
        rw [G.rankGain_full (hw.2.1 a ha) _ h,Nat.cast_zero]
      _ = _ := by simp [mean_const]
  have defectZero (t : ℝ) (_ : 0 ≤ t) (h : ∀ p ∈ G.priceSteps, p ≤ t) : defectAt t = 0 := by
    calc
      _ = mean w (fun _ => 0) := mean_congr_support w fun a ha => G.defect_full (hw.2.1 a ha) h
      _ = _ := by simp [mean_const]
  have hgain : G.priceIntegral gainAt = mean w (G.mstGain D) := by
    rw [← G.mean_priceIntegral]
    exact mean_congr_support w fun a _ => (G.mstGain_integral hD a.1).symm
  have hloss : G.priceIntegral lossAt = mean w (G.mstLoss D) := by
    rw [← G.mean_priceIntegral]
    exact mean_congr_support w fun a ha => (G.mstLoss_integral (hw.2.1 a ha) D).symm
  calc
    _ = PriceIntegral.rectangles T (fun t =>
          4 * gainAt t + 2 * γ * (f (t/k) - f t) + 2 * lossAt (t/k) + defectAt (t/k)) := by
      unfold PriceIntegral.rectangles
      apply sum_congr rfl
      intro v _
      let t := PriceIntegral.previous T 0 v
      have hle : t/k ≤ t := (div_le_iff₀ hk').mpr (le_mul_of_one_le_right
        (PriceIntegral.previous_nonneg T v) hk)
      change (v-t) * (4 * gainAt t + 2 * γ *
        (((G.priceParts D (t/k)).card - (G.priceParts D t).card : ℕ) : ℝ) +
        2 * lossAt (t/k) + defectAt (t/k)) = _
      rw [G.priceParts_tail_difference hD hle]
    _ = _ := by
      simp only [PriceIntegral.rectangles_add,PriceIntegral.rectangles_const_mul,PriceIntegral.rectangles_sub]
      rw [G.priceIntegral_on_grid T hT hGT gainAt gainSame gainZero,
        G.priceIntegral_on_grid T hT hGT f ht htz,
        G.priceIntegral_on_scaled_grid T hT hk' hscaled f ht htz,
        G.priceIntegral_on_scaled_grid T hT hk' hscaled lossAt lossSame lossZero,
        G.priceIntegral_on_scaled_grid T hT hk' hscaled defectAt defectSame defectZero,
        tail,hgain,hloss]
      unfold defectAt
      rw [← G.mean_priceIntegral]
      ring

end Graph
end WeightedECSS
