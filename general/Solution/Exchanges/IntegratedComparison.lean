module

public import Solution.Exchanges.AdjacentEstimates
import Solution.Parameters
import Mathlib.Tactic

/-! Average the stopping inequalities using the original exchange weights. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph

variable (G : Graph)

theorem arcPrice_sum (D : Arcs G) : G.arcPrice D = ∑ a, (G.c a.1 : ℝ) * G.arcIndicator D a := by
  simp only [arcPrice,arcIndicator,mul_ite,mul_one,mul_zero,← sum_filter,
    filter_mem_eq_inter,univ_inter]

theorem mean_arcPrice_le {x : Point G} {r : V G} {w : Mix (Arcs G)}
    (hw : G.dominated x r w) : mean w G.arcPrice ≤ 2 * G.z x := by
  have he : G.arcPrice = fun D => ∑ a, (G.c a.1 : ℝ) * G.arcIndicator D a :=
    funext G.arcPrice_sum
  rw [he,mean_finset_sum]
  simp_rw [mean_scale]
  calc
    _ ≤ ∑ a : Arc G, (G.c a.1 : ℝ) * x a.1 := sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (hw.2.2 a) (by exact_mod_cast G.nonneg a.1)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [z,spend,two_mul,sum_add_distrib]

theorem move_arcPrice_diff {r : V G} {D Y : Arcs G} {l : Mix (Arcs G)}
    (hl : G.moveList r D Y l) :
    G.arcPrice Y - G.arcPrice D = mean l (fun N => G.arcPrice N - G.arcPrice D) := by
  simp only [G.arcPrice_sum,← sum_sub_distrib,← mul_sub]
  rw [mean_finset_sum]
  exact sum_congr rfl fun a _ => by rw [mean_scale,← hl.2.1 a]

theorem priceIntegral_nonneg {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ t → 0 ≤ f t) :
    0 ≤ G.priceIntegral f := by
  apply sum_nonneg
  intro w hw
  exact mul_nonneg (sub_nonneg.mpr (PriceIntegral.previous_le _ (G.priceSteps_nonneg w hw)))
    (hf _ (PriceIntegral.lo_le_previous _ _ _))

theorem packingMST_le_half_arcPrice {r : V G} {D : Arcs G} (hD : G.packing r D) :
    G.packingMST D ≤ G.arcPrice D / 2 := by
  obtain ⟨hn,he⟩ := rank_defect G r D hD
  have hp := G.priceIntegral_nonneg hn
  rw [he] at hp
  linarith

theorem mstLoss_nonneg {r : V G} {Y : Arcs G} (hY : G.packing r Y) (D : Arcs G) :
    0 ≤ G.mstLoss D Y := by
  rw [G.mstLoss_integral hY]
  exact G.priceIntegral_nonneg (fun _ _ => Nat.cast_nonneg _)

theorem epsilon_eq_nu_mul (h : ℚ) : (epsilon h : ℝ) = (nu h : ℝ) * (smallA h : ℝ) := by
  have he : epsilon h = nu h * smallA h := by
    unfold epsilon nu smallA
    by_cases hz : (mSteps h : ℚ) = 0
    · simp [hz]
    · field_simp
      ring
  exact_mod_cast he

private theorem stop_gain_bound {h : ℚ} {x : Point G} {r : V G} {D Y : Arcs G}
    {l : Mix (Arcs G)} (hD : G.packing r D) (hY : G.packing r Y) (hl : G.moveList r D Y l)
    (hs : ∀ a ∈ l, G.potential h D ≤ G.potential h a.1 + G.tolerance h x)
    (hν : 0 ≤ (nu h : ℝ)) (hε : 0 ≤ (epsilon h : ℝ)) (hz : 0 ≤ G.z x) :
    (nu h : ℝ) * G.mstGain D Y ≤ G.arcPrice Y - G.arcPrice D +
      (nu h : ℝ) * (G.arcPrice D - 2 * G.packingMST D) + (epsilon h : ℝ) * G.z x := by
  obtain ⟨hloss,hgain⟩ := adjacent_estimates G r D Y l hD hY hl
  have hτ : 0 ≤ G.tolerance h x := by unfold tolerance; positivity
  have hlw : ((l.map Prod.snd).sum : ℝ) ≤ 2 * G.n := by
    have hc : (Y \ D).card ≤ 2 * G.n := by
      have hh := card_le_card (sdiff_subset (s := Y) (t := D))
      rw [G.packing_card hY] at hh
      omega
    exact (by exact_mod_cast hl.2.2 : ((l.map Prod.snd).sum : ℝ) ≤ (Y \ D).card).trans
      (by exact_mod_cast hc)
  have hn : (0 : ℝ) < 2 * G.n := by exact_mod_cast (show 0 < 2 * G.n by have := r.isLt; omega)
  have hbudget : ((l.map Prod.snd).sum : ℝ) * G.tolerance h x ≤ (epsilon h : ℝ) * G.z x := by
    calc
      _ ≤ (2 * G.n) * G.tolerance h x := mul_le_mul_of_nonneg_right hlw hτ
      _ = _ := by rw [tolerance,mul_comm,div_mul_cancel₀ _ hn.ne']
  have hmean : mean l (fun N => (nu h : ℝ) * G.mstGain D N) ≤
      mean l (fun N => (G.arcPrice N - G.arcPrice D) +
        (nu h : ℝ) * G.mstLoss D N + G.tolerance h x) := by
    apply mean_mono_support l (fun a ha => (hl.1 a ha).2)
    intro a ha
    have hstop := hs a ha
    unfold potential at hstop
    unfold mstGain mstLoss
    linarith only [hstop]
  rw [mean_scale,mean_add,mean_add,mean_scale,mean_const,← G.move_arcPrice_diff hl] at hmean
  have h₁ := mul_le_mul_of_nonneg_left hgain hν
  have h₂ := mul_le_mul_of_nonneg_left hloss hν
  linarith only [hmean,h₁,h₂,hbudget]

end Graph

open Graph

/-- Integrating and averaging the adjacent estimates bounds gain, loss,
and the defect of a packing drawn from the dominated distribution. -/
theorem integrated_comparison (G : Graph) (h : ℚ) (x : Point G) (r : V G)
    (w : Mix (Arcs G)) (D : Arcs G) (hs : G.atStop h x r w D) :
    mean w (G.mstGain D) ≤ 5*(smallA h : ℝ)*G.z x ∧
    mean w (G.mstLoss D) ≤ 6*(smallA h : ℝ)*G.z x ∧
    mean w (fun Y => G.priceIntegral (G.defect Y)) ≤ 12*(smallA h : ℝ)*G.z x := by
  obtain ⟨hh,hh',hx,hw,hD,hlow,hmove,hmD,_,_,hDdef⟩ := hs
  have hz := hx.2.2.2.2
  have hpc : mean w G.arcPrice ≤ 2 * G.z x := G.mean_arcPrice_le hw
  have hdist : ((w.map Prod.snd).sum : ℝ) = 1 := by exact_mod_cast hw.1.2
  have hsmall : (0 : ℝ) < (smallA h : ℝ) := by
    have ha := alpha_pos hh hh'
    unfold alpha at ha
    exact_mod_cast (show 0 < smallA h by linarith only [ha])
  have hν : (0 : ℝ) < (nu h : ℝ) := by unfold nu; push_cast; positivity
  have he := epsilon_eq_nu_mul h
  have hε : 0 < (epsilon h : ℝ) := by rw [he]; exact mul_pos hν hsmall
  have hmove_mean : mean w (fun Y => (nu h : ℝ) * G.mstGain D Y) ≤
      mean w (fun Y => G.arcPrice Y - G.arcPrice D +
        ((nu h : ℝ) * (G.arcPrice D - 2 * G.packingMST D) + (epsilon h : ℝ) * G.z x)) := by
    apply mean_mono_support w hw.1.1
    intro a ha
    obtain ⟨l,hl,hstop⟩ := hmove a ha
    have h := stop_gain_bound G hD (hw.2.1 a ha) hl hstop hν.le hε.le hz.le
    linarith only [h]
  rw [mean_scale,mean_add,mean_sub,mean_const,mean_const,hdist,one_mul,one_mul] at hmove_mean
  have hgain : mean w (G.mstGain D) ≤ 5 * (smallA h : ℝ) * G.z x := by
    apply (mul_le_mul_iff_right₀ hν).mp
    calc
      _ ≤ 2 * G.z x - (2 - (epsilon h : ℝ)) * G.z x +
        (nu h : ℝ) * (3 * (smallA h : ℝ) * G.z x) + (epsilon h : ℝ) * G.z x := by
        have hbound := mul_le_mul_of_nonneg_left hDdef hν.le
        linarith only [hmove_mean,hpc,hlow D hD,hbound]
      _ = _ := by rw [he]; ring
  have hmst : mean w G.packingMST ≤ G.z x := by
    have h := mean_mono_support w (f := G.packingMST) (g := fun A => G.arcPrice A / 2) hw.1.1
      (fun a ha => G.packingMST_le_half_arcPrice (hw.2.1 a ha))
    have heq : (fun A => G.arcPrice A / 2) = fun A => (1 / 2 : ℝ) * G.arcPrice A := by
      funext A
      ring
    rw [heq,mean_scale] at h
    linarith only [h,hpc]
  have hloss : mean w (G.mstLoss D) = mean w (G.mstGain D) + mean w G.packingMST - G.packingMST D := by
    have heq : G.mstLoss D = fun A => G.mstGain D A + G.packingMST A - G.packingMST D := by
      funext A
      unfold mstLoss mstGain
      ring
    rw [heq,mean_sub,mean_add,mean_const,hdist,one_mul]
  have hloss₀ : 0 ≤ mean w (G.mstLoss D) := by
    have h := mean_mono_support w (f := fun _ => 0) (g := G.mstLoss D) hw.1.1
      (fun a ha => G.mstLoss_nonneg (hw.2.1 a ha) D)
    rwa [mean_const,mul_zero] at h
  have hdefect : mean w (fun Y => G.priceIntegral (G.defect Y)) =
      mean w G.arcPrice - 2 * mean w G.packingMST := by
    calc
      _ = mean w (fun Y => G.arcPrice Y - 2 * G.packingMST Y) :=
        mean_congr_support w fun a ha => (rank_defect G r a.1 (hw.2.1 a ha)).2
      _ = _ := by rw [mean_sub,mean_scale]
  exact ⟨hgain,by rw [hloss]; linarith only [hgain,hmst,hmD],
    by rw [hdefect]; linarith only [hpc,hgain,hmD,hloss,hloss₀]⟩

end WeightedECSS
