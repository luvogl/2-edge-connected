module

public import Solution.Flow.FaceVertices
import all Solution.Flow.FlowEncodingBounds

/-! Remove the maximum mass of the chosen integral point. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.Flow

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

@[expose] def peelRates (N : RootedCuts V E) (w : ℚ) (p y : E → ℚ) : Finset ℚ := by
  classical
  exact insert w ((univ.filter fun i : N.Row => 0 < N.slack 1 y i).image fun i => N.slack w p i / N.slack 1 y i)

@[expose] def RootedCuts.peelAmount (N : RootedCuts V E) (w : ℚ) (p y : E → ℚ) : ℚ :=
  (peelRates N w p y).min' ⟨w,mem_insert_self _ _⟩

lemma RootedCuts.peelAmount_mem (N : RootedCuts V E) (w : ℚ) (p y : E → ℚ) :
    N.peelAmount w p y = w ∨ ∃ i, 0 < N.slack 1 y i ∧ N.peelAmount w p y = N.slack w p i / N.slack 1 y i := by
  classical
  have hm := min'_mem (peelRates N w p y) ⟨w,mem_insert_self _ _⟩
  rcases mem_insert.mp hm with he | he
  · exact Or.inl he
  obtain ⟨i,hi,heq⟩ := mem_image.mp he
  exact Or.inr ⟨i,(mem_filter.mp hi).2,heq.symm⟩

lemma RootedCuts.peelAmount_spec (N : RootedCuts V E) {w : ℚ} {p y : E → ℚ}
    (hw : 0 < w) (hp : N.scaledFeasible w p) (hy : N.inFace w p y) :
    let a := N.peelAmount w p y
    0 < a ∧ a ≤ w ∧ N.scaledFeasible (w-a) (fun e => p e-a*y e) ∧
      (∀ t, N.scaledFeasible (w-t) (fun e => p e-t*y e) → t ≤ a) ∧
      (a < w → ∃ i, 0 < N.slack w p i ∧ 0 < N.slack 1 y i ∧
        N.slack (w-a) (fun e => p e-a*y e) i = 0) := by
  classical
  let a := N.peelAmount w p y
  have hPos (i : N.Row) (hi : 0 < N.slack 1 y i) : 0 < N.slack w p i := by
    exact lt_of_le_of_ne (hp.2 i) (fun he => hi.ne' (hy.2 i he.symm))
  have hmin {t : ℚ} (ht : t ∈ peelRates N w p y) : a ≤ t := min'_le _ _ ht
  have hmem := N.peelAmount_mem w p y
  have ha : 0 < a := by
    change 0 < N.peelAmount w p y
    rcases hmem with he | ⟨i,hi,he⟩
    · rwa [he]
    · rw [he]
      exact div_pos (hPos i hi) hi
  have haw : a ≤ w := hmin (mem_insert_self _ _)
  have haRemain : N.scaledFeasible (w-a) (fun e => p e-a*y e) := by
    refine ⟨sub_nonneg.mpr haw,fun i => ?_⟩
    rw [N.slack_sub_scaled]
    by_cases hi : 0 < N.slack 1 y i
    · have hRate : N.slack w p i / N.slack 1 y i ∈ peelRates N w p y := by
        exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hi⟩))
      exact sub_nonneg.mpr ((le_div_iff₀ hi).mp (hmin hRate))
    · have hz := le_antisymm (le_of_not_gt hi) (hy.1.2 i)
      simpa only [hz,mul_zero,sub_zero] using hp.2 i
  refine ⟨ha,haw,haRemain,?_,?_⟩
  · intro t ht
    rcases hmem with he | ⟨i,hi,he⟩
    · exact he.symm ▸ sub_nonneg.mp ht.1
    · have h := ht.2 i
      rw [N.slack_sub_scaled] at h
      exact he.symm ▸ (le_div_iff₀ hi).mpr (sub_nonneg.mp h)
  · intro hlt
    obtain ⟨i,hi,he⟩ := hmem.resolve_left hlt.ne
    refine ⟨i,hPos i hi,hi,?_⟩
    rw [N.slack_sub_scaled,he,div_mul_cancel₀ _ hi.ne',sub_self]

lemma RootedCuts.peel_preserves_scale (N : RootedCuts V E) (D : ℕ) {w : ℚ} {p y : E → ℚ}
    (hw : integralAtScale D w) (hp : ∀ e, integralAtScale D (p e))
    (hy : N.inFace w p y) (hBinary : ∀ e, y e = 0 ∨ y e = 1) :
    let a := N.peelAmount w p y
    ∃ d : ℕ, 0 < d ∧ d ≤ Fintype.card E + 1 + N.demand.natAbs ∧
      integralAtScale (D*d) a ∧ integralAtScale (D*d) (w-a) ∧
      ∀ e, integralAtScale (D*d) (p e-a*y e) := by
  classical
  let a := N.peelAmount w p y
  have hGrid (e : E) : integralAtScale 1 (y e) := by
    rcases hBinary e with he | he
    · exact he.symm ▸ integral_at_scale_zero _
    · exact ⟨1,by simp [he]⟩
  have hOne : integralAtScale 1 1 := ⟨1,by simp⟩
  obtain ⟨d,hd,hdMax,hA⟩ : ∃ d : ℕ, 0 < d ∧ d ≤ Fintype.card E + 1 + N.demand.natAbs ∧ integralAtScale (D*d) a := by
    rcases N.peelAmount_mem w p y with he | ⟨i,hi,he⟩
    · exact ⟨1,by decide,by omega,by simpa only [a,he,Nat.mul_one] using hw⟩
    · obtain ⟨s,hs⟩ := N.slack_integralAtScale 1 hOne hGrid i
      have hs' : (s:ℚ) = N.slack 1 y i := by simpa only [Nat.cast_one,one_mul] using hs
      have hsPos : 0 < s := by exact_mod_cast (hs'.symm ▸ hi : (0:ℚ) < s)
      let d := s.toNat
      have hd : 0 < d := by omega
      have hd' : (d:ℚ) = N.slack 1 y i := by
        rw [← hs',← Int.cast_natCast,Int.toNat_of_nonneg hsPos.le]
      have hLe := N.slack_unit_le hy.1 i
      have hDLe : d ≤ Fintype.card E + 1 + N.demand.natAbs := by exact_mod_cast (hd'.symm ▸ hLe : (d:ℚ) ≤ _)
      obtain ⟨z,hz⟩ := N.slack_integralAtScale D hw hp i
      refine ⟨d,hd,hDLe,z,?_⟩
      rw [hz,show a = _ from he,Nat.cast_mul,← hd']
      field_simp [show (d:ℚ) ≠ 0 by exact_mod_cast hd.ne']
  have hScale (q : ℚ) (hq : integralAtScale D q) : integralAtScale (D*d) q := by
    obtain ⟨z,hz⟩ := hq
    refine ⟨z * (d:ℤ),?_⟩
    rw [Int.cast_mul,Int.cast_natCast,hz,Nat.cast_mul]
    ring
  refine ⟨d,hd,hdMax,hA,integral_at_scale_sub (hScale _ hw) hA,?_⟩
  intro e
  rcases hBinary e with he | he
  · simpa only [he,mul_zero,sub_zero] using hScale _ (hp e)
  · simpa only [he,mul_one] using integral_at_scale_sub (hScale _ (hp e)) hA

end BoundedWeights.Flow
