module

public import Model

/-! Cap the loads on both sides of a fractional bipartite matching by scaling fibers. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

variable {A L R 𝕜 : Type*} [Fintype A] [Fintype L] [Fintype R]
  [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

@[expose] def matchingLoad (f : A → L) (w : A → 𝕜) (v : L) : 𝕜 := by
  classical
  exact ∑ a ∈ univ.filter (fun a => f a = v), w a

@[expose] def capSide (f : A → L) (w : A → 𝕜) (a : A) : 𝕜 :=
  w a / max 1 (matchingLoad f w (f a))

omit [Fintype L] in
private lemma matchingLoad_mono (f : A → L) {u w : A → 𝕜} (hle : ∀ a, u a ≤ w a) (v : L) :
    matchingLoad f u v ≤ matchingLoad f w v := by
  unfold matchingLoad
  exact sum_le_sum fun a _ => hle a

omit [Fintype L] in
private lemma capSide_bounds (f : A → L) (w : A → 𝕜) (hw : ∀ a, 0 ≤ w a) (a : A) :
    0 ≤ capSide f w a ∧ capSide f w a ≤ w a :=
  ⟨div_nonneg (hw a) (zero_le_one.trans (le_max_left _ _)),
    div_le_self (hw a) (le_max_left _ _)⟩

omit [Fintype L] in
private lemma matchingLoad_capSide (f : A → L) (w : A → 𝕜) (v : L) :
    matchingLoad f (capSide f w) v = min 1 (matchingLoad f w v) := by
  classical
  have h : matchingLoad f (capSide f w) v = matchingLoad f w v / max 1 (matchingLoad f w v) := by
    calc
      _ = ∑ a ∈ univ.filter (fun a => f a = v), w a / max 1 (matchingLoad f w v) := by
        unfold matchingLoad at *
        apply sum_congr rfl
        intro a ha
        simp only [capSide, matchingLoad, (mem_filter.mp ha).2]
      _ = _ := by simp only [div_eq_mul_inv,matchingLoad,sum_mul]
  rw [h]
  rcases le_total (matchingLoad f w v) 1 with hle | hge
  · rw [max_eq_left hle, min_eq_right hle, div_one]
  · rw [max_eq_right hge, min_eq_left hge, div_self (zero_lt_one.trans_le hge).ne']

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
private lemma sum_matchingLoad (f : A → L) (w : A → 𝕜) :
    (∑ v, matchingLoad f w v) = ∑ a, w a := by
  classical
  exact sum_fiberwise univ f w

private lemma capSide_loss (f : A → L) (w : A → 𝕜) :
    (∑ a, w a) - ∑ a, capSide f w a = ∑ v, max 0 (matchingLoad f w v - 1) := by
  rw [← sum_matchingLoad f w, ← sum_matchingLoad f (capSide f w), ← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  rw [matchingLoad_capSide]
  rcases le_total (matchingLoad f w v) 1 with hle | hge
  · rw [min_eq_right hle, sub_self, max_eq_left (sub_nonpos.mpr hle)]
  · rw [min_eq_left hge, max_eq_right (sub_nonneg.mpr hge)]

/-- Capping both endpoint loads loses at most the sum of the initial overloads. -/
theorem capped_matching_weights_spec (left : A → L) (right : A → R) (w : A → 𝕜) (hw : ∀ a, 0 ≤ w a) :
    let u := capSide right (capSide left w)
    (∀ a, 0 ≤ u a ∧ u a ≤ w a) ∧
      (∀ v, matchingLoad left u v ≤ 1) ∧ (∀ v, matchingLoad right u v ≤ 1) ∧
      (∑ a, w a) - (∑ a, u a) ≤
        (∑ v, max 0 (matchingLoad left w v - 1)) + ∑ v, max 0 (matchingLoad right w v - 1) := by
  let z := capSide left w
  have hz := capSide_bounds left w hw
  let u := capSide right z
  have hu := capSide_bounds right z fun a => (hz a).1
  refine ⟨fun a => ⟨(hu a).1,(hu a).2.trans (hz a).2⟩,?_,?_,?_⟩
  · intro v
    calc
      matchingLoad left u v ≤ matchingLoad left z v := matchingLoad_mono left (fun a => (hu a).2) v
      _ = _ := matchingLoad_capSide left w v
      _ ≤ 1 := min_le_left _ _
  · intro v
    exact (matchingLoad_capSide right z v).trans_le (min_le_left _ _)
  · have hright : (∑ v, max 0 (matchingLoad right z v - 1)) ≤
        ∑ v, max 0 (matchingLoad right w v - 1) :=
      sum_le_sum fun v _ => max_le_max le_rfl (sub_le_sub_right (matchingLoad_mono right (fun a => (hz a).2) v) _)
    calc
      _ = ((∑ a, w a) - ∑ a, z a) + ((∑ a, z a) - ∑ a, u a) := by ring
      _ ≤ _ := add_le_add (capSide_loss left w).le ((capSide_loss right z).trans_le hright)

theorem exists_capped_matching_weights (left : A → L) (right : A → R) (w : A → 𝕜) (hw : ∀ a, 0 ≤ w a) :
    ∃ u : A → 𝕜, (∀ a, 0 ≤ u a ∧ u a ≤ w a) ∧
      (∀ v, matchingLoad left u v ≤ 1) ∧ (∀ v, matchingLoad right u v ≤ 1) ∧
      (∑ a, w a) - (∑ a, u a) ≤
        (∑ v, max 0 (matchingLoad left w v - 1)) + ∑ v, max 0 (matchingLoad right w v - 1) :=
  ⟨_,capped_matching_weights_spec left right w hw⟩

end BoundedWeights
