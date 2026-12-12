module

public import Solution.ThinSets.RatioPrecision
import Mathlib.Tactic.Linarith

/-! Find a ratio through threshold optimization with independently marked reference paths. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

@[expose] def pricedCover (T : Edges G) (b : ℕ) (U C W : Finset (Edges G)) : Prop :=
  G.thin T b C ∧ W ⊆ G.drop U C

@[expose] def coverValue (T : Edges G) (q : ℚ) (C W : Finset (Edges G)) : ℚ :=
  G.familyPrice T C - q*G.familyPrice T W

lemma pricedCover_empty (T : Edges G) (b : ℕ) (U : Finset (Edges G)) :
    G.pricedCover T b U ∅ ∅ := by
  classical
  exact ⟨⟨by simp,fun _ => by simp⟩,empty_subset _⟩

lemma coverValue_empty (T : Edges G) (q : ℚ) : G.coverValue T q ∅ ∅ = 0 := by
  classical
  simp [coverValue,familyPrice]

@[expose] def preferredDrop (U C : Finset (Edges G)) (q : ℚ) : Finset (Edges G) :=
  if 0 ≤ q then G.drop U C else ∅

lemma preferredDrop_valid {T : Edges G} {b : ℕ} {U C W : Finset (Edges G)} {q : ℚ}
    (h : G.pricedCover T b U C W) :
    G.pricedCover T b U C (G.preferredDrop U C q) ∧
      G.coverValue T q C (G.preferredDrop U C q) ≤ G.coverValue T q C W := by
  by_cases hq : 0 ≤ q
  · rw [preferredDrop,ite_eq_left hq]
    exact ⟨⟨h.1,Subset.rfl⟩,sub_le_sub_left (mul_le_mul_of_nonneg_left (familyPrice_mono G (T := T) h.2) hq) _⟩
  · rw [preferredDrop,ite_eq_right hq]
    refine ⟨⟨h.1,empty_subset _⟩,?_⟩
    unfold coverValue
    apply sub_le_sub_left
    rw [show G.familyPrice T ∅ = 0 by simp [familyPrice],mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hq) (familyPrice_nonneg G T W)

lemma pricedCover_violates {T : Edges G} {b : ℕ} {U C W : Finset (Edges G)} {q : ℚ}
    (hCW : G.pricedCover T b U C W)
    (hValue : G.coverValue T q C W < 0) :
    G.eligible T b U C ∧ G.ratio T U C < q := by
  have hPrice := familyPrice_nonneg G T C
  have hW := familyPrice_nonneg G T W
  have hDrop := familyPrice_mono G (T := T) hCW.2
  have hProduct : 0 < q*G.familyPrice T W := hPrice.trans_lt (sub_neg.mp hValue)
  have hq : 0 < q := pos_of_mul_pos_left hProduct hW
  have hW' : 0 < G.familyPrice T W := pos_of_mul_pos_right hProduct hq.le
  have hD := hW'.trans_le hDrop
  refine ⟨⟨hCW.1,hD⟩,(div_lt_iff₀ hD).mpr ?_⟩
  calc
    G.familyPrice T C < q*G.familyPrice T W := sub_neg.mp hValue
    _ ≤ q*G.familyPrice T (G.drop U C) := mul_le_mul_of_nonneg_left hDrop hq.le

lemma exists_negative_cover_iff {T : Edges G} {r : V G} {b : ℕ} {U : Finset (Edges G)}
    (hU : G.reference T r U) (hb : 1 ≤ b) (q : ℚ) :
    (∃ C W, G.pricedCover T b U C W ∧ G.coverValue T q C W < 0) ↔ G.h T b U < q := by
  constructor
  · rintro ⟨C,W,hCW,hV⟩
    obtain ⟨hE,hr⟩ := G.pricedCover_violates hCW hV
    exact (h_le_ratio G hE).trans_lt hr
  · intro h
    obtain ⟨C,hE,hRatio,_,_⟩ := h_attained G hU hb
    refine ⟨C,G.drop U C,⟨hE.1,Subset.rfl⟩,sub_neg.mpr ?_⟩
    apply (div_lt_iff₀ hE.2).mp
    change G.ratio T U C < q
    exact hRatio ▸ h

lemma near_threshold_attains {T : Edges G} {r : V G} {b : ℕ} {U C W : Finset (Edges G)} {q : ℚ}
    (hU : G.reference T r U) (hb : 1 ≤ b) (hCW : G.pricedCover T b U C W)
    (hValue : G.coverValue T q C W < 0)
    (hNear : q ≤ G.h T b U + 1/((2:ℚ)^(3*(graphWord G).length))^2) :
    G.eligible T b U C ∧ G.ratio T U C = G.h T b U := by
  obtain ⟨he,hr⟩ := G.pricedCover_violates hCW hValue
  refine ⟨he,le_antisymm ?_ (h_le_ratio G he)⟩
  by_contra! h
  obtain ⟨C',he',hEq,_,_⟩ := h_attained G hU hb
  have hd₁ : (G.h T b U).den ≤ 2^(3*(graphWord G).length) := hEq ▸ G.ratio_den_bound hU he'
  have hd₂ := G.ratio_den_bound hU he
  have hSep := rational_gap hd₁ hd₂ h
  simp only [Nat.cast_pow,Nat.cast_ofNat] at hSep
  linarith only [hNear,hr,hSep]

end BoundedWeights.Graph
