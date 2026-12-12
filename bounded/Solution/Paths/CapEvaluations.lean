module

public import Model
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-! Affine and squared coordinate evaluations over a fixed finite field.
Any three distinct sites can be assigned arbitrary values. -/

public section
noncomputable section
open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

/-- A constant term and two moments of each coordinate. -/
abbrev MomentIndex (J : Type) := Unit ⊕ (J × Bool)

variable {F J : Type} [Field F] [Fintype J]

@[expose] def momentFeature (x : J → F) : MomentIndex J → F
  | .inl _ => 1
  | .inr (j,false) => x j
  | .inr (j,true) => (x j)^2

@[expose] def momentEvaluation {I : Type} (sites : I → J → F) :
    (MomentIndex J → F) →ₗ[F] (I → F) where
  toFun c i := ∑ j, c j * momentFeature (sites i) j
  map_add' c d := by ext i; simp [add_mul,sum_add_distrib]
  map_smul' a c := by
    ext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum,mul_assoc]

@[simp] lemma momentEvaluation_apply {I : Type} (sites : I → J → F) (c : MomentIndex J → F) (i : I) :
    momentEvaluation sites c i = ∑ j, c j * momentFeature (sites i) j := rfl

private lemma feature_mem_range {I : Type} (sites : I → J → F) (j : MomentIndex J) :
    (fun i => momentFeature (sites i) j) ∈ (momentEvaluation sites).range := by
  classical
  refine ⟨fun k => if k = j then 1 else 0,?_⟩
  funext i
  simp only [momentEvaluation_apply,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]

private lemma coordinate_interpolate {I : Type} (sites : I → J → F)
    (j : J) (a b c : F) :
    (fun i => a + b * sites i j + c * (sites i j)^2) ∈ (momentEvaluation sites).range := by
  let R := (momentEvaluation sites).range
  have h₀ := R.smul_mem a (feature_mem_range sites (.inl ()))
  have h₁ := R.smul_mem b (feature_mem_range sites (.inr (j,false)))
  have h₂ := R.smul_mem c (feature_mem_range sites (.inr (j,true)))
  simpa only [Pi.smul_def,Pi.add_def,momentFeature,smul_eq_mul,mul_one] using R.add_mem (R.add_mem h₀ h₁) h₂

private lemma normalized_mem_range {I : Type} (sites : I → J → F) (j : J) (a b : F) :
    (fun i => (sites i j - a) / (b - a)) ∈ (momentEvaluation sites).range := by
  convert coordinate_interpolate sites j (-a / (b-a)) ((b-a)⁻¹) 0 using 1
  ext i
  simp only [div_eq_mul_inv]
  ring

private lemma normalized_product_mem_range {I : Type} (sites : I → J → F) (j : J) (a b d : F) :
    (fun i => (sites i j - b)*(sites i j - d) / ((a-b)*(a-d))) ∈
      (momentEvaluation sites).range := by
  let e := ((a-b)*(a-d))⁻¹
  convert coordinate_interpolate sites j (b*d*e) (-(b+d)*e) e using 1
  ext i
  simp only [e,div_eq_mul_inv]
  ring

omit [Field F] [Fintype J] in
private lemma differs_at {I : Type} (sites : I → J → F) (hs : Function.Injective sites)
    {u v : I} (h : u ≠ v) : ∃ j, sites u j ≠ sites v j := by
  by_contra! hc
  exact h (hs (funext hc))

private lemma delta_mem_range {I : Type} [Fintype I] (sites : I → J → F)
    (hs : Function.Injective sites) (hI : Fintype.card I ≤ 3) (u : I) :
    (fun i => if i = u then (1 : F) else 0) ∈ (momentEvaluation sites).range := by
  classical
  let A := (univ : Finset I).erase u
  have hA : A.card ≤ 2 := by
    rw [show A = _ from rfl,card_erase_of_mem (mem_univ _),card_univ]
    omega
  by_cases hEmpty : A = ∅
  · convert feature_mem_range sites (.inl ()) using 1
    ext i
    have hi : i = u := by
      by_contra hc
      have hm : i ∈ A := mem_erase.mpr ⟨hc,mem_univ _⟩
      simp [hEmpty] at hm
    simp [hi,momentFeature]
  · obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr hEmpty
    have hvu : v ≠ u := ne_of_mem_erase hv
    obtain ⟨j,hj⟩ := differs_at sites hs hvu
    by_cases hOne : A.card ≤ 1
    · convert normalized_mem_range sites j (sites v j) (sites u j) using 1
      ext i
      by_cases hi : i = u
      · simp [hi,sub_ne_zero.mpr hj.symm]
      · have hiv : i = v := card_le_one.mp hOne i (mem_erase.mpr ⟨hi,mem_univ _⟩) v hv
        simp [hiv,hvu]
    · obtain ⟨v₁,w₁,hne,hpair⟩ := card_eq_two.mp (show A.card = 2 by omega)
      have hvPair : v = v₁ ∨ v = w₁ := by simpa only [hpair,mem_insert,mem_singleton] using hv
      obtain ⟨w,hvw,hAeq⟩ : ∃ w, v ≠ w ∧ A = {v,w} := by
        rcases hvPair with rfl | rfl
        · exact ⟨w₁,hne,hpair⟩
        · exact ⟨v₁,hne.symm,hpair.trans (pair_comm _ _)⟩
      have hwu : w ≠ u := ne_of_mem_erase (show w ∈ A by simp [hAeq])
      have hcases (i : I) : i = u ∨ i = v ∨ i = w := by
        by_cases h : i = u
        · exact Or.inl h
        · have hm : i ∈ A := mem_erase.mpr ⟨h,mem_univ i⟩
          rw [hAeq] at hm
          exact Or.inr (by simpa only [mem_insert,mem_singleton] using hm)
      by_cases hwj : sites w j = sites u j
      · obtain ⟨k,hk⟩ := differs_at sites hs hwu
        by_cases hvk : sites v k = sites u k
        · let R := (momentEvaluation sites).range
          have hp := R.sub_mem (feature_mem_range sites (.inl ()))
            (normalized_mem_range sites j (sites u j) (sites v j))
          have hq := R.sub_mem hp (normalized_mem_range sites k (sites u k) (sites w k))
          convert hq using 1
          ext i
          rcases hcases i with rfl | rfl | rfl
          · simp [momentFeature]
          · simp [momentFeature,hvu,hvk,sub_ne_zero.mpr hj]
          · simp [momentFeature,hwu,hwj,sub_ne_zero.mpr hk]
        · convert normalized_product_mem_range sites k (sites u k) (sites v k) (sites w k) using 1
          ext i
          rcases hcases i with rfl | rfl | rfl
          · simp [sub_ne_zero.mpr (Ne.symm hvk),sub_ne_zero.mpr hk.symm]
          · simp [hvu]
          · simp [hwu]
      · convert normalized_product_mem_range sites j (sites u j) (sites v j) (sites w j) using 1
        ext i
        rcases hcases i with rfl | rfl | rfl
        · simp [sub_ne_zero.mpr hj.symm,sub_ne_zero.mpr (Ne.symm hwj)]
        · simp [hvu]
        · simp [hwu]

theorem momentEvaluation_surjective {I : Type} [Fintype I] (sites : I → J → F)
    (hs : Function.Injective sites) (hI : Fintype.card I ≤ 3) :
    Function.Surjective (momentEvaluation sites) := by
  classical
  intro z
  let R := (momentEvaluation sites).range
  have h := R.sum_mem (fun i (_ : i ∈ (univ : Finset I)) =>
    R.smul_mem (z i) (delta_mem_range sites hs hI i))
  have he : (∑ i : I, z i • (fun j => if j = i then (1 : F) else 0)) = z := by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
  rw [he] at h
  exact h

end BoundedWeights
