module

public import Solution.Paths.MatchingMatrix
import Mathlib.Analysis.Convex.Birkhoff

/-! The augmented matrix decomposes into matchings with the prescribed edge marginals. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.decEq Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

variable {A L R : Type} [Fintype A] [Fintype L] [Fintype R]

theorem exists_bipartite_matching_marginals (left : A → L) (right : A → R) (w : A → ℚ)
    (hw : ∀ e, 0 ≤ w e) (hleft : ∀ u, matchingLoad left w u ≤ 1) (hright : ∀ v, matchingLoad right w v ≤ 1) :
    ∃ (p : Equiv.Perm (MatchingIndex A L R) → ℚ) (M : Equiv.Perm (MatchingIndex A L R) → Finset A),
      (∀ σ, 0 ≤ p σ) ∧ (∑ σ, p σ) = 1 ∧
      (∀ σ, 0 < p σ →
        (∀ e ∈ M σ, 0 < w e) ∧
        ∀ e ∈ M σ, ∀ f ∈ M σ, e ≠ f → left e ≠ left f ∧ right e ≠ right f) ∧
      ∀ e, (∑ σ, p σ * (if e ∈ M σ then 1 else 0)) = w e := by
  classical
  let I := MatchingIndex A L R
  obtain ⟨p,hp,hsum,hmat⟩ := exists_eq_sum_perm_of_mem_doublyStochastic
    (matchingMatrix_doublyStochastic left right w hw hleft hright)
  let pick (σ : Equiv.Perm I) := (univ : Finset A).filter fun e => σ (.inl (left e)) = .inr (.inr e)
  have hentry (i j : I) :
      (∑ σ, p σ * (if σ i = j then 1 else 0)) = matchingMatrix left right w i j := by
    have h := congrFun (congrFun hmat i) j
    simpa only [Matrix.sum_apply, Matrix.smul_apply, Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, smul_eq_mul] using h
  have hpos (σ : Equiv.Perm I) (hσ : 0 < p σ) (i : I) :
      0 < matchingMatrix left right w i (σ i) := by
    have h := single_le_sum (s := (univ : Finset (Equiv.Perm I)))
      (f := fun π => p π * (if π i = σ i then 1 else 0)) (fun π _ => by split <;> simp [hp]) (mem_univ σ)
    rw [hentry] at h
    exact hσ.trans_le (by simpa using h)
  have hused (σ : Equiv.Perm I) {e : A} (he : e ∈ pick σ) :
      σ (.inl (left e)) = .inr (.inr e) := (mem_filter.mp he).2
  have hout (σ : Equiv.Perm I) (hσ : 0 < p σ) {e : A} (he : e ∈ pick σ) :
      σ (.inr (.inr e)) = .inr (.inl (right e)) := by
    have hself : σ (.inr (.inr e)) ≠ .inr (.inr e) := by
      intro h
      have h' := σ.injective (h.trans (hused σ he).symm)
      cases h'
    have h := hpos σ hσ (.inr (.inr e))
    rcases hσout : σ (.inr (.inr e)) with i | j | f
    · simp [hσout,matchingMatrix] at h
    · by_cases hEq : right e = j
      · rw [hEq]
      · simp [hσout,matchingMatrix,hEq] at h
    · have hne : e ≠ f := by
        intro hEq
        apply hself
        exact hσout.trans (congrArg (fun a : A => (Sum.inr (.inr a) : I)) hEq.symm)
      simp [hσout,matchingMatrix,hne] at h
  refine ⟨p,pick,hp,hsum,?_,?_⟩
  · intro σ hσ
    constructor
    · intro e he
      have h := hpos σ hσ (.inl (left e))
      simpa [hused σ he,matchingMatrix] using h
    · intro e he f hf hne
      constructor
      · intro hl
        have h := (hused σ he).symm.trans ((congrArg (fun a => σ (.inl a)) hl).trans (hused σ hf))
        exact hne (Sum.inr.inj (Sum.inr.inj h))
      · intro hr
        have h := (hout σ hσ he).trans ((congrArg (fun a => (Sum.inr (.inl a) : I)) hr).trans (hout σ hσ hf).symm)
        exact hne (Sum.inr.inj (Sum.inr.inj (σ.injective h)))
  · intro e
    have h := hentry (.inl (left e)) (.inr (.inr e))
    simpa [pick,matchingMatrix] using h

lemma exists_bipartite_matching_mix (left : A → L) (right : A → R) (w : A → ℚ)
    (hw : ∀ e, 0 ≤ w e) (hleft : ∀ u, matchingLoad left w u ≤ 1) (hright : ∀ v, matchingLoad right w v ≤ 1) :
    ∃ v : Mix (Finset A), distribution v ∧
      (∀ s ∈ v, (∀ a ∈ s.1, 0 < w a) ∧
        ∀ a ∈ s.1, ∀ b ∈ s.1, a ≠ b → left a ≠ left b ∧ right a ≠ right b) ∧
      ∀ a : A, mean v (fun M => if a ∈ M then 1 else 0) = w a := by
  classical
  let I := Equiv.Perm (MatchingIndex A L R)
  obtain ⟨p,M,hp,hsum,hM,hm⟩ := exists_bipartite_matching_marginals left right w hw hleft hright
  let supportMatching (σ : I) := if 0 < p σ then M σ else ∅
  let v : Mix (Finset A) := (univ : Finset I).toList.map fun σ => (supportMatching σ,p σ)
  have hz (σ : I) (hσ : ¬ 0 < p σ) : p σ = 0 := le_antisymm (le_of_not_gt hσ) (hp σ)
  refine ⟨v,⟨?_,?_⟩,?_,?_⟩
  · intro d h
    obtain ⟨σ,_,rfl⟩ := List.mem_map.mp h
    exact hp σ
  · simpa only [v,List.map_map,Function.comp_def,sum_map_toList] using hsum
  · intro d h
    obtain ⟨σ,_,rfl⟩ := List.mem_map.mp h
    by_cases hσ : 0 < p σ
    · simpa [supportMatching,hσ] using hM σ hσ
    · simp [supportMatching,hσ]
  · intro a
    have ha := congrArg (fun t : ℚ => (t : ℝ)) (hm a)
    simp only [Rat.cast_sum,Rat.cast_mul,apply_ite,Rat.cast_zero,Rat.cast_one] at ha
    simp only [mean,v,List.map_map,Function.comp_def,sum_map_toList]
    have h (σ : I) : (p σ : ℝ) * (if a ∈ supportMatching σ then 1 else 0) =
        (p σ : ℝ) * (if a ∈ M σ then 1 else 0) := by
      by_cases hσ : 0 < p σ
      · simp [supportMatching,hσ]
      · simp [hz σ hσ]
    simpa only [h,mul_ite] using ha

end BoundedWeights
