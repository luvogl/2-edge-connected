module

public import Solution.Paths.MatchingLoads
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix

/-! Complete a labelled fractional matching to a doubly stochastic matrix. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.decEq Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

variable {A L R : Type} [Fintype A] [Fintype L] [Fintype R]

abbrev MatchingIndex (A L R : Type) := L ⊕ (R ⊕ A)

@[expose] def matchingMatrix (left : A → L) (right : A → R) (w : A → ℚ) :
    Matrix (MatchingIndex A L R) (MatchingIndex A L R) ℚ := by
  classical
  exact fun i j => match i,j with
    | .inl u,.inl v => if u = v then 1 - matchingLoad left w u else 0
    | .inl u,.inr (.inr e) => if left e = u then w e else 0
    | .inr (.inl v),.inl u => ∑ e, if left e = u ∧ right e = v then w e else 0
    | .inr (.inl u),.inr (.inl v) => if u = v then 1 - matchingLoad right w u else 0
    | .inr (.inr e),.inr (.inl v) => if right e = v then w e else 0
    | .inr (.inr e),.inr (.inr f) => if e = f then 1 - w e else 0
    | _,_ => 0

omit [Fintype L] in
private lemma cross_sum_left (left : A → L) (right : A → R) (w : A → ℚ) (u : L) :
    (∑ v : R, ∑ e : A, if left e = u ∧ right e = v then w e else 0) = matchingLoad left w u := by
  classical
  rw [sum_comm, matchingLoad, sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases h : left e = u <;> simp [h]

omit [Fintype R] in
private lemma cross_sum_right (left : A → L) (right : A → R) (w : A → ℚ) (v : R) :
    (∑ u : L, ∑ e : A, if left e = u ∧ right e = v then w e else 0) = matchingLoad right w v := by
  classical
  rw [sum_comm, matchingLoad, sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases h : right e = v <;> simp [h]

lemma matchingMatrix_doublyStochastic (left : A → L) (right : A → R) (w : A → ℚ)
    (hw : ∀ e, 0 ≤ w e) (hleft : ∀ u, matchingLoad left w u ≤ 1) (hright : ∀ v, matchingLoad right w v ≤ 1) :
    matchingMatrix left right w ∈ doublyStochastic ℚ (MatchingIndex A L R) := by
  classical
  have hone (e : A) : w e ≤ 1 := by
    apply le_trans _ (hleft (left e))
    exact single_le_sum (fun f _ => hw f) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  have hLoadLeft (u : L) : (∑ e, if left e = u then w e else 0) = matchingLoad left w u := by
    rw [matchingLoad,sum_filter]
  have hLoadRight (v : R) : (∑ e, if right e = v then w e else 0) = matchingLoad right w v := by
    rw [matchingLoad,sum_filter]
  apply mem_doublyStochastic_iff_sum.mpr
  refine ⟨?_,?_,?_⟩
  · rintro (u | v | e) (u' | v' | e')
    all_goals simp only [matchingMatrix]
    all_goals
      first
      | exact le_rfl
      | exact sum_nonneg fun f _ => by split <;> simp [hw]
      | split <;> simp [hw,hleft,hright,hone]
  · rintro (u | v | e)
    · simp [Fintype.sum_sum_type,matchingMatrix,hLoadLeft]
    · simp [Fintype.sum_sum_type,matchingMatrix,cross_sum_right]
    · simp [Fintype.sum_sum_type,matchingMatrix]
  · rintro (u | v | e)
    · simp [Fintype.sum_sum_type,matchingMatrix,cross_sum_left]
    · simp [Fintype.sum_sum_type,matchingMatrix,hLoadRight]
    · simp [Fintype.sum_sum_type,matchingMatrix]

end BoundedWeights
