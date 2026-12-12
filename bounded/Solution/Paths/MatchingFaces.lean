module

public import Solution.Paths.MatchingLoads
public import Solution.Paths.MatchingMatrix
import Solution.Paths.MatchingDecomposition
import Mathlib.Tactic.Ring

/-! The scaled bipartite matching polytope and integral points in its tight faces. -/

public section
noncomputable section
open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

structure MatchingSystem (A L R : Type) where
  left : A → L
  right : A → R

namespace MatchingSystem

variable {A L R : Type} [Fintype A] [Fintype L] [Fintype R]

abbrev Row := Unit ⊕ (A ⊕ (L ⊕ R))

@[expose] def slack (B : MatchingSystem A L R) (w : ℚ) (p : A → ℚ) : Row (A := A) (L := L) (R := R) → ℚ
  | .inl _ => w
  | .inr (.inl e) => p e
  | .inr (.inr (.inl u)) => w - matchingLoad B.left p u
  | .inr (.inr (.inr v)) => w - matchingLoad B.right p v

@[expose] def scaledFeasible (B : MatchingSystem A L R) (w : ℚ) (p : A → ℚ) := ∀ i, 0 ≤ B.slack w p i

omit [Fintype L] [Fintype R] in
lemma scaledFeasible_iff (B : MatchingSystem A L R) (w : ℚ) (p : A → ℚ) :
    B.scaledFeasible w p ↔ 0 ≤ w ∧ (∀ e, 0 ≤ p e) ∧
      (∀ u, matchingLoad B.left p u ≤ w) ∧ (∀ v, matchingLoad B.right p v ≤ w) := by
  refine ⟨fun h => ⟨h (.inl ()),fun e => h (.inr (.inl e)),fun u =>
    sub_nonneg.mp (h (.inr (.inr (.inl u)))),fun v => sub_nonneg.mp (h (.inr (.inr (.inr v))))⟩,?_⟩
  rintro ⟨hw,hp,hl,hr⟩ i
  rcases i with _ | e | u | v
  · exact hw
  · exact hp e
  · exact sub_nonneg.mpr (hl u)
  · exact sub_nonneg.mpr (hr v)

@[expose] def inFace (B : MatchingSystem A L R) (w : ℚ) (p y : A → ℚ) :=
  B.scaledFeasible 1 y ∧ ∀ i, B.slack w p i = 0 → B.slack 1 y i = 0

omit [Fintype L] [Fintype R] in
lemma load_div (f : A → L) (w : ℚ) (p : A → ℚ) (u : L) :
    matchingLoad f (fun a => p a / w) u = matchingLoad f p u / w := by
  simp only [matchingLoad,div_eq_mul_inv,sum_mul]

omit [Fintype L] [Fintype R] in
lemma nonnegative_entry_le_load (f : A → L) (p : A → ℚ) (hp : ∀ e, 0 ≤ p e) (a : A) :
    p a ≤ matchingLoad f p (f a) := by
  unfold matchingLoad
  exact single_le_sum (fun b _ => hp b) (mem_filter.mpr ⟨mem_univ _,rfl⟩)

omit [Fintype L] [Fintype R] in
lemma scaledFeasible_box (B : MatchingSystem A L R) {w : ℚ} {p : A → ℚ} (h : B.scaledFeasible w p) (a : A) :
    0 ≤ p a ∧ p a ≤ w := by
  have h' := (B.scaledFeasible_iff w p).mp h
  exact ⟨h'.2.1 a,(nonnegative_entry_le_load B.left p h'.2.1 a).trans (h'.2.2.1 (B.left a))⟩

omit [Fintype L] [Fintype R] in
lemma normalize_inFace (B : MatchingSystem A L R) {w : ℚ} {p : A → ℚ} (hw : 0 < w)
    (h : B.scaledFeasible w p) : B.inFace w p (fun a => p a / w) := by
  have he (i : Row (A := A) (L := L) (R := R)) : B.slack 1 (fun a => p a / w) i = B.slack w p i / w := by
    rcases i with _ | e | u | v
    · exact (div_self hw.ne').symm
    · rfl
    · simp only [slack,load_div,sub_div,div_self hw.ne']
    · simp only [slack,load_div,sub_div,div_self hw.ne']
  exact ⟨fun i => (he i).symm ▸ div_nonneg (h i) hw.le,
    fun i hi => by rw [he,hi,zero_div]⟩

@[expose] def atom (M : Finset A) (a : A) : ℚ := if a ∈ M then 1 else 0

omit [Fintype L] [Fintype R] in
lemma load_atom (f : A → L) (M : Finset A) (u : L) :
    matchingLoad f (atom M) u = ((M.filter (fun e => f e = u)).card : ℚ) := by
  classical
  unfold matchingLoad atom
  rw [← sum_filter]
  have hs : ((univ.filter (fun a => f a = u)).filter (fun a => a ∈ M)) = M.filter (fun e => f e = u) := by
    ext a
    simp only [mem_filter,mem_univ,true_and]
    exact and_comm
  rw [hs,sum_const,nsmul_eq_mul,mul_one]

omit [Fintype L] [Fintype R] in
lemma atom_load_le_one (f : A → L) (M : Finset A) (h : (↑M : Set A).InjOn f) (u : L) :
    matchingLoad f (atom M) u ≤ 1 := by
  rw [load_atom]
  have hc : (M.filter (fun e => f e = u)).card ≤ 1 := card_le_one.mpr (fun a ha b hb =>
    h (mem_filter.mp ha).1 (mem_filter.mp hb).1 ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
  exact_mod_cast hc

omit [Fintype L] [Fintype R] in
lemma atom_feasible (B : MatchingSystem A L R) (M : Finset A)
    (hl : (↑M : Set A).InjOn B.left) (hr : (↑M : Set A).InjOn B.right) : B.scaledFeasible 1 (atom M) := by
  apply (B.scaledFeasible_iff _ _).mpr
  exact ⟨zero_le_one,fun e => by simp [atom,apply_ite],atom_load_le_one _ _ hl,atom_load_le_one _ _ hr⟩

lemma face_atoms (B : MatchingSystem A L R) {w : ℚ} {p y : A → ℚ}
    (hy : B.inFace w p y) :
    ∃ (weight : Equiv.Perm (MatchingIndex A L R) → ℚ) (parts : Equiv.Perm (MatchingIndex A L R) → Finset A),
      (∀ j, 0 ≤ weight j) ∧ (∑ j, weight j) = 1 ∧
      (∀ j, 0 < weight j → B.inFace w p (atom (parts j))) ∧
      ∀ e, (∑ j, weight j * atom (parts j) e) = y e := by
  classical
  obtain ⟨_,ha,hl,hr⟩ := (B.scaledFeasible_iff 1 y).mp hy.1
  obtain ⟨weight,parts,hWeight,hSum,hMatching,hMean⟩ := exists_bipartite_matching_marginals B.left B.right y ha hl hr
  have hMean' (e : A) : (∑ j, weight j * atom (parts j) e) = y e := hMean e
  have loadMean {I : Type} (f : A → I) (u : I) :
      (∑ j, weight j * matchingLoad f (atom (parts j)) u) = matchingLoad f y u := by
    simp only [matchingLoad,mul_sum,sum_comm (s := (univ : Finset (Equiv.Perm (MatchingIndex A L R)))),hMean']
  have hSlack (i : Row (A := A) (L := L) (R := R)) :
      (∑ j, weight j * B.slack 1 (atom (parts j)) i) = B.slack 1 y i := by
    rcases i with _ | e | u | v
    · simpa only [slack,mul_one] using hSum
    · exact hMean' e
    · simp only [slack,mul_sub,mul_one,sum_sub_distrib,hSum,loadMean]
    · simp only [slack,mul_sub,mul_one,sum_sub_distrib,hSum,loadMean]
  have hAtom (j : Equiv.Perm (MatchingIndex A L R)) (hj : 0 < weight j) : B.scaledFeasible 1 (atom (parts j)) := by
    apply B.atom_feasible
    · intro a ha b hb hEq
      by_contra hn
      exact ((hMatching j hj).2 a ha b hb hn).1 hEq
    · intro a ha b hb hEq
      by_contra hn
      exact ((hMatching j hj).2 a ha b hb hn).2 hEq
  refine ⟨weight,parts,hWeight,hSum,fun j hj => ⟨hAtom j hj,?_⟩,hMean'⟩
  intro i hi
  have hNonneg (k : Equiv.Perm (MatchingIndex A L R)) :
      0 ≤ weight k * B.slack 1 (atom (parts k)) i := by
    rcases (hWeight k).eq_or_lt with hz | hp
    · simp [← hz]
    · exact mul_nonneg (hWeight k) (hAtom k hp i)
  have hZero : (∑ k, weight k * B.slack 1 (atom (parts k)) i) = 0 := (hSlack i).trans (hy.2 i hi)
  exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun k _ => hNonneg k)).mp hZero j (mem_univ _))).resolve_left hj.ne'

lemma lexFace_integral (B : MatchingSystem A L R) {w : ℚ} {p y : A → ℚ}
    (hy : B.inFace w p y) (order : A → ℕ)
    (hLex : ∀ z, B.inFace w p z → ∀ e, (∀ f, order f < order e → z f = y f) → z e ≤ y e) :
    ∀ e, y e = 0 ∨ y e = 1 := by
  classical
  obtain ⟨weight,parts,hWeight,hSum,hPart,hMean⟩ := B.face_atoms hy
  have hAll (n : ℕ) (e : A) (he : order e = n) :
      ∀ j, 0 < weight j → atom (parts j) e = y e := by
    induction n using Nat.strong_induction_on generalizing e with
    | ind n ih =>
      have hBound (j : Equiv.Perm (MatchingIndex A L R)) (hj : 0 < weight j) : atom (parts j) e ≤ y e :=
        hLex _ (hPart j hj) _ (fun f hf => ih (order f) (he ▸ hf) f rfl j hj)
      have hNonneg (j : Equiv.Perm (MatchingIndex A L R)) : 0 ≤ weight j * (y e - atom (parts j) e) := by
        rcases (hWeight j).eq_or_lt with hz | hj
        · simp [← hz]
        · exact mul_nonneg hj.le (sub_nonneg.mpr (hBound j hj))
      have hZero : (∑ j, weight j * (y e - atom (parts j) e)) = 0 := by
        simp only [mul_sub,sum_sub_distrib,← sum_mul,hSum,hMean,one_mul,sub_self]
      intro j hj
      have hz := (sum_eq_zero_iff_of_nonneg (fun k _ => hNonneg k)).mp hZero j (mem_univ _)
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hj.ne')).symm
  obtain ⟨j,hj⟩ : ∃ j, 0 < weight j := by
    by_contra! h
    have hz := sum_nonpos (s := univ) (fun j _ => h j)
    rw [hSum] at hz
    exact zero_lt_one.not_ge hz
  intro e
  rw [← hAll (order e) e rfl j hj]
  by_cases he : e ∈ parts j
  · right; simp [atom,he]
  · left; simp [atom,he]

end MatchingSystem
end BoundedWeights
