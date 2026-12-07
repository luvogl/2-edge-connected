module

public import Solution.Paths.MatchingFaces
import Solution.Flow.FlowEncodingBounds
import Mathlib.Tactic.Linarith

/-! Peel an integral matching by the first active slack to vanish. -/

public section
noncomputable section
open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.MatchingSystem

variable {A L R : Type} [Fintype A] [Fintype L] [Fintype R]

omit [Fintype L] [Fintype R] in
lemma load_sub_multiple (f : A → L) (p y : A → ℚ) (a : ℚ) (u : L) :
    matchingLoad f (fun e => p e-a*y e) u = matchingLoad f p u-a*matchingLoad f y u := by
  simp only [matchingLoad,sum_sub_distrib,mul_sum]

omit [Fintype L] [Fintype R] in
lemma slack_sub_multiple (B : MatchingSystem A L R) (w a : ℚ) (p y : A → ℚ) (i : Row (A := A) (L := L) (R := R)) :
    B.slack (w-a) (fun e => p e-a*y e) i = B.slack w p i-a*B.slack 1 y i := by
  rcases i with _ | e | u | v
  · simp only [slack,mul_one]
  · rfl
  · simp only [slack,load_sub_multiple]; ring
  · simp only [slack,load_sub_multiple]; ring

omit [Fintype L] [Fintype R] in
private lemma load_binary (f : A → L) (y : A → ℚ) (hy : ∀ a, y a = 0 ∨ y a = 1)
    (u : L) (hle : matchingLoad f y u ≤ 1) : matchingLoad f y u = 0 ∨ matchingLoad f y u = 1 := by
  let M := univ.filter (fun a => y a = 1)
  have h : y = atom M := by
    funext a
    rcases hy a with h0 | h1
    · simp [atom,M,h0]
    · simp [atom,M,h1]
  rw [h,load_atom] at hle ⊢
  have hl : (M.filter (fun a => f a = u)).card ≤ 1 := by exact_mod_cast hle
  have hc : (M.filter (fun a => f a = u)).card = 0 ∨ (M.filter (fun a => f a = u)).card = 1 := by omega
  rcases hc with h0 | h1
  · simp [h0]
  · simp [h1]

omit [Fintype L] [Fintype R] in
lemma binary_slack (B : MatchingSystem A L R) {y : A → ℚ} (hf : B.scaledFeasible 1 y)
    (hy : ∀ a, y a = 0 ∨ y a = 1) (i : Row (A := A) (L := L) (R := R)) :
    B.slack 1 y i = 0 ∨ B.slack 1 y i = 1 := by
  have hb := (B.scaledFeasible_iff 1 y).mp hf
  rcases i with _ | a | u | v
  · exact Or.inr rfl
  · exact hy a
  · rcases load_binary B.left y hy u (hb.2.2.1 u) with h | h <;> simp [slack,h]
  · rcases load_binary B.right y hy v (hb.2.2.2 v) with h | h <;> simp [slack,h]

@[expose] def peelCandidate (B : MatchingSystem A L R) (w : ℚ) (p y : A → ℚ)
    (i : Row (A := A) (L := L) (R := R)) : ℚ :=
  if B.slack 1 y i = 1 then B.slack w p i else w

def peelAmount (B : MatchingSystem A L R) (w : ℚ) (p y : A → ℚ) : ℚ :=
  (univ.image (B.peelCandidate w p y)).min' ⟨w,mem_image.mpr ⟨.inl (),mem_univ _,by simp [peelCandidate,slack]⟩⟩

lemma peelAmount_mem (B : MatchingSystem A L R) (w : ℚ) (p y : A → ℚ) :
    ∃ i, B.peelCandidate w p y i = B.peelAmount w p y :=
  by
    have h : B.peelAmount w p y ∈ univ.image (B.peelCandidate w p y) := by
      unfold peelAmount
      exact min'_mem _ _
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact ⟨i,hi⟩

lemma peelAmount_le (B : MatchingSystem A L R) (w : ℚ) (p y : A → ℚ) (i : Row (A := A) (L := L) (R := R)) :
    B.peelAmount w p y ≤ B.peelCandidate w p y i :=
  min'_le _ _ (mem_image_of_mem _ (mem_univ i))

lemma peelAmount_spec (B : MatchingSystem A L R) {w : ℚ} {p y : A → ℚ}
    (hp : B.scaledFeasible w p) (hy : B.inFace w p y) (hBinary : ∀ a, y a = 0 ∨ y a = 1) :
    let a := B.peelAmount w p y
    0 < a ∧ a ≤ w ∧ B.scaledFeasible (w-a) (fun e => p e-a*y e) ∧
      (∀ i, B.slack w p i = 0 → B.slack (w-a) (fun e => p e-a*y e) i = 0) ∧
      ∃ j, B.slack w p j ≠ 0 ∧ B.slack (w-a) (fun e => p e-a*y e) j = 0 := by
  let a := B.peelAmount w p y
  have hLe : a ≤ w := by simpa only [a,peelCandidate,slack,ite_true] using B.peelAmount_le w p y (.inl ())
  have hNew : ∃ i, B.slack 1 y i = 1 ∧ B.slack w p i = a := by
    obtain ⟨i,hi⟩ := B.peelAmount_mem w p y
    by_cases h : B.slack 1 y i = 1
    · exact ⟨i,h,(ite_eq_left h).symm.trans hi⟩
    · exact ⟨.inl (),rfl,(ite_eq_right h).symm.trans hi⟩
  obtain ⟨i,hi,hValue⟩ := hNew
  have hNonzero : B.slack w p i ≠ 0 := by
    intro h
    exact one_ne_zero (hi.symm.trans (hy.2 i h))
  have hpos : 0 < a := hValue ▸ lt_of_le_of_ne (hp i) hNonzero.symm
  refine ⟨hpos,hLe,?_,?_,⟨i,hNonzero,?_⟩⟩
  · intro j
    rw [B.slack_sub_multiple]
    rcases B.binary_slack hy.1 hBinary j with hj | hj
    · simpa only [hj,mul_zero,sub_zero] using hp j
    · have hBound := B.peelAmount_le w p y j
      simpa only [hj,mul_one,sub_nonneg,peelCandidate,ite_true] using hBound
  · intro j hj
    rw [B.slack_sub_multiple,hj,hy.2 j hj,mul_zero,sub_zero]
  · rw [B.slack_sub_multiple,hValue,hi,mul_one,sub_self]

def tight (B : MatchingSystem A L R) (w : ℚ) (p : A → ℚ) : Finset (Row (A := A) (L := L) (R := R)) :=
  univ.filter (fun i => B.slack w p i = 0)

lemma peel_tight_progress (B : MatchingSystem A L R) {w : ℚ} {p y : A → ℚ}
    (hp : B.scaledFeasible w p) (hy : B.inFace w p y) (hBinary : ∀ a, y a = 0 ∨ y a = 1) :
    let a := B.peelAmount w p y
    (B.tight w p).card < (B.tight (w-a) (fun e => p e-a*y e)).card := by
  let a := B.peelAmount w p y
  have h := B.peelAmount_spec hp hy hBinary
  obtain ⟨j,hOld,hNew⟩ := h.2.2.2.2
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · exact fun i hi => mem_filter.mpr ⟨mem_univ _,h.2.2.2.1 _ (mem_filter.mp hi).2⟩
  · intro he
    have hj : j ∈ B.tight (w-a) (fun e => p e-a*y e) := mem_filter.mpr ⟨mem_univ _,hNew⟩
    have hOldMem : j ∈ B.tight w p := he.symm ▸ hj
    change j ∈ univ.filter (fun i => B.slack w p i = 0) at hOldMem
    exact hOld (mem_filter.mp hOldMem).2

end BoundedWeights.MatchingSystem
