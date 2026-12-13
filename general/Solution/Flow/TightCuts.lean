module

public import Model
import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Tight directed cuts admit a laminar spanning family.

Adapted from forest-augmentation, revision ff10561, generalizing the scalar type.
-/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

@[expose] def directedCutValue {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : E → V) (w : E → 𝕜) (U : Finset V) : 𝕜 :=
  ∑ e, if tail e ∉ U ∧ head e ∈ U then w e else 0

abbrev betweenShoreDifferences {V : Type*} [DecidableEq V]
    (U S : Finset V) (a b : V) : Prop :=
  (a ∈ U \ S ∧ b ∈ S \ U) ∨ (a ∈ S \ U ∧ b ∈ U \ S)

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem directedCutValue_uncross_difference {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : E → V) (w : E → 𝕜) (U S : Finset V) :
    directedCutValue tail head w U + directedCutValue tail head w S -
      (directedCutValue tail head w (U ∩ S) + directedCutValue tail head w (U ∪ S)) =
    ∑ e, if betweenShoreDifferences U S (tail e) (head e) then w e else 0 := by
  classical
  simp only [directedCutValue, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  by_cases ha : tail e ∈ U <;> by_cases hb : head e ∈ U <;>
    by_cases ha' : tail e ∈ S <;> by_cases hb' : head e ∈ S <;>
    simp [betweenShoreDifferences,ha,hb,ha',hb']

@[expose] def LaminarPair {V : Type*} [DecidableEq V] (U S : Finset V) : Prop :=
  U ⊆ S ∨ S ⊆ U ∨ Disjoint U S

private theorem LaminarPair.comm {V : Type*} [DecidableEq V] {U S : Finset V} :
    LaminarPair U S → LaminarPair S U := by
  rintro (h | h | h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)

private theorem laminarPair_inter_union {V : Type*} [DecidableEq V]
    {U S W : Finset V} (hne : (U ∩ S).Nonempty)
    (hu : LaminarPair W U) (hs : LaminarPair W S) :
    LaminarPair W (U ∩ S) ∧ LaminarPair W (U ∪ S) := by
  have hn : ¬ Disjoint U S := fun h => hne.ne_empty (disjoint_iff_inter_eq_empty.mp h)
  rcases hu with hu | hu | hu <;> rcases hs with hs | hs | hs
  · exact ⟨Or.inl (subset_inter hu hs), Or.inl (hu.trans subset_union_left)⟩
  · exact ⟨Or.inr (Or.inl (inter_subset_right.trans hs)), Or.inl (hu.trans subset_union_left)⟩
  · exact ⟨Or.inr (Or.inr (hs.mono_right inter_subset_right)), Or.inl (hu.trans subset_union_left)⟩
  · exact ⟨Or.inr (Or.inl (inter_subset_left.trans hu)), Or.inl (hs.trans subset_union_right)⟩
  · exact ⟨Or.inr (Or.inl (inter_subset_left.trans hu)), Or.inr (Or.inl (union_subset hu hs))⟩
  · exact (hn (hs.mono_left hu)).elim
  · exact ⟨Or.inr (Or.inr (hu.mono_right inter_subset_left)), Or.inl (hs.trans subset_union_right)⟩
  · exact (hn (hu.symm.mono_right hs)).elim
  · exact ⟨Or.inr (Or.inr (hu.mono_right inter_subset_left)), Or.inr (Or.inr (disjoint_union_right.mpr ⟨hu,hs⟩))⟩

private theorem directedCutValue_tight_uncross {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : E → V) (r : V) (k : 𝕜) (x : E → 𝕜) (hx : ∀ e, 0 ≤ x e)
    (hf : ∀ U : Finset V, U.Nonempty → r ∉ U → k ≤ directedCutValue tail head x U)
    (U S : Finset V) (hrU : r ∉ U) (hrS : r ∉ S) (hne : (U ∩ S).Nonempty)
    (hU : directedCutValue tail head x U = k)
    (hS : directedCutValue tail head x S = k) :
    directedCutValue tail head x (U ∩ S) = k ∧
      directedCutValue tail head x (U ∪ S) = k ∧
      ∀ d : E → 𝕜, (∀ e, x e = 0 → d e = 0) →
        directedCutValue tail head d U + directedCutValue tail head d S =
          directedCutValue tail head d (U ∩ S) + directedCutValue tail head d (U ∪ S) := by
  classical
  have hI := hf (U ∩ S) hne (by simp [hrU])
  have hJ := hf (U ∪ S) (hne.mono (inter_subset_left.trans subset_union_left)) (by simp [hrU,hrS])
  have hsub := directedCutValue_uncross_difference tail head x U S
  have hn (e : E) (_ : e ∈ (univ : Finset E)) :
      0 ≤ (if betweenShoreDifferences U S (tail e) (head e) then x e else 0) :=
    by split <;> first | exact hx e | exact le_rfl
  have hsum := sum_nonneg hn
  have hIe : directedCutValue tail head x (U ∩ S) = k := by linarith
  have hJe : directedCutValue tail head x (U ∪ S) = k := by linarith
  have hz : (∑ e, if betweenShoreDifferences U S (tail e) (head e) then x e else 0) = 0 := by
    rw [← hsub,hU,hS,hIe,hJe,sub_self]
  have he := (sum_eq_zero_iff_of_nonneg hn).mp hz
  refine ⟨hIe,hJe,?_⟩
  intro d hd
  apply sub_eq_zero.mp
  rw [directedCutValue_uncross_difference]
  apply sum_eq_zero
  intro e _
  by_cases hb : betweenShoreDifferences U S (tail e) (head e)
  · rw [ite_eq_left hb]
    exact hd e (by simpa [hb] using he e (mem_univ e))
  · exact ite_eq_right hb

/-- A laminar family of tight rooted cuts determines every tight cut equation
on directions supported by the positive arc variables. -/
theorem tight_directed_cuts_laminar {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (tail head : E → V) (r : V) (k : 𝕜) (x : E → 𝕜) (hx : ∀ e, 0 ≤ x e)
    (hf : ∀ U : Finset V, U.Nonempty → r ∉ U → k ≤ directedCutValue tail head x U) :
    ∃ F : Finset (Finset V),
      (∀ U ∈ F, U.Nonempty ∧ r ∉ U ∧ directedCutValue tail head x U = k) ∧
      (∀ U ∈ F, ∀ S ∈ F, LaminarPair U S) ∧
      ∀ d : E → 𝕜, (∀ e, x e = 0 → d e = 0) →
        (∀ U ∈ F, directedCutValue tail head d U = 0) →
        ∀ U : Finset V, U.Nonempty → r ∉ U → directedCutValue tail head x U = k →
          directedCutValue tail head d U = 0 := by
  classical
  let tight (U : Finset V) : Prop :=
    U.Nonempty ∧ r ∉ U ∧ directedCutValue tail head x U = k
  let valid (F : Finset (Finset V)) : Prop :=
    (∀ U ∈ F, tight U) ∧ ∀ U ∈ F, ∀ S ∈ F, LaminarPair U S
  let choices : Finset (Finset (Finset V)) := univ.filter valid
  have hchoices : choices.Nonempty := ⟨∅,by simp [choices,valid]⟩
  obtain ⟨F,hF,hmax⟩ := exists_max_image choices card hchoices
  have hvalid : valid F := (mem_filter.mp hF).2
  refine ⟨F,hvalid.1,hvalid.2,?_⟩
  intro d hd hvanish U hU hrU htU
  by_contra h0
  let violators : Finset (Finset V) :=
    univ.filter (fun S => tight S ∧ directedCutValue tail head d S ≠ 0)
  let crosses (S : Finset V) := F.filter (fun W => ¬ LaminarPair W S)
  have hbad : violators.Nonempty := ⟨U,mem_filter.mpr ⟨mem_univ _,⟨hU,hrU,htU⟩,h0⟩⟩
  obtain ⟨S,hS,hmin⟩ := exists_min_image violators (card ∘ crosses) hbad
  obtain ⟨⟨hneS,hrS,htS⟩,hdS⟩ := (mem_filter.mp hS).2
  have hSn : S ∉ F := fun h => hdS (hvanish S h)
  have hn : (crosses S).Nonempty := by
    by_contra hempty
    have hpair (W : Finset V) (hW : W ∈ F) : LaminarPair W S := by
      by_contra hnot
      exact hempty ⟨W,mem_filter.mpr ⟨hW,hnot⟩⟩
    have hins : valid (insert S F) := by
      constructor
      · intro W hW
        rcases mem_insert.mp hW with rfl | hW
        · exact ⟨hneS,hrS,htS⟩
        · exact hvalid.1 W hW
      · intro A hA B hB
        rcases mem_insert.mp hA with ha | hAF
        · subst A
          rcases mem_insert.mp hB with hb | hBF
          · subst B
            exact Or.inl subset_rfl
          · exact (hpair B hBF).comm
        · rcases mem_insert.mp hB with hb | hBF
          · subst B
            exact hpair A hAF
          · exact hvalid.2 A hAF B hBF
    have h := hmax _ (mem_filter.mpr ⟨mem_univ _,hins⟩)
    rw [card_insert_of_notMem hSn] at h
    omega
  obtain ⟨B,hB⟩ := hn
  obtain ⟨hBF,hBC⟩ := mem_filter.mp hB
  obtain ⟨_,hrB,htB⟩ := hvalid.1 B hBF
  have hinter : (B ∩ S).Nonempty := by
    by_contra hn
    exact hBC (Or.inr (Or.inr (disjoint_iff_inter_eq_empty.mpr
      (not_nonempty_iff_eq_empty.mp hn))))
  obtain ⟨htI,htJ,hmod⟩ :=
    directedCutValue_tight_uncross tail head r k x hx hf B S hrB hrS hinter htB htS
  have hI : crosses (B ∩ S) ⊆ crosses S := by
    intro W hW
    obtain ⟨hWF,hnW⟩ := mem_filter.mp hW
    refine mem_filter.mpr ⟨hWF,fun hl => hnW ?_⟩
    exact (laminarPair_inter_union hinter (hvalid.2 W hWF B hBF) hl).1
  have hJ : crosses (B ∪ S) ⊆ crosses S := by
    intro W hW
    obtain ⟨hWF,hnW⟩ := mem_filter.mp hW
    refine mem_filter.mpr ⟨hWF,fun hl => hnW ?_⟩
    exact (laminarPair_inter_union hinter (hvalid.2 W hWF B hBF) hl).2
  have hz (T : Finset V) (ht : tight T) (hsub : crosses T ⊆ crosses S)
      (hn : LaminarPair B T) : directedCutValue tail head d T = 0 := by
    by_contra hdT
    have hlt := card_lt_card ((ssubset_iff_of_subset hsub).mpr
      ⟨B,hB,fun hm => (mem_filter.mp hm).2 hn⟩)
    exact (not_lt_of_ge (hmin T (mem_filter.mpr ⟨mem_univ _,ht,hdT⟩))) hlt
  have hdI := hz (B ∩ S) ⟨hinter,by simp [hrB],htI⟩ hI (Or.inr (Or.inl inter_subset_left))
  have hdJ := hz (B ∪ S) ⟨hinter.mono (inter_subset_left.trans subset_union_left),
    by simp [hrB,hrS],htJ⟩ hJ (Or.inl subset_union_left)
  exact hdS (by simpa [hvanish B hBF,hdI,hdJ] using hmod d hd)

end WeightedECSS
