module

public import Solution.Flow.LaminarBalances

/-! Round a rooted directed cut point while preserving support and the cost bound.

Adapted from forest-augmentation, revision ff10561, generalizing the scalar type.
-/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

theorem finite_slack_step {I : Type*} [Fintype I]
    (a b : I → 𝕜) (ha : ∀ i, 0 ≤ a i) (hactive : ∀ i, a i = 0 → b i = 0)
    (hneg : ∃ i, b i < 0) :
    ∃ t : 𝕜, 0 < t ∧ (∀ i, 0 ≤ a i + t * b i) ∧
      (∀ i, a i = 0 → a i + t * b i = 0) ∧ ∃ i, 0 < a i ∧ a i + t * b i = 0 := by
  classical
  let decreasing := univ.filter fun i => b i < 0
  obtain ⟨i,hi⟩ := hneg
  have hne : decreasing.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image decreasing (fun i => a i / (-b i)) hne
  have hb (i : I) (hi : b i < 0) : 0 < a i := by
    apply lt_of_le_of_ne (ha i)
    intro h
    exact hi.ne (hactive i h.symm)
  have hjneg := (mem_filter.mp hj).2
  let t := a j / (-b j)
  have ht : 0 < t := div_pos (hb j hjneg) (neg_pos.mpr hjneg)
  refine ⟨t,ht,?_,?_,j,hb j hjneg,?_⟩
  · intro i
    by_cases hi : b i < 0
    · have h := hmin i (mem_filter.mpr ⟨mem_univ _,hi⟩)
      have hi' := (le_div_iff₀ (neg_pos.mpr hi)).mp h
      change t * -b i ≤ a i at hi'
      linarith only [hi']
    · exact add_nonneg (ha i) (mul_nonneg ht.le (le_of_not_gt hi))
  · intro i hi
    rw [hi,hactive i hi,mul_zero,zero_add]
  · have h := (div_mul_cancel₀ (a j) (ne_of_gt (neg_pos.mpr hjneg)))
    change t * -b j = a j at h
    linarith

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem directedCutValue_add_scaled {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : E → V) (x d : E → 𝕜) (t : 𝕜) (U : Finset V) :
    directedCutValue tail head (fun e => x e + t * d e) U =
      directedCutValue tail head x U + t * directedCutValue tail head d U := by
  simp only [directedCutValue, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  split <;> simp_all

theorem integral_rooted_cut_point_in_face {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (tail head : E → V) (r : V) (k : ℤ) (x c : E → 𝕜)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hf : ∀ U : Finset V, U.Nonempty → r ∉ U → (k : 𝕜) ≤ directedCutValue tail head x U) :
    ∃ y : E → 𝕜, (∀ e, y e = 0 ∨ y e = 1) ∧ (∀ e, x e = 0 ∨ x e = 1 → y e = x e) ∧
      (∀ U : Finset V, U.Nonempty → r ∉ U → (k : 𝕜) ≤ directedCutValue tail head y U) ∧
      (∀ U : Finset V, U.Nonempty → r ∉ U → directedCutValue tail head x U = (k : 𝕜) →
        directedCutValue tail head y U = k) ∧
      (∑ e, c e * y e) ≤ ∑ e, c e * x e := by
  classical
  let I := (E ⊕ E) ⊕ {U : Finset V // U.Nonempty ∧ r ∉ U}
  let slack (y : E → 𝕜) : I → 𝕜
    | .inl (.inl e) => y e
    | .inl (.inr e) => 1 - y e
    | .inr U => directedCutValue tail head y U - k
  let change (d : E → 𝕜) : I → 𝕜
    | .inl (.inl e) => d e
    | .inl (.inr e) => -d e
    | .inr U => directedCutValue tail head d U
  let active (y : E → 𝕜) : Finset I := univ.filter fun i => slack y i = 0
  let cost (y : E → 𝕜) := ∑ e, c e * y e
  let admissible (y : E → 𝕜) : Prop :=
    (∀ i, 0 ≤ slack y i) ∧ (∀ i, slack x i = 0 → slack y i = 0) ∧ cost y ≤ cost x
  have hA : admissible x := by
    refine ⟨?_,fun _ h => h,le_rfl⟩
    rintro ((e | e) | ⟨U,hu,hr⟩)
    · exact (hx e).1
    · exact sub_nonneg.mpr (hx e).2
    · exact sub_nonneg.mpr (hf U hu hr)
  let counts := (range (Fintype.card I + 1)).filter fun n =>
    ∃ y, admissible y ∧ (active y).card = n
  have hcount (y : E → 𝕜) (hy : admissible y) : (active y).card ∈ counts := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_,⟨y,hy,rfl⟩⟩
    exact Nat.lt_succ_of_le (card_le_univ _)
  let n := counts.max' ⟨_,hcount x hA⟩
  obtain ⟨y,hy,hn⟩ := (mem_filter.mp (max'_mem counts (H := ⟨_,hcount x hA⟩))).2
  have hb (e : E) : 0 ≤ y e ∧ y e ≤ 1 :=
    ⟨hy.1 (.inl (.inl e)),sub_nonneg.mp (hy.1 (.inl (.inr e)))⟩
  have hcut (U : Finset V) (hu : U.Nonempty) (hr : r ∉ U) :
      (k : 𝕜) ≤ directedCutValue tail head y U :=
    sub_nonneg.mp (hy.1 (.inr ⟨U,hu,hr⟩))
  have hbox_face (e : E) (he : x e = 0 ∨ x e = 1) : y e = x e := by
    rcases he with h | h
    · exact (hy.2.1 (.inl (.inl e)) h).trans h.symm
    · have heq : 1 - y e = 0 := hy.2.1 (.inl (.inr e)) (by change 1 - x e = 0; rw [h,sub_self])
      exact (sub_eq_zero.mp heq).symm.trans h.symm
  have hcut_face (U : Finset V) (hu : U.Nonempty) (hr : r ∉ U)
      (heq : directedCutValue tail head x U = (k : 𝕜)) : directedCutValue tail head y U = k :=
    sub_eq_zero.mp (hy.2.1 (.inr ⟨U,hu,hr⟩) (sub_eq_zero.mpr heq))
  refine ⟨y,?_,hbox_face,hcut,hcut_face,hy.2.2⟩
  by_contra! hnot
  obtain ⟨e,he₀,he₁⟩ := hnot
  have hfrac : ∃ e, 0 < y e ∧ y e < 1 :=
    ⟨e,lt_of_le_of_ne (hb e).1 he₀.symm,lt_of_le_of_ne (hb e).2 he₁⟩
  obtain ⟨d,hd₀,hd₁,hd₂⟩ := fractional_rooted_cut_direction tail head r k y hb hcut hfrac
  have hdir (i : I) : slack y i = 0 → change d i = 0 := by
    rcases i with (e | e) | ⟨U,hu,hr⟩
    · exact fun h => hd₀ e (Or.inl h)
    · intro h
      have h' : 1 - y e = 0 := h
      change -d e = 0
      rw [hd₀ e (Or.inr (sub_eq_zero.mp h').symm),neg_zero]
    · exact fun h => hd₂ U hu hr (sub_eq_zero.mp h)
  let s : 𝕜 := if cost d ≤ 0 then 1 else -1
  have hs : s ≠ 0 := by unfold s; split <;> norm_num
  have hcost : s * cost d ≤ 0 := by
    unfold s
    split
    · simpa
    · rename_i h
      simp [le_of_lt (lt_of_not_ge h)]
  obtain ⟨e',he'⟩ := hd₁
  have hdne : s * d e' ≠ 0 := mul_ne_zero hs he'
  have hneg : ∃ i : I, s * change d i < 0 := by
    rcases lt_or_gt_of_ne hdne with hl | hl
    · exact ⟨.inl (.inl e'),hl⟩
    · exact ⟨.inl (.inr e'),by change s * (-d e') < 0; rw [mul_neg]; exact neg_neg_of_pos hl⟩
  obtain ⟨t,ht,hstep,hkeep,j,hj,hnew⟩ :=
    finite_slack_step (slack y) (fun i => s * change d i) hy.1
      (fun i hi => by rw [hdir i hi,mul_zero]) hneg
  let z (e : E) := y e + (t * s) * d e
  have hz (i : I) : slack z i = slack y i + t * (s * change d i) := by
    rcases i with (e | e) | ⟨U,hu,hr⟩
    · change y e + (t * s) * d e = y e + t * (s * d e)
      rw [mul_assoc]
    · change 1 - (y e + (t * s) * d e) = 1 - y e + t * (s * (-d e))
      ring
    · change directedCutValue tail head z U - k =
        directedCutValue tail head y U - k + t * (s * directedCutValue tail head d U)
      dsimp only [z]
      rw [directedCutValue_add_scaled]
      ring
  have hzc : admissible z := by
    refine ⟨fun i => by rw [hz]; exact hstep i,?_,?_⟩
    · intro i hi
      exact (hz i).trans (hkeep i (hy.2.1 i hi))
    · have hle : cost z ≤ cost y := by
        have heq : cost z = cost y + t * (s * cost d) := by
          simp only [cost,z,mul_add,sum_add_distrib,mul_sum]
          congr 1
          apply sum_congr rfl
          intro f _
          ring
        rw [heq]
        exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le hcost)
      exact hle.trans hy.2.2
  have hsub : active y ⊆ active z := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(hz i).trans (hkeep i (mem_filter.mp hi).2)⟩
  have hss : active y ⊂ active z := (ssubset_iff_of_subset hsub).mpr
    ⟨j,mem_filter.mpr ⟨mem_univ _,(hz j).trans hnew⟩,
      fun h => hj.ne' (mem_filter.mp h).2⟩
  have hmax := le_max' counts (active z).card (hcount z hzc)
  rw [← hn] at hmax
  exact (not_lt_of_ge hmax) (card_lt_card hss)

theorem integral_rooted_cut_point {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (tail head : E → V) (r : V) (k : ℤ) (x c : E → 𝕜)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hf : ∀ U : Finset V, U.Nonempty → r ∉ U → (k : 𝕜) ≤ directedCutValue tail head x U) :
    ∃ y : E → 𝕜, (∀ e, y e = 0 ∨ y e = 1) ∧ (∀ e, x e = 0 → y e = 0) ∧
      (∀ U : Finset V, U.Nonempty → r ∉ U → (k : 𝕜) ≤ directedCutValue tail head y U) ∧
      (∑ e, c e * y e) ≤ ∑ e, c e * x e := by
  obtain ⟨y,hy,hybox,hycut,_,hycost⟩ := integral_rooted_cut_point_in_face tail head r k x c hx hf
  exact ⟨y,hy,fun e he => (hybox e (Or.inl he)).trans he,hycut,hycost⟩

end BoundedWeights
