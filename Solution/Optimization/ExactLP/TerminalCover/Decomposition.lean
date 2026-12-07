module

public import Solution.Optimization.ExactLP.TerminalCover.IsolateSplit
public import Solution.Optimization.ExactLP.TerminalCover.PerfectMatching
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.TerminalCover.IsolateSplit
import all Solution.Optimization.ExactLP.TerminalCover.PerfectMatching

/-! # Capacitated matching and terminal-cover decompositions -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

/-! ### Matchings with unsaturated vertices -/

noncomputable section
open Classical

private def matchingShoreDiff {V : Type*} [DecidableEq V] (U W : Finset V) : Finset V :=
  (U \ W) ∪ (W \ U)

private theorem odd_matchingShoreDiff {V : Type*} [DecidableEq V] (U W : Finset V)
    (h : Odd (U.card + W.card)) : Odd (matchingShoreDiff U W).card := by
  have hd : Disjoint (U \ W) (W \ U) := by
    rw [disjoint_left]
    exact fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_sdiff.mp h₂).1
  have hU := card_sdiff_add_card_inter U W
  have hW := card_sdiff_add_card_inter W U
  rw [inter_comm W U] at hW
  unfold matchingShoreDiff
  rw [card_union_of_disjoint hd]
  rw [Nat.odd_iff] at h ⊢
  omega

private theorem matchingCut_empty {V E : Type*} [Fintype E] (ends : E → V × V) :
    matchingCut ends ∅ = ∅ := by
  ext e
  simp [mem_matchingCut,separatesEndpoints]

private theorem matchingCut_diff_mass_le {V E K : Type*} [DecidableEq V] [Fintype E]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ends : E → V × V) (x : E → K) (hx : ∀ e, 0 ≤ x e) (U W : Finset V) :
    (∑ e ∈ matchingCut ends (matchingShoreDiff U W), x e) ≤
      (∑ e ∈ matchingCut ends U, x e) + ∑ e ∈ matchingCut ends W, x e := by
  classical
  have hsub : matchingCut ends (matchingShoreDiff U W) ⊆ matchingCut ends U ∪ matchingCut ends W := by
    intro e he
    simp only [mem_matchingCut,separatesEndpoints,matchingShoreDiff,mem_union,mem_sdiff] at he ⊢
    tauto
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hx e)).trans ?_
  have hn : 0 ≤ ∑ e ∈ matchingCut ends U ∩ matchingCut ends W, x e :=
    sum_nonneg fun e _ => hx e
  have h := sum_union_inter (s₁ := matchingCut ends U) (s₂ := matchingCut ends W) (f := x)
  linarith

private def matchingDeficit {V E K : Type*} [Fintype E] [AddCommMonoid K] [One K] [Sub K]
    (ends : E → V × V) (x : E → K) (v : V) : K :=
  1 - ∑ e ∈ matchingCut ends {v}, x e

private def FractionalMatching {V E K : Type*} [Fintype E] [AddCommMonoidWithOne K] [Sub K] [LE K]
    (ends : E → V × V) (x : E → K) : Prop :=
  (∀ e, 0 ≤ x e) ∧ (∀ v, (∑ e ∈ matchingCut ends {v}, x e) ≤ 1) ∧
    ∀ U : Finset V, Odd U.card →
      1 ≤ (∑ v ∈ U, matchingDeficit ends x v) + ∑ e ∈ matchingCut ends U, x e

private def doubledMatchingEnds {V E : Type*} (ends : E → V × V) :
    (E ⊕ E) ⊕ V → (V ⊕ V) × (V ⊕ V)
  | .inl (.inl e) => (Sum.inl (ends e).1,Sum.inl (ends e).2)
  | .inl (.inr e) => (Sum.inr (ends e).1,Sum.inr (ends e).2)
  | .inr v => (Sum.inl v,Sum.inr v)

private def doubledMatchingWeight {V E K : Type*} [Fintype E] [AddCommMonoid K] [One K] [Sub K]
    (ends : E → V × V) (x : E → K) : (E ⊕ E) ⊕ V → K
  | .inl (.inl e) | .inl (.inr e) => x e
  | .inr v => matchingDeficit ends x v

private theorem doubledMatchingEnds_loopless {V E : Type*} (ends : E → V × V)
    (hn : ∀ e, (ends e).1 ≠ (ends e).2) :
    ∀ e, (doubledMatchingEnds ends e).1 ≠ (doubledMatchingEnds ends e).2 := by
  rintro ((e | e) | v) <;> simp [doubledMatchingEnds,hn]

private theorem doubledMatchingCut_eq {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → V × V) (U : Finset (V ⊕ V)) :
    matchingCut (doubledMatchingEnds ends) U =
      ((matchingCut ends U.toLeft).disjSum (matchingCut ends U.toRight)).disjSum
        (matchingShoreDiff U.toLeft U.toRight) := by
  ext e
  rcases e with (e | e) | v <;>
    simp [mem_matchingCut,doubledMatchingEnds,separatesEndpoints,matchingShoreDiff]

private theorem doubledMatchingCut_sum {V E K : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommMonoidWithOne K] [Sub K]
    (ends : E → V × V) (x : E → K) (U : Finset (V ⊕ V)) :
    (∑ e ∈ matchingCut (doubledMatchingEnds ends) U, doubledMatchingWeight ends x e) =
      (∑ e ∈ matchingCut ends U.toLeft, x e) + (∑ e ∈ matchingCut ends U.toRight, x e) +
        ∑ v ∈ matchingShoreDiff U.toLeft U.toRight, matchingDeficit ends x v := by
  rw [doubledMatchingCut_eq,sum_disjSum,sum_disjSum]
  rfl

private theorem doubled_singleton_left {V : Type*} (v : V) :
    ({Sum.inl v} : Finset (V ⊕ V)).toLeft = {v} ∧
      ({Sum.inl v} : Finset (V ⊕ V)).toRight = ∅ := by
  constructor <;> ext w <;> simp

private theorem doubled_singleton_right {V : Type*} (v : V) :
    ({Sum.inr v} : Finset (V ⊕ V)).toLeft = ∅ ∧
      ({Sum.inr v} : Finset (V ⊕ V)).toRight = {v} := by
  constructor <;> ext w <;> simp

private theorem doubledMatching_feasible {V E K : Type*} [Fintype V] [Fintype E]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ends : E → V × V) (x : E → K) (hx : FractionalMatching ends x) :
    FractionalPerfectMatching (doubledMatchingEnds ends) (doubledMatchingWeight ends x) := by
  classical
  have hd (v : V) : 0 ≤ matchingDeficit ends x v := sub_nonneg.mpr (hx.2.1 v)
  refine ⟨?_,?_,?_⟩
  · rintro ((e | e) | v)
    · exact hx.1 e
    · exact hx.1 e
    · exact hd v
  · rintro (v | v)
    · rw [doubledMatchingCut_sum]
      simp [(doubled_singleton_left v).1,(doubled_singleton_left v).2,matchingShoreDiff,
        matchingCut_empty,matchingDeficit]
    · rw [doubledMatchingCut_sum]
      simp [(doubled_singleton_right v).1,(doubled_singleton_right v).2,matchingShoreDiff,
        matchingCut_empty,matchingDeficit]
  · intro U hU
    have hodd := odd_matchingShoreDiff U.toLeft U.toRight (card_toLeft_add_card_toRight ▸ hU)
    have hy := hx.2.2 (matchingShoreDiff U.toLeft U.toRight) hodd
    have hz := matchingCut_diff_mass_le ends x hx.1 U.toLeft U.toRight
    rw [doubledMatchingCut_sum]
    linarith

private theorem doubledMatching_first_degree {V E : Type*} [Fintype V] [Fintype E]
    (ends : E → V × V) (M : Finset ((E ⊕ E) ⊕ V))
    (hM : LabelPerfectMatching (doubledMatchingEnds ends) M) (v : V) :
    (M.toLeft.toLeft ∩ matchingCut ends {v}).card + (M.toRight ∩ {v}).card = 1 := by
  classical
  let S := M ∩ matchingCut (doubledMatchingEnds ends) {Sum.inl v}
  have hS : S.card = 1 := by
    convert hM (.inl v) using 1
    congr 1
    ext e
    simp only [S,mem_inter]
  have hL : S.toLeft.toLeft = M.toLeft.toLeft ∩ matchingCut ends {v} := by
    unfold S
    rw [doubledMatchingCut_eq,toLeft_inter,toLeft_disjSum,toLeft_inter,toLeft_disjSum]
    rw [(doubled_singleton_left v).1]
  have hR : S.toLeft.toRight = ∅ := by
    unfold S
    rw [doubledMatchingCut_eq,toLeft_inter,toLeft_disjSum,toRight_inter,toRight_disjSum]
    simp [(doubled_singleton_left v).2,matchingCut_empty]
  have hV : S.toRight = M.toRight ∩ {v} := by
    unfold S
    rw [doubledMatchingCut_eq,toRight_inter,toRight_disjSum]
    simp [(doubled_singleton_left v).1,(doubled_singleton_left v).2,matchingShoreDiff]
  have h := card_toLeft_add_card_toRight (u := S)
  have h' := card_toLeft_add_card_toRight (u := S.toLeft)
  rw [hS,hV] at h
  rw [hL,hR,card_empty,add_zero] at h'
  exact h' ▸ h

private def matchingIncidencesWithSaturation {V E K : Type*} [Fintype E] [AddCommMonoidWithOne K]
    (ends : E → V × V) (x : E → K) : Set (E → K) :=
  {z | ∃ J : Finset E, (∀ v, (J ∩ matchingCut ends {v}).card ≤ 1) ∧
    (∀ v, (∑ e ∈ matchingCut ends {v}, x e) = 1 → (J ∩ matchingCut ends {v}).card = 1) ∧
    matchingIncidence J = z}

/-- Duplicate the graph and match its unused degree through a separate label
joining each vertex to its copy. Projecting one copy preserves all marginals. -/
private theorem fractional_matching_hull_with_saturation {V E K : Type*} [Fintype V] [Fintype E]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ends : E → V × V) (x : E → K) (hn : ∀ e, (ends e).1 ≠ (ends e).2)
    (hx : FractionalMatching ends x) : x ∈ convexHull K (matchingIncidencesWithSaturation ends x) := by
  classical
  let D := doubledMatchingEnds ends
  let y := doubledMatchingWeight ends x
  have hh := fractional_perfect_matching_hull D y (doubledMatchingEnds_loopless ends hn)
    (doubledMatching_feasible ends x hx)
  obtain ⟨ι,inst,z,w,hz,_,hw,ht,hm⟩ := eq_pos_convex_span_of_mem_convexHull hh
  let M (i : ι) := Classical.choose (hz (Set.mem_range_self i))
  have hM (i : ι) : LabelPerfectMatching D (M i) ∧ matchingIncidence (M i) = z i :=
    Classical.choose_spec (hz (Set.mem_range_self i))
  let A (i : ι) := (M i).toLeft.toLeft
  have hmass (e : (E ⊕ E) ⊕ V) :
      (∑ i, if e ∈ M i then w i else 0) = y e := by
    have hv := congrArg (fun p : ((E ⊕ E) ⊕ V) → K => p e) hm
    change (∑ i, w i • z i) e = y e at hv
    rw [matching_eval_sum] at hv
    refine (sum_congr rfl (fun i _ => ?_)).trans hv
    rw [← (hM i).2,Pi.smul_apply,smul_eq_mul]
    unfold matchingIncidence
    by_cases he : e ∈ M i <;> simp [he]
  have hpositive (e : (E ⊕ E) ⊕ V) (i : ι) (he : e ∈ M i) : 0 < y e := by
    rw [← hmass]
    have le := single_le_sum (f := fun j => if e ∈ M j then w j else 0)
      (fun j _ => by split <;> simp [(hw j).le]) (mem_univ i)
    rw [ite_eq_left he] at le
    exact (hw i).trans_le le
  refine mem_convexHull_of_exists_fintype w (fun i => matchingIncidence (A i))
    (fun i => (hw i).le) ht ?_ ?_
  · intro i
    refine ⟨A i,?_,?_,rfl⟩
    · intro v
      have hh := doubledMatching_first_degree ends (M i) (hM i).1 v
      change (A i ∩ matchingCut ends {v}).card + ((M i).toRight ∩ {v}).card = 1 at hh
      exact Nat.le.intro hh
    · intro v hsat
      have hnone : Sum.inr v ∉ M i := by
        intro he
        have hp := hpositive (.inr v) i he
        change 0 < matchingDeficit ends x v at hp
        simp [matchingDeficit,hsat] at hp
      have h0 : (M i).toRight ∩ {v} = ∅ := by
        ext u
        simp only [mem_inter,mem_toRight,mem_singleton,notMem_empty,iff_false]
        rintro ⟨hu,rfl⟩
        exact hnone hu
      have hh := doubledMatching_first_degree ends (M i) (hM i).1 v
      rw [h0,card_empty,add_zero] at hh
      exact hh
  · ext e
    rw [matching_eval_sum]
    change (∑ i, w i * matchingIncidence (A i) e) = y (.inl (.inl e))
    refine (sum_congr rfl (fun i _ => ?_)).trans (hmass (.inl (.inl e)))
    have he (i : ι) : e ∈ A i ↔ Sum.inl (Sum.inl e) ∈ M i := by simp [A]
    unfold matchingIncidence
    by_cases hh : e ∈ A i
    · rw [ite_eq_left hh,ite_eq_left ((he i).mp hh),mul_one]
    · rw [ite_eq_right hh,ite_eq_right (fun h => hh ((he i).mpr h)),mul_zero]

end


/-! ### The capacitated b-matching graph -/

noncomputable section
open Classical

private theorem matchingCut_sum_ite {V E K : Type*} [Fintype E] [AddCommMonoid K]
    (ends : E → V × V) (x : E → K) (S : Finset V) :
    (∑ e ∈ matchingCut ends S, x e) = ∑ e, if separatesEndpoints S (ends e) then x e else 0 := by
  rw [matchingCut,sum_filter]

private def matchingEndVertex {V E : Type*} (ends : E → V × V) : E ⊕ E → V
  | .inl e => (ends e).1
  | .inr e => (ends e).2

private def matchingEndLabel {E : Type*} : E ⊕ E → E := Sum.elim id id

private abbrev MatchingSlots {V : Type*} (b : V → ℕ) := Σ v : V, Fin (b v)

private abbrev CapacityMatchingVertex (E : Type*) {V : Type*} (b : V → ℕ) :=
  (E ⊕ E) ⊕ MatchingSlots b

private abbrev CapacityMatchingLabel {V E : Type*} (ends : E → V × V) (b : V → ℕ) :=
  E ⊕ (Σ r : E ⊕ E, Fin (b (matchingEndVertex ends r)))

private def capacityMatchingEnds {V E : Type*} (ends : E → V × V) (b : V → ℕ) :
    CapacityMatchingLabel ends b → CapacityMatchingVertex E b × CapacityMatchingVertex E b
  | .inl e => (.inl (.inl e),.inl (.inr e))
  | .inr ⟨r,j⟩ => (.inl r,.inr ⟨matchingEndVertex ends r,j⟩)

private def capacitySlotWeight {V E K : Type*} [NatCast K] [Div K]
    (ends : E → V × V) (b : V → ℕ) (x : E → K) (r : E ⊕ E) : K :=
  x (matchingEndLabel r) / (b (matchingEndVertex ends r) : K)

private def capacityMatchingWeight {V E K : Type*} [NatCast K] [One K] [Sub K] [Div K]
    (ends : E → V × V) (b : V → ℕ) (x : E → K) : CapacityMatchingLabel ends b → K
  | .inl e => 1 - x e
  | .inr ⟨r,_⟩ => capacitySlotWeight ends b x r

private theorem capacityMatchingEnds_loopless {V E : Type*} (ends : E → V × V) (b : V → ℕ) :
    ∀ e, (capacityMatchingEnds ends b e).1 ≠ (capacityMatchingEnds ends b e).2 := by
  rintro (e | ⟨r,j⟩) <;> simp [capacityMatchingEnds]

private theorem matchingEndVertex_sum {V E K : Type*} [Fintype E] [AddCommMonoid K]
    (ends : E → V × V) (x : E → K) (hn : ∀ e, (ends e).1 ≠ (ends e).2) (v : V) :
    (∑ r : E ⊕ E, if matchingEndVertex ends r = v then x (matchingEndLabel r) else 0) =
      ∑ e ∈ matchingCut ends {v}, x e := by
  classical
  rw [Fintype.sum_sum_type,← sum_add_distrib]
  have he : univ.filter (fun e => (ends e).1 = v ∨ (ends e).2 = v) = matchingCut ends {v} := by
    ext e
    simp [matchingCut_singleton_mem ends hn]
  rw [← he,sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases h₁ : (ends e).1 = v <;> by_cases h₂ : (ends e).2 = v
  · exact (hn e (h₁.trans h₂.symm)).elim
  · simp [matchingEndVertex,matchingEndLabel,h₁,h₂]
  · simp [matchingEndVertex,matchingEndLabel,h₁,h₂]
  · simp [matchingEndVertex,h₁,h₂]

private theorem capacity_zero_degree_label {V E K : Type*} [Fintype E]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ends : E → V × V) (b : V → ℕ) (x : E → K) (hn : ∀ e, (ends e).1 ≠ (ends e).2)
    (hx : ∀ e, 0 ≤ x e) (hb : ∀ v, (∑ e ∈ matchingCut ends {v}, x e) ≤ b v)
    (r : E ⊕ E) (hzero : b (matchingEndVertex ends r) = 0) :
    x (matchingEndLabel r) = 0 := by
  classical
  have hv : matchingEndLabel r ∈ matchingCut ends {matchingEndVertex ends r} := by
    rw [matchingCut_singleton_mem ends hn]
    rcases r with e | e
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h := (single_le_sum (fun e _ => hx e) hv).trans (hb (matchingEndVertex ends r))
  rw [hzero,Nat.cast_zero] at h
  exact le_antisymm h (hx _)

private theorem capacity_end_degree {V E K : Type*} [Fintype E] [Field K]
    [LinearOrder K] [IsStrictOrderedRing K]
    (ends : E → V × V) (b : V → ℕ) (x : E → K) (hn : ∀ e, (ends e).1 ≠ (ends e).2)
    (hx : ∀ e, 0 ≤ x e) (hb : ∀ v, (∑ e ∈ matchingCut ends {v}, x e) ≤ b v)
    (r : E ⊕ E) :
    (∑ e ∈ matchingCut (capacityMatchingEnds ends b) {Sum.inl r}, capacityMatchingWeight ends b x e) = 1 := by
  classical
  have hcut := fun e => matchingCut_singleton_mem (capacityMatchingEnds ends b)
    (capacityMatchingEnds_loopless ends b) (Sum.inl r) e
  have heq : matchingCut (capacityMatchingEnds ends b) {Sum.inl r} =
      ({matchingEndLabel r} : Finset E).disjSum
        (univ.filter fun s : Σ q : E ⊕ E, Fin (b (matchingEndVertex ends q)) => s.1 = r) := by
    ext e
    cases e with
    | inl e =>
      cases r with
      | inl q => simp [hcut,capacityMatchingEnds,matchingEndLabel]
      | inr q => simp [hcut,capacityMatchingEnds,matchingEndLabel]
    | inr s => simp [hcut,capacityMatchingEnds]
  rw [heq,sum_disjSum,sum_singleton,sum_filter,Fintype.sum_sigma]
  simp only [capacityMatchingWeight]
  have hs (q : E ⊕ E) : (∑ _ : Fin (b (matchingEndVertex ends q)),
      if q = r then capacitySlotWeight ends b x q else 0) =
        if q = r then (b (matchingEndVertex ends q) : K) * capacitySlotWeight ends b x q else 0 := by
    by_cases h : q = r <;> simp [h,nsmul_eq_mul]
  simp only [hs,sum_ite_eq',mem_univ,ite_true]
  change 1 - x (matchingEndLabel r) +
    (b (matchingEndVertex ends r) : K) * capacitySlotWeight ends b x r = 1
  by_cases h : b (matchingEndVertex ends r) = 0
  · simp [h,capacity_zero_degree_label ends b x hn hx hb r h]
  · have hn' : (b (matchingEndVertex ends r) : K) ≠ 0 := by exact_mod_cast h
    rw [capacitySlotWeight,mul_comm _ (_ / _),div_mul_cancel₀ _ hn']
    ring

private theorem capacity_slot_degree {V E K : Type*} [Fintype E] [Field K]
    [LinearOrder K] [IsStrictOrderedRing K]
    (ends : E → V × V) (b : V → ℕ) (x : E → K) (hn : ∀ e, (ends e).1 ≠ (ends e).2)
    (v : V) (j : Fin (b v)) :
    (∑ e ∈ matchingCut (capacityMatchingEnds ends b) {Sum.inr ⟨v,j⟩},
      capacityMatchingWeight ends b x e) = (∑ e ∈ matchingCut ends {v}, x e) / (b v : K) := by
  classical
  have hcut := fun e => matchingCut_singleton_mem (capacityMatchingEnds ends b)
    (capacityMatchingEnds_loopless ends b) (Sum.inr ⟨v,j⟩) e
  have heq : matchingCut (capacityMatchingEnds ends b) {Sum.inr ⟨v,j⟩} =
      (∅ : Finset E).disjSum (univ.filter fun s : Σ q : E ⊕ E, Fin (b (matchingEndVertex ends q)) =>
        (⟨matchingEndVertex ends s.1,s.2⟩ : MatchingSlots b) = ⟨v,j⟩) := by
    ext e
    rcases e with e | ⟨r,t⟩ <;> simp [hcut,capacityMatchingEnds]
  rw [heq,sum_disjSum,sum_empty,zero_add,sum_filter,Fintype.sum_sigma,← matchingEndVertex_sum ends x hn v]
  simp only [div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro r _
  have hrow (v' : V) (j' : Fin (b v')) :
      (∑ t : Fin (b (matchingEndVertex ends r)),
        if (⟨matchingEndVertex ends r,t⟩ : MatchingSlots b) = ⟨v',j'⟩
        then capacitySlotWeight ends b x r else 0) =
      (if matchingEndVertex ends r = v' then x (matchingEndLabel r) else 0) * ((b v' : K)⁻¹) := by
    by_cases h : matchingEndVertex ends r = v'
    · subst v'
      simp [capacitySlotWeight,div_eq_mul_inv,heq_eq_eq]
    · have hn (t : Fin (b (matchingEndVertex ends r))) :
          (⟨matchingEndVertex ends r,t⟩ : MatchingSlots b) ≠ ⟨v',j'⟩ := fun he =>
        h (congrArg Sigma.fst he)
      simp [hn,h]
  exact hrow v j

end


noncomputable section
open Classical

private def matchingInternal {V E : Type*} [Fintype E] (ends : E → V × V)
    (U : Finset V) : Finset E := univ.filter (fun e => (ends e).1 ∈ U ∧ (ends e).2 ∈ U)

private theorem cut_and_deficit_as_internal {V E K : Type*} [Fintype E]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ends : E → V × V) (x : E → K) (hn : ∀ e, (ends e).1 ≠ (ends e).2) (U : Finset V) :
    (∑ v ∈ U, matchingDeficit ends x v) + (∑ e ∈ matchingCut ends U, x e) =
      (U.card : K) - 2 * (∑ e ∈ matchingInternal ends U, x e) := by
  classical
  have hs : (∑ v ∈ U, ∑ e ∈ matchingCut ends {v}, x e) =
      2 * (∑ e ∈ matchingInternal ends U, x e) + ∑ e ∈ matchingCut ends U, x e := by
    simp only [matchingCut_sum_ite]
    rw [sum_comm,matchingInternal,sum_filter,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    have hterm (v : V) :
        (if separatesEndpoints {v} (ends e) then x e else 0) =
          (if v = (ends e).1 then x e else 0) + (if v = (ends e).2 then x e else 0) := by
      by_cases hv : v = (ends e).1 <;> by_cases hw : v = (ends e).2
      · exact (hn e (hv.symm.trans hw)).elim
      · simp [separatesEndpoints,eq_comm,hv,hn e]
      · simp [separatesEndpoints,eq_comm,hw,hn e]
      · simp [separatesEndpoints,eq_comm,hv,hw]
    have hh := sum_congr (s₁ := U) rfl (fun v _ => hterm v)
    rw [hh,sum_add_distrib,sum_ite_eq',sum_ite_eq']
    by_cases ha : (ends e).1 ∈ U <;> by_cases hb : (ends e).2 ∈ U <;>
      simp [separatesEndpoints,ha,hb,two_mul]
  unfold matchingDeficit
  rw [sum_sub_distrib,hs]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  ring

private def capacitySlotsSelected {V : Type*} (b : V → ℕ) (B : Finset (MatchingSlots b)) (v : V) :
    Finset (Fin (b v)) := univ.filter (fun j => (⟨v,j⟩ : MatchingSlots b) ∈ B)

private theorem capacitySlotsSelected_card_le {V : Type*} (b : V → ℕ)
    (B : Finset (MatchingSlots b)) (v : V) : (capacitySlotsSelected b B v).card ≤ b v := by
  simpa using card_le_card (subset_univ (capacitySlotsSelected b B v))

private theorem capacitySlotsSelected_card_sum {V : Type*} [Fintype V] (b : V → ℕ)
    (B : Finset (MatchingSlots b)) : B.card = ∑ v, (capacitySlotsSelected b B v).card := by
  have h : B.card = ∑ s : MatchingSlots b, if s ∈ B then (1 : ℕ) else 0 := by
    rw [sum_boole,filter_mem_eq_inter,univ_inter]
    rfl
  rw [h,Fintype.sum_sigma]
  apply sum_congr rfl
  intro v _
  rw [sum_boole]
  rfl

private def capacityActiveMass {V E K : Type*} [AddCommMonoid K]
    (ends : E → V × V) (x : E → K) (A : Finset (E ⊕ E)) (v : V) : K :=
  ∑ r ∈ A.filter (fun r => matchingEndVertex ends r = v), x (matchingEndLabel r)

private theorem capacityActiveMass_bound {V E K : Type*} [Fintype E] [Field K]
    [LinearOrder K] [IsStrictOrderedRing K]
    (ends : E → V × V) (x : E → K) (hn : ∀ e, (ends e).1 ≠ (ends e).2) (hx : ∀ e, 0 ≤ x e)
    (A : Finset (E ⊕ E)) (v : V) :
    0 ≤ capacityActiveMass ends x A v ∧
      capacityActiveMass ends x A v ≤ ∑ e ∈ matchingCut ends {v}, x e := by
  classical
  unfold capacityActiveMass
  refine ⟨sum_nonneg (fun r _ => hx (matchingEndLabel r)),?_⟩
  rw [← matchingEndVertex_sum ends x hn v,← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg _ (fun r _ _ => hx (matchingEndLabel r))
  intro r hr
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hr).2⟩

private theorem capacityActiveMass_group {V E K : Type*} [Fintype V] [NonAssocSemiring K]
    (ends : E → V × V) (x : E → K) (A : Finset (E ⊕ E)) (a : V → K) :
    (∑ r ∈ A, a (matchingEndVertex ends r) * x (matchingEndLabel r)) =
    ∑ v, a v * capacityActiveMass ends x A v := by
  classical
  have h := sum_fiberwise_of_maps_to (s := A) (t := (univ : Finset V))
    (g := matchingEndVertex ends) (fun _ _ => mem_univ _)
    (fun r => a (matchingEndVertex ends r) * x (matchingEndLabel r))
  rw [← h]
  apply sum_congr rfl
  intro v _
  rw [capacityActiveMass,mul_sum]
  apply sum_congr rfl
  intro r hr
  rw [(mem_filter.mp hr).2]

private theorem matching_capacity_internal_sum {V E K : Type*} [Fintype V] [Fintype E] [Field K]
    (ends : E → V × V) (b : V → ℕ) (x : E → K) (U : Finset (CapacityMatchingVertex E b)) :
    (∑ e ∈ matchingInternal (capacityMatchingEnds ends b) U, capacityMatchingWeight ends b x e) =
      (∑ e : E, if Sum.inl e ∈ U.toLeft ∧ Sum.inr e ∈ U.toLeft then 1 - x e else 0) +
      ∑ v, (((capacitySlotsSelected b U.toRight v).card : K) / b v) *
        capacityActiveMass ends x U.toLeft v := by
  classical
  rw [matchingInternal,sum_filter,Fintype.sum_sum_type,← capacityActiveMass_group]
  congr 1
  · apply sum_congr rfl
    intro e _
    have h : ((capacityMatchingEnds ends b (Sum.inl e)).1 ∈ U ∧
        (capacityMatchingEnds ends b (Sum.inl e)).2 ∈ U) ↔
        Sum.inl e ∈ U.toLeft ∧ Sum.inr e ∈ U.toLeft := by simp [capacityMatchingEnds]
    by_cases he : Sum.inl e ∈ U.toLeft ∧ Sum.inr e ∈ U.toLeft
    · rw [ite_eq_left (h.mpr he),ite_eq_left he]
      rfl
    · rw [ite_eq_right (fun hh => he (h.mp hh)),ite_eq_right he]
  · rw [Fintype.sum_sigma, matching_sum_univ_indicator U.toLeft]
    apply sum_congr rfl
    intro r _
    by_cases hr : r ∈ U.toLeft
    · have hr' : Sum.inl r ∈ U := mem_toLeft.mp hr
      simp only [capacityMatchingEnds,capacityMatchingWeight,hr',true_and,ite_eq_left hr]
      rw [← sum_filter]
      have hsel : (univ.filter (fun j : Fin (b (matchingEndVertex ends r)) =>
          Sum.inr (⟨matchingEndVertex ends r,j⟩ : MatchingSlots b) ∈ U)) =
            capacitySlotsSelected b U.toRight (matchingEndVertex ends r) := by
        ext j
        simp [capacitySlotsSelected]
      rw [hsel,sum_const,nsmul_eq_mul,capacitySlotWeight]
      simp only [div_eq_mul_inv]
      ring
    · have hn : Sum.inl r ∉ U := fun h => hr (mem_toLeft.mpr h)
      simp [capacityMatchingEnds,hr,hn]

private theorem matching_capacity_pair_count {E : Type*} (A : Finset (E ⊕ E)) :
    A.card = 2 * (A.toLeft ∩ A.toRight).card +
      (matchingShoreDiff A.toLeft A.toRight).card := by
  classical
  have hL := card_sdiff_add_card_inter A.toLeft A.toRight
  have hR := card_sdiff_add_card_inter A.toRight A.toLeft
  rw [inter_comm A.toRight A.toLeft] at hR
  have hc := card_toLeft_add_card_toRight (u := A)
  have hd : Disjoint (A.toLeft \ A.toRight) (A.toRight \ A.toLeft) := by
    rw [disjoint_left]
    exact fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  rw [matchingShoreDiff,card_union_of_disjoint hd]
  omega

private theorem matching_capacity_active_card {E K : Type*} [Fintype E] [Field K] (A : Finset (E ⊕ E)) :
    (A.card : K) = ∑ e : E, ((if Sum.inl e ∈ A then 1 else 0) + (if Sum.inr e ∈ A then 1 else 0)) := by
  have hl : univ.filter (fun e : E => Sum.inl e ∈ A) = A.toLeft := by ext e; simp
  have hr : univ.filter (fun e : E => Sum.inr e ∈ A) = A.toRight := by ext e; simp
  rw [← card_toLeft_add_card_toRight (u := A),Nat.cast_add,sum_add_distrib,sum_boole,sum_boole,hl,hr]

private theorem matching_capacity_active_sum {V E K : Type*} [Fintype V] [Fintype E] [Field K]
    (ends : E → V × V) (x : E → K) (A : Finset (E ⊕ E)) :
    (∑ v, capacityActiveMass ends x A v) =
      ∑ e : E, ((if Sum.inl e ∈ A then x e else 0) + (if Sum.inr e ∈ A then x e else 0)) := by
  have h := capacityActiveMass_group ends x A (fun _ => (1 : K))
  simp only [one_mul] at h
  rw [← h,matching_sum_univ_indicator A,Fintype.sum_sum_type,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases hL : Sum.inl e ∈ A <;> by_cases hR : Sum.inr e ∈ A <;>
    simp [matchingEndLabel,hL,hR]

private theorem matching_capacity_odd_cut_formula {V E K : Type*} [Fintype V] [Fintype E]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ends : E → V × V) (b : V → ℕ) (x : E → K) (U : Finset (CapacityMatchingVertex E b)) :
    let Y := capacityMatchingWeight ends b x
    let F := capacityMatchingEnds ends b
    let A := U.toLeft
    let k := fun v => (capacitySlotsSelected b U.toRight v).card
    let z := capacityActiveMass ends x A
    (∑ v ∈ U, matchingDeficit F Y v) + (∑ e ∈ matchingCut F U, Y e) =
      (∑ v, ((k v : K) + (1 - 2 * (k v : K) / b v) * z v)) +
      ∑ e ∈ matchingShoreDiff A.toLeft A.toRight, (1 - x e) := by
  classical
  dsimp only
  rw [cut_and_deficit_as_internal _ _ (capacityMatchingEnds_loopless ends b),
    matching_capacity_internal_sum,← card_toLeft_add_card_toRight (u := U),Nat.cast_add,
    capacitySlotsSelected_card_sum,Nat.cast_sum]
  let A := U.toLeft
  have hactive :
      (A.card : K) - 2 * (∑ e : E, if Sum.inl e ∈ A ∧ Sum.inr e ∈ A then 1 - x e else 0) =
        (∑ v, capacityActiveMass ends x A v) + ∑ e ∈ matchingShoreDiff A.toLeft A.toRight, (1 - x e) := by
    rw [matching_capacity_active_card,matching_capacity_active_sum,
      matching_sum_univ_indicator (matchingShoreDiff A.toLeft A.toRight),mul_sum]
    simp only [mul_ite,mul_zero,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases hL : Sum.inl e ∈ A <;> by_cases hR : Sum.inr e ∈ A <;>
      simp [matchingShoreDiff,hL,hR]
    ring
  have hterm :
      (∑ v, (((capacitySlotsSelected b U.toRight v).card : K) +
        (1 - 2 * ((capacitySlotsSelected b U.toRight v).card : K) / b v) *
          capacityActiveMass ends x A v)) =
        (∑ v, ((capacitySlotsSelected b U.toRight v).card : K)) +
        (∑ v, capacityActiveMass ends x A v) -
          2 * ∑ v, (((capacitySlotsSelected b U.toRight v).card : K) / b v) *
            capacityActiveMass ends x A v := by
    rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro v _
    simp only [div_eq_mul_inv]
    ring
  change (A.card : K) + _ - 2 * ((∑ e : E, if Sum.inl e ∈ A ∧ Sum.inr e ∈ A then 1 - x e else 0) + _) =
    _ + ∑ e ∈ matchingShoreDiff A.toLeft A.toRight, (1 - x e)
  rw [hterm]
  linarith only [hactive]

private def CapacityMatchingFeasible {V E K : Type*} [Fintype E] [AddCommMonoidWithOne K] [LE K]
    (ends : E → V × V) (b : V → ℕ) (x : E → K) : Prop :=
  (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧ (∀ v, (∑ e ∈ matchingCut ends {v}, x e) ≤ b v) ∧
    ∀ U : Finset V, ∀ H ⊆ matchingCut ends U,
      (∑ e ∈ matchingInternal ends U, x e) + ∑ e ∈ H, x e ≤
        (((∑ v ∈ U, b v) + H.card) / 2 : ℕ)

private theorem capacity_local_term {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k b : ℕ) (hkb : k ≤ b) (z : K) (hz : 0 ≤ z) (hzb : z ≤ b) :
    0 ≤ (k : K) + (1 - 2 * (k : K) / b) * z ∧
      (0 < k → k < b → 1 ≤ (k : K) + (1 - 2 * (k : K) / b) * z) := by
  let q : K := 1 - 2 * (k : K) / b
  change 0 ≤ (k : K) + q * z ∧ (0 < k → k < b → 1 ≤ (k : K) + q * z)
  by_cases hq : 0 ≤ q
  · have hp : 0 ≤ q * z := mul_nonneg hq hz
    exact ⟨add_nonneg (by positivity) hp,fun hk _ =>
      (show (1 : K) ≤ (k : K) by exact_mod_cast (show 1 ≤ k from hk)).trans (le_add_of_nonneg_right hp)⟩
  · have hbn : (b : K) ≠ 0 := by
      intro h
      apply hq
      simp [q,h]
    have hm := mul_le_mul_of_nonpos_left hzb (le_of_not_ge hq)
    have hprod : q * (b : K) = (b : K) - 2 * (k : K) := by
      unfold q
      rw [sub_mul,one_mul,div_mul_cancel₀ _ hbn]
    rw [hprod] at hm
    have hle : (b : K) - k ≤ (k : K) + q * z := by linarith
    have hk' : (k : K) ≤ b := by exact_mod_cast hkb
    refine ⟨(sub_nonneg.mpr hk').trans hle,?_⟩
    intro _ hb
    have h : (k : K) + 1 ≤ b := by exact_mod_cast (show k + 1 ≤ b from hb)
    linarith only [h,hle]

/-- With complete slot groups, the blossom shore is the original set of
selected groups. An edge with just its inside end selected contributes to the
boundary set in the blossom row. Any other singly selected end contributes
one unit to the odd-set bound. -/
private theorem capacity_complete_groups_lower {V E K : Type*} [Fintype V] [Fintype E]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ends : E → V × V) (b : V → ℕ) (x : E → K) (hx : CapacityMatchingFeasible ends b x)
    (S : Finset V) (A : Finset (E ⊕ E)) (hodd : Odd ((∑ v ∈ S, b v) + A.card)) :
    1 ≤ (∑ v ∈ S, (b v : K)) +
      (∑ v, (if v ∈ S then (-1 : K) else 1) * capacityActiveMass ends x A v) +
      ∑ e ∈ matchingShoreDiff A.toLeft A.toRight, (1 - x e) := by
  classical
  let D := matchingShoreDiff A.toLeft A.toRight
  let H := univ.filter (fun e : E =>
    ((ends e).1 ∈ S ∧ (ends e).2 ∉ S ∧ Sum.inl e ∈ A ∧ Sum.inr e ∉ A) ∨
    ((ends e).2 ∈ S ∧ (ends e).1 ∉ S ∧ Sum.inr e ∈ A ∧ Sum.inl e ∉ A))
  let B := D \ H
  have hH (e : E) : e ∈ H ↔
      ((ends e).1 ∈ S ∧ (ends e).2 ∉ S ∧ Sum.inl e ∈ A ∧ Sum.inr e ∉ A) ∨
      ((ends e).2 ∈ S ∧ (ends e).1 ∉ S ∧ Sum.inr e ∈ A ∧ Sum.inl e ∉ A) := by simp [H]
  have hD (e : E) : e ∈ D ↔
      (Sum.inl e ∈ A ∧ Sum.inr e ∉ A) ∨ (Sum.inr e ∈ A ∧ Sum.inl e ∉ A) := by
    simp [D,matchingShoreDiff]
  have hB (e : E) : e ∈ B ↔ e ∈ D ∧ e ∉ H := mem_sdiff
  have hsub : H ⊆ matchingCut ends S := by
    intro e he
    rw [hH] at he
    exact (mem_matchingCut ends S e).mpr (he.imp (fun h => ⟨h.1,h.2.1⟩) (fun h => ⟨h.1,h.2.1⟩))
  have hHD : H ⊆ D := by
    intro e he
    rw [hH] at he
    exact (hD e).mpr (he.imp (fun h => h.2.2) (fun h => h.2.2))
  have inter (e : E) : e ∈ matchingInternal ends S ↔ (ends e).1 ∈ S ∧ (ends e).2 ∈ S := by
    simp [matchingInternal]
  let a (v : V) := if v ∈ S then (-1 : K) else 1
  have hper (e : E) :
      -(2 * (if e ∈ matchingInternal ends S then x e else 0)) +
        (if e ∈ H then 1 - 2 * x e else 0) + (if e ∈ B then 1 else 0) ≤
      (if Sum.inl e ∈ A then a (ends e).1 * x e else 0) +
        (if Sum.inr e ∈ A then a (ends e).2 * x e else 0) +
        (if e ∈ D then 1 - x e else 0) := by
    have hx0 := (hx.1 e).1
    by_cases h₁ : (ends e).1 ∈ S <;> by_cases h₂ : (ends e).2 ∈ S <;>
      by_cases hL : Sum.inl e ∈ A <;> by_cases hR : Sum.inr e ∈ A <;>
      simp [hH,hD,hB,inter,a,h₁,h₂,hL,hR] <;> linarith only [hx0]
  have hsum := sum_le_sum (fun e (_ : e ∈ (univ : Finset E)) => hper e)
  simp only [sum_add_distrib,sum_neg_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
    filter_mem_eq_inter,univ_inter] at hsum
  have hL : univ.filter (fun e : E => Sum.inl e ∈ A) = A.toLeft := by ext e; simp
  have hR : univ.filter (fun e : E => Sum.inr e ∈ A) = A.toRight := by ext e; simp
  rw [hL,hR] at hsum
  have hg := capacityActiveMass_group ends x A a
  conv at hg =>
    lhs
    rw [← toLeft_disjSum_toRight (u := A),sum_disjSum]
  change ((∑ e ∈ A.toLeft, a (ends e).1 * x e) + ∑ e ∈ A.toRight, a (ends e).2 * x e) = _ at hg
  rw [hg] at hsum
  have hsumH : (∑ e ∈ H, (1 - 2 * x e)) = (H.card : K) - 2 * ∑ e ∈ H, x e := by
    rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
  rw [hsumH] at hsum
  let n := (∑ v ∈ S, b v) + H.card
  have hn : (n : K) = (∑ v ∈ S, (b v : K)) + H.card := by simp [n]
  have hbl := hx.2.2 S H hsub
  change (∑ e ∈ matchingInternal ends S, x e) + ∑ e ∈ H, x e ≤ ((n / 2 : ℕ) : K) at hbl
  have hdiv : 2 * ((n / 2 : ℕ) : K) + ((n % 2 : ℕ) : K) = (n : K) := by
    exact_mod_cast (show 2 * (n / 2) + n % 2 = n by omega)
  have hA := matching_capacity_pair_count A
  change A.card = 2 * (A.toLeft ∩ A.toRight).card + D.card at hA
  have hDcount : B.card + H.card = D.card := card_sdiff_add_card_eq_card hHD
  have hpar : 1 ≤ n % 2 + B.card := by
    unfold n
    rw [Nat.odd_iff] at hodd
    omega
  have hparK : (1 : K) ≤ ((n % 2 : ℕ) : K) + (B.card : K) := by exact_mod_cast hpar
  change 1 ≤ (∑ v ∈ S, (b v : K)) + (∑ v, a v * capacityActiveMass ends x A v) + ∑ e ∈ D, (1 - x e)
  linarith only [hsum,hbl,hn,hdiv,hparK]

private theorem capacity_matching_fractional {V E K : Type*} [Fintype V] [Fintype E]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ends : E → V × V) (b : V → ℕ) (x : E → K) (hn : ∀ e, (ends e).1 ≠ (ends e).2)
    (hx : CapacityMatchingFeasible ends b x) :
    FractionalMatching (capacityMatchingEnds ends b) (capacityMatchingWeight ends b x) := by
  classical
  refine ⟨?_,?_,?_⟩
  · rintro (e | ⟨r,j⟩)
    · exact sub_nonneg.mpr (hx.1 e).2
    · exact div_nonneg (hx.1 (matchingEndLabel r)).1 (by positivity)
  · rintro (r | ⟨v,j⟩)
    · exact (capacity_end_degree ends b x hn (fun e => (hx.1 e).1) hx.2.1 r).le
    · rw [capacity_slot_degree ends b x hn]
      have hb : (0 : K) < b v := by exact_mod_cast (j.isLt.pos : 0 < b v)
      exact (div_le_iff₀ hb).mpr (by simpa using hx.2.1 v)
  · intro W hW
    rw [matching_capacity_odd_cut_formula]
    let A := W.toLeft
    let k (v : V) := (capacitySlotsSelected b W.toRight v).card
    let z := capacityActiveMass ends x A
    let term (v : V) := (k v : K) + (1 - 2 * (k v : K) / b v) * z v
    let D := matchingShoreDiff A.toLeft A.toRight
    change 1 ≤ (∑ v, term v) + ∑ e ∈ D, (1 - x e)
    have hz (v : V) : 0 ≤ z v ∧ z v ≤ b v := by
      have h := capacityActiveMass_bound ends x hn (fun e => (hx.1 e).1) A v
      exact ⟨h.1,h.2.trans (hx.2.1 v)⟩
    have hk (v : V) : k v ≤ b v := capacitySlotsSelected_card_le b W.toRight v
    have hterm (v : V) := capacity_local_term (k v) (b v) (hk v) (z v) (hz v).1 (hz v).2
    by_cases hp : ∃ v, 0 < k v ∧ k v < b v
    · obtain ⟨v,hv,hv'⟩ := hp
      have ha := (hterm v).2 hv hv'
      have hsum : term v ≤ ∑ v, term v := single_le_sum (fun v _ => (hterm v).1) (mem_univ _)
      have hd : 0 ≤ ∑ e ∈ D, (1 - x e) := sum_nonneg fun e _ => sub_nonneg.mpr (hx.1 e).2
      exact (ha.trans hsum).trans (le_add_of_nonneg_right hd)
    · let S := univ.filter (fun v => k v = b v)
      have hs (v : V) : v ∈ S ↔ k v = b v := by simp [S]
      have hempty (v : V) (hv : v ∉ S) : k v = 0 := by
        have h := hk v
        have hne : k v ≠ b v := fun h => hv ((hs v).mpr h)
        by_contra h0
        exact hp ⟨v,by omega,by omega⟩
      have hsumk : (∑ v, k v) = ∑ v ∈ S, b v := by
        rw [matching_sum_univ_indicator S b]
        apply sum_congr rfl
        intro v _
        by_cases h : v ∈ S
        · rw [ite_eq_left h]
          exact (hs v).mp h
        · rw [ite_eq_right h]
          exact hempty v h
      have hsParity : Odd ((∑ v ∈ S, b v) + A.card) := by
        have hh := card_toLeft_add_card_toRight (u := W)
        rw [capacitySlotsSelected_card_sum,hsumk] at hh
        rw [add_comm,hh]
        exact hW
      have heq (v : V) : term v =
          (if v ∈ S then (b v : K) else 0) + (if v ∈ S then (-1 : K) else 1) * z v := by
        by_cases hv : v ∈ S
        · have hv' := (hs v).mp hv
          by_cases hb : b v = 0
          · have hz0 : z v = 0 := le_antisymm (by simpa [hb] using (hz v).2) (hz v).1
            simp [term,hv,hv',hb,hz0]
          · have hb' : (b v : K) ≠ 0 := by exact_mod_cast hb
            unfold term
            rw [hv',mul_div_assoc,div_self hb']
            simp [hv]
            ring
        · simp [term,hv,hempty v hv]
      simp only [heq,sum_add_distrib]
      rw [← matching_sum_univ_indicator S (fun v => (b v : K))]
      exact capacity_complete_groups_lower ends b x hx S A hsParity

end


noncomputable section
open Classical

private def capacityOriginalLabel {V E : Type*} (ends : E → V × V) (b : V → ℕ) :
    CapacityMatchingLabel ends b → E
  | .inl e => e
  | .inr ⟨r,_⟩ => matchingEndLabel r

private def capacityProjectedMatching {V E : Type*} [Fintype E] (ends : E → V × V)
    (b : V → ℕ) (M : Finset (CapacityMatchingLabel ends b)) : Finset E :=
  univ.filter (fun e => Sum.inl e ∉ M)

private theorem capacity_projected_degree {V E : Type*} [Fintype E]
    (ends : E → V × V) (b : V → ℕ) (hn : ∀ e, (ends e).1 ≠ (ends e).2)
    (M : Finset (CapacityMatchingLabel ends b))
    (hM : ∀ w, (M ∩ matchingCut (capacityMatchingEnds ends b) {w}).card ≤ 1)
    (hsat : ∀ r, (M ∩ matchingCut (capacityMatchingEnds ends b) {Sum.inl r}).card = 1)
    (v : V) : (capacityProjectedMatching ends b M ∩ matchingCut ends {v}).card ≤ b v := by
  classical
  let S := capacityProjectedMatching ends b M ∩ matchingCut ends {v}
  let F := capacityMatchingEnds ends b
  let g := capacityOriginalLabel ends b
  have hslot (e : S) : ∃ j : Fin (b v), ∃ f ∈ M,
      f ∈ matchingCut F {Sum.inr ⟨v,j⟩} ∧ g f = e.1 := by
    have he := mem_inter.mp e.2
    have heM : Sum.inl e.1 ∉ M := (mem_filter.mp he.1).2
    have hp := (matchingCut_singleton_mem ends hn v e.1).mp he.2
    obtain ⟨r,hr,hre⟩ : ∃ r : E ⊕ E, matchingEndVertex ends r = v ∧ matchingEndLabel r = e.1 := by
      rcases hp with hp | hp
      · exact ⟨.inl e.1,hp,rfl⟩
      · exact ⟨.inr e.1,hp,rfl⟩
    have hnon : (M ∩ matchingCut F {Sum.inl r}).Nonempty := by
      apply card_pos.mp
      have h := hsat r
      change (M ∩ matchingCut F {Sum.inl r}).card = 1 at h
      omega
    obtain ⟨f,hf⟩ := hnon
    obtain ⟨hfM,hcut⟩ := mem_inter.mp hf
    have hend := (matchingCut_singleton_mem F (capacityMatchingEnds_loopless ends b) (Sum.inl r) f).mp hcut
    rcases f with q | ⟨t,j⟩
    · change Sum.inl (Sum.inl q) = Sum.inl r ∨ Sum.inl (Sum.inr q) = Sum.inl r at hend
      have hq : q = e.1 := by
        rcases hend with h | h
        · exact (congrArg matchingEndLabel (Sum.inl.inj h)).trans hre
        · exact (congrArg matchingEndLabel (Sum.inl.inj h)).trans hre
      exact (heM (hq ▸ hfM)).elim
    · have htr : t = r := by
        rcases hend with h | h
        · exact Sum.inl.inj h
        · cases h
      subst t
      let j' : Fin (b v) := hr ▸ j
      have hslot : (⟨matchingEndVertex ends r,j⟩ : MatchingSlots b) = ⟨v,j'⟩ := by
        subst v
        rfl
      refine ⟨j',.inr ⟨r,j⟩,hfM,?_,hre⟩
      apply (matchingCut_singleton_mem F (capacityMatchingEnds_loopless ends b) _ _).mpr
      exact Or.inr (congrArg Sum.inr hslot)
  let toSlot (e : S) := Classical.choose (hslot e)
  have hj (e : S) : ∃ f ∈ M, f ∈ matchingCut F {Sum.inr ⟨v,toSlot e⟩} ∧ g f = e.1 :=
    Classical.choose_spec (hslot e)
  have hinj : Function.Injective toSlot := by
    intro e f h
    obtain ⟨q,hq,hqcut,hqe⟩ := hj e
    obtain ⟨t,ht,htcut,hte⟩ := hj f
    have hcard := hM (Sum.inr ⟨v,toSlot e⟩)
    have hq' : q ∈ M ∩ matchingCut F {Sum.inr ⟨v,toSlot e⟩} := mem_inter.mpr ⟨hq,hqcut⟩
    have ht' : t ∈ M ∩ matchingCut F {Sum.inr ⟨v,toSlot e⟩} := mem_inter.mpr ⟨ht,h.symm ▸ htcut⟩
    have hsize : (M ∩ matchingCut F {Sum.inr ⟨v,toSlot e⟩}).card ≤ 1 := by
      convert hcard using 1
    have hqt := card_le_one_iff.mp hsize hq' ht'
    exact Subtype.ext (hqe.symm.trans ((congrArg g hqt).trans hte))
  have h := Fintype.card_le_of_injective toSlot hinj
  simpa only [Fintype.card_coe,Fintype.card_fin,S] using h

private theorem capacitated_matching_hull {V E K : Type*} [Fintype V] [Fintype E]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ends : E → V × V) (b : V → ℕ) (x : E → K) (hn : ∀ e, (ends e).1 ≠ (ends e).2)
    (hx : CapacityMatchingFeasible ends b x) :
    x ∈ convexHull K {y : E → K | ∃ J : Finset E,
      (∀ v, (J ∩ matchingCut ends {v}).card ≤ b v) ∧ matchingIncidence J = y} := by
  classical
  let F := capacityMatchingEnds ends b
  let y := capacityMatchingWeight ends b x
  have hf := fractional_matching_hull_with_saturation F y (capacityMatchingEnds_loopless ends b)
    (capacity_matching_fractional ends b x hn hx)
  obtain ⟨ι,inst,w,z,hw,ht,hz,heq⟩ := mem_convexHull_iff_exists_fintype.mp hf
  let M (i : ι) := Classical.choose (hz i)
  have hM (i : ι) := Classical.choose_spec (hz i)
  let A (i : ι) := capacityProjectedMatching ends b (M i)
  refine mem_convexHull_of_exists_fintype w (fun i => matchingIncidence (A i)) hw ht ?_ ?_
  · intro i
    refine ⟨A i,?_,rfl⟩
    apply capacity_projected_degree ends b hn (M i)
    · intro r
      convert (hM i).1 r using 1
      congr 1
      ext e
      simp only [mem_inter]
      rfl
    · intro r
      have h := (hM i).2.1 (.inl r)
        (capacity_end_degree ends b x hn (fun e => (hx.1 e).1) hx.2.1 r)
      convert h using 1
      congr 1
      ext e
      simp only [mem_inter]
      rfl
  · ext e
    rw [matching_eval_sum]
    have hm := congrArg (fun p : CapacityMatchingLabel ends b → K => p (.inl e)) heq
    change (∑ i, w i • z i) (.inl e) = 1 - x e at hm
    rw [matching_eval_sum] at hm
    have hsum : (∑ i, ((w i • matchingIncidence (A i)) e + (w i • z i) (.inl e))) = ∑ i, w i := by
      apply sum_congr rfl
      intro i _
      have hh : (matchingIncidence (M i) : CapacityMatchingLabel ends b → K) = z i := (hM i).2.2
      rw [← hh,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
      unfold matchingIncidence
      have hm (i : ι) : e ∈ A i ↔ Sum.inl e ∉ M i := by simp [A,capacityProjectedMatching]
      by_cases h : Sum.inl e ∈ M i
      · rw [ite_eq_right (fun he => (hm i).mp he h),ite_eq_left h,mul_zero,mul_one,zero_add]
      · rw [ite_eq_left ((hm i).mpr h),ite_eq_right h,mul_one,mul_zero,add_zero]
    rw [sum_add_distrib,hm,ht] at hsum
    linarith only [hsum]

private theorem matchingCut_link (G : Instance) (U : Shore G) :
    matchingCut G.link U = G.cutLinks U := by
  ext e
  rw [mem_matchingCut,cutLinks_mem_crosses]
  rfl

private theorem matchingInternal_link (G : Instance) (U : Shore G) :
    matchingInternal G.link U = G.internal U := by
  ext e
  simp [matchingInternal,Instance.internal]

/-- Section 4. Complement the capacitated b-matching decomposition, compress
its support, and trim its atoms to obtain the dominated minimal cover. -/
private theorem terminal_cover_decompositions_over {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (G : Instance) (x : Fin G.m → K) (hx : G.HalfPolytope x) :
    (∃ μ : CoverMixture G K, μ.atoms.card ≤ G.m + 1 ∧
      (∀ J ∈ μ.atoms, G.TerminalCover J) ∧ ∀ e, μ.marginal e = x e) ∧
    (∃ ν : CoverMixture G K, ν.atoms.card ≤ G.m + 1 ∧
      (∀ J ∈ ν.atoms, G.MinimalTerminalCover J) ∧ ∀ e, ν.marginal e ≤ x e) := by
  let y : Fin G.m → K := fun e => 1 - x e
  let b (v : Fin G.n) := (G.cutLinks {v}).card - G.terminalDemand v
  have hb := half_base_over G x hx
  have hbl := terminal_cover_blossom_over G x hx
  have hy : CapacityMatchingFeasible G.link b y := by
    refine ⟨?_,?_,?_⟩
    · intro e
      exact ⟨sub_nonneg.mpr (base_boxes_over G x hb e).2,sub_le_self _ (base_boxes_over G x hb e).1⟩
    · intro v
      rw [matchingCut_link]
      exact hbl.1 v
    · intro U H hH
      rw [matchingInternal_link]
      exact hbl.2 U H (matchingCut_link G U ▸ hH)
  apply terminal_cover_decompositions_from_hull_over G x hb
  refine convexHull_mono ?_ (capacitated_matching_hull G.link b y G.link_loopless hy)
  intro z hz
  obtain ⟨J,hJ,he⟩ := hz
  refine ⟨J,fun v => ?_,?_⟩
  · have hv := hJ v
    rw [matchingCut_link] at hv
    convert hv using 1
    congr 1
    ext e
    simp only [mem_inter]
  · rw [← he]
    funext e
    by_cases h : e ∈ J <;> simp [incidenceOver,matchingIncidence,h]

theorem terminal_cover_decompositions (G : Instance) (x : Point G) (hx : G.HalfFeasible x) :
    (∃ μ : CoverMixture G, μ.atoms.card ≤ G.m + 1 ∧
      (∀ J ∈ μ.atoms, G.TerminalCover J) ∧ ∀ e, μ.marginal e = x e) ∧
    (∃ ν : CoverMixture G, ν.atoms.card ≤ G.m + 1 ∧
      (∀ J ∈ ν.atoms, G.MinimalTerminalCover J) ∧ ∀ e, ν.marginal e ≤ x e) :=
  terminal_cover_decompositions_over G x hx

theorem real_terminal_cover_decompositions (G : Instance) (x : Fin G.m → ℝ)
    (hx : G.HalfPolytope x) :
    (∃ μ : CoverMixture G ℝ, μ.atoms.card ≤ G.m + 1 ∧
      (∀ J ∈ μ.atoms, G.TerminalCover J) ∧ ∀ e, μ.marginal e = x e) ∧
    (∃ ν : CoverMixture G ℝ, ν.atoms.card ≤ G.m + 1 ∧
      (∀ J ∈ ν.atoms, G.MinimalTerminalCover J) ∧ ∀ e, ν.marginal e ≤ x e) :=
  terminal_cover_decompositions_over G x hx

/-- Isolate splitting, the bounded minimal-cover distribution, and projection
with bridge repairs for a half-CG guide. -/
theorem isolate_split_and_projection (G : Instance) (x : Point G) (hx : G.HalfFeasible x) :
    ∃ (H : Instance) (π : Fin H.n → Fin G.n) (ρ : Fin H.m → Fin G.m),
      IsolateSplit G H π ρ ∧ H.BaseFeasible (splitPoint G H ρ x) ∧
      H.components.card = G.components.card ∧ (∀ C ∈ H.components, 2 ≤ C.card) ∧
      (∃ μ : CoverMixture H, μ.atoms.card ≤ H.m + 1 ∧
        (∀ J ∈ μ.atoms, H.MinimalTerminalCover J) ∧
        ∀ e, μ.marginal e ≤ splitPoint G H ρ x e) ∧
      (∀ J : Purchase H, H.Augments J → ∃ A : Purchase G, G.RepairsProjection H ρ J A) := by
  obtain ⟨μ,_,hμ,hm⟩ := (terminal_cover_decompositions G x hx).1
  exact isolate_split_and_projection_from_cover_mixture G x (half_base G x hx) μ hμ
    (fun e => (hm e).le)

end

end BoundedWeights.ExactLP
