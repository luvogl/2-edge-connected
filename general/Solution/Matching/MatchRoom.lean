module

public import Solution.Matching.OddRows
public import Solution.Optimization.VectorGrid
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! The exact maximal increase in one label is the minimum remaining row slack. -/

public section
noncomputable section
open Finset
open WeightedECSS.Flow
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def matchCapped (x p : Guide G) : Prop :=
  G.matchingPoint (realPoint p) ∧ ∀ e, p e ≤ x e

@[expose] def matchAdd (p : Guide G) (e : E G) (t : ℚ) : Guide G :=
  fun f => p f + if f = e then t else 0

@[expose] def matchMass (p : Guide G) (A : Edges G) : ℚ := ∑ e ∈ A, p e

theorem matchMass_cast (p : Guide G) (A : Edges G) : (G.matchMass p A : ℝ) = G.mass (realPoint p) A := by
  simp only [matchMass,mass,realPoint,Rat.cast_sum]

theorem matchMass_add (p : Guide G) (e : E G) (t : ℚ) (A : Edges G) :
    G.matchMass (G.matchAdd p e t) A = G.matchMass p A + if e ∈ A then t else 0 := by
  simp only [matchMass,matchAdd,sum_add_distrib,sum_ite_eq']

private theorem odd_half {S : Shore G} (h : Odd S.card) :
    (2 : ℝ)*((S.card-1)/2 : ℕ) = (S.card : ℝ)-1 := by
  obtain ⟨k,hk⟩ := h
  have he : (S.card-1)/2 = k := by omega
  rw [he,hk]
  push_cast
  ring

@[expose] def matchDegreeRoom (p : Guide G) (v : V G) : ℚ := 1-G.matchMass p (G.cut univ {v})

@[expose] def matchOddRoom (p : Guide G) (S : Shore G) : ℚ :=
  (((S.card-1)/2 : ℕ) : ℚ)-G.matchMass p (G.internal univ S)

private theorem matchDegreeRow (p : Guide G) (v : V G) :
    0 ≤ G.matchDegreeRoom p v ↔ G.mass (realPoint p) (G.cut univ {v}) ≤ 1 := by
  rw [matchDegreeRoom,sub_nonneg,← Rat.cast_le (K := ℝ),G.matchMass_cast,Rat.cast_one]

private theorem matchOddRow (p : Guide G) (S : Shore G) (h : Odd S.card) :
    0 ≤ G.matchOddRoom p S ↔ 2*G.mass (realPoint p) (G.internal univ S) ≤ (S.card : ℝ)-1 := by
  rw [matchOddRoom,sub_nonneg,← Rat.cast_le (K := ℝ),G.matchMass_cast,Rat.cast_natCast,← G.odd_half h]
  exact ⟨fun h => mul_le_mul_of_nonneg_left h (by norm_num),fun h => le_of_mul_le_mul_left h (by norm_num)⟩

@[expose] def matchSlacks (x p : Guide G) (e : E G) : Finset ℚ :=
  insert (x e-p e)
    (((univ.filter fun v => e ∈ G.cut univ {v}).image (G.matchDegreeRoom p)) ∪
      ((univ.filter fun S : Shore G => Odd S.card ∧ e ∈ G.internal univ S).image (G.matchOddRoom p)))

@[expose] def matchLimit (x p : Guide G) (e : E G) : ℚ := (G.matchSlacks x p e).min' (insert_nonempty _ _)

theorem matchLimit_mem (x p : Guide G) (e : E G) :
    G.matchLimit x p e ∈ G.matchSlacks x p e := min'_mem _ _

theorem matchLimit_nonneg {x p : Guide G} (hp : G.matchCapped x p) (e : E G) :
    0 ≤ G.matchLimit x p e := by
  rcases mem_insert.mp (G.matchLimit_mem x p e) with h | h
  · rw [h]; exact sub_nonneg.mpr (hp.2 e)
  rcases mem_union.mp h with h | h
  · obtain ⟨v,_,he⟩ := mem_image.mp h
    rw [← he]
    exact (G.matchDegreeRow p v).mpr (hp.1.2.1 v)
  · obtain ⟨S,hS,he⟩ := mem_image.mp h
    rw [← he]
    exact (G.matchOddRow p S (mem_filter.mp hS).2.1).mpr (hp.1.2.2 S (mem_filter.mp hS).2.1)

theorem matchLimit_cap (x p : Guide G) (e : E G) : G.matchLimit x p e ≤ x e-p e :=
  min'_le (G.matchSlacks x p e) _ (mem_insert_self _ _)

private theorem matchLimit_degree (x p : Guide G) (e : E G) (v : V G) (he : e ∈ G.cut univ {v}) :
    G.matchLimit x p e ≤ G.matchDegreeRoom p v :=
  min'_le (G.matchSlacks x p e) _ (mem_insert_of_mem (mem_union_left _
    (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,he⟩))))

private theorem matchLimit_odd (x p : Guide G) (e : E G) (S : Shore G) (hS : Odd S.card)
    (he : e ∈ G.internal univ S) : G.matchLimit x p e ≤ G.matchOddRoom p S :=
  min'_le (G.matchSlacks x p e) _ (mem_insert_of_mem (mem_union_right _
    (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hS,he⟩))))

theorem matchLimit_iff {x p : Guide G} (hp : G.matchCapped x p) (e : E G) {t : ℚ} (ht : 0 ≤ t) :
    G.matchCapped x (G.matchAdd p e t) ↔ t ≤ G.matchLimit x p e := by
  constructor
  · intro h
    apply le_min'
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · have h' := h.2 e
      simp only [matchAdd,ite_true] at h'
      linarith
    rcases mem_union.mp hq with hq | hq
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
      have hh := (G.matchDegreeRow _ v).mpr (h.1.2.1 v)
      rw [matchDegreeRoom,G.matchMass_add,ite_eq_left (mem_filter.mp hv).2] at hh
      unfold matchDegreeRoom
      linarith
    · obtain ⟨S,hS,rfl⟩ := mem_image.mp hq
      obtain ⟨hO,he⟩ := (mem_filter.mp hS).2
      have hh := (G.matchOddRow _ S hO).mpr (h.1.2.2 S hO)
      rw [matchOddRoom,G.matchMass_add,ite_eq_left he] at hh
      unfold matchOddRoom
      linarith
  · intro h
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro f
      have hh : 0 ≤ p f := (Rat.cast_nonneg (K := ℝ)).mp (hp.1.1 f)
      change (0 : ℝ) ≤ ((p f + if f = e then t else 0 : ℚ) : ℝ)
      exact_mod_cast add_nonneg hh (by split <;> simp [ht])
    · intro v
      apply (G.matchDegreeRow _ v).mp
      rw [matchDegreeRoom,G.matchMass_add]
      by_cases he : e ∈ G.cut univ {v}
      · rw [ite_eq_left he]
        have hh := h.trans (G.matchLimit_degree x p e v he)
        unfold matchDegreeRoom at hh
        linarith
      · rw [ite_eq_right he,add_zero]
        exact (G.matchDegreeRow p v).mpr (hp.1.2.1 v)
    · intro S hS
      apply (G.matchOddRow _ S hS).mp
      rw [matchOddRoom,G.matchMass_add]
      by_cases he : e ∈ G.internal univ S
      · rw [ite_eq_left he]
        have hh := h.trans (G.matchLimit_odd x p e S hS he)
        unfold matchOddRoom at hh
        linarith
      · rw [ite_eq_right he,add_zero]
        exact (G.matchOddRow p S hS).mpr (hp.1.2.2 S hS)
    · intro f
      by_cases hf : f = e
      · subst f
        have hh := h.trans (G.matchLimit_cap x p e)
        simp only [matchAdd,ite_true]
        linarith
      · simpa only [matchAdd,hf,ite_false,add_zero] using hp.2 f

theorem matchLimit_unit {x p : Guide G} (hp : G.matchCapped x p) (e : E G) (hx : x e ≤ 1) :
    G.matchLimit x p e ≤ 1 := by
  have h0 : 0 ≤ p e := (Rat.cast_nonneg (K := ℝ)).mp (hp.1.1 e)
  exact (G.matchLimit_cap x p e).trans ((sub_le_self _ h0).trans hx)

private theorem matchMass_grid {D : ℕ} (p : Guide G) (hp : ∀ e, integralAtScale D (p e)) (A : Edges G) :
    integralAtScale D (G.matchMass p A) := by
  classical
  unfold matchMass
  induction A using Finset.induction_on with
  | empty => exact integral_at_scale_zero D
  | @insert e A he ih =>
    rw [sum_insert he]
    exact integral_at_scale_add (hp e) ih

theorem matchLimit_grid (D : ℕ) (x p : Guide G) (hx : ∀ e, integralAtScale D (x e))
    (hp : ∀ e, integralAtScale D (p e)) (e : E G) : integralAtScale D (G.matchLimit x p e) := by
  rcases mem_insert.mp (G.matchLimit_mem x p e) with h | h
  · rw [h]
    exact integral_at_scale_sub (hx e) (hp e)
  rcases mem_union.mp h with h | h
  · obtain ⟨v,_,he⟩ := mem_image.mp h
    rw [← he]
    exact integral_at_scale_sub ⟨D,by simp⟩ (G.matchMass_grid p hp _)
  · obtain ⟨S,_,he⟩ := mem_image.mp h
    rw [← he]
    apply integral_at_scale_sub _ (G.matchMass_grid p hp _)
    exact ⟨(D*((S.card-1)/2) : ℕ),by simp only [Int.cast_mul,Int.cast_natCast,Nat.cast_mul]⟩

end WeightedECSS.Graph
