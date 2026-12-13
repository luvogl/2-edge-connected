module

public import Solution.Matching.MatchRoom
import Solution.Matching.TightCover
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! A saturated label stays at its cap or on a tight odd row during subsequent increases. -/

public section
noncomputable section
open Finset
open WeightedECSS.Flow
set_option autoImplicit false

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def matchLabelDone (x p : Guide G) (e : E G) : Prop :=
  p e = x e ∨ ∃ S, G.tightOdd (realPoint p) S ∧ e ∈ G.internal univ S

theorem matchAdd_mono (p : Guide G) (e : E G) {t : ℚ} (ht : 0 ≤ t) (f : E G) :
    p f ≤ G.matchAdd p e t f := by
  classical
  unfold matchAdd
  split <;> linarith

theorem matchLabelDone_mono {x p q : Guide G} (hq : G.matchCapped x q) (h : ∀ f, p f ≤ q f) {e : E G}
    (he : G.matchLabelDone x p e) : G.matchLabelDone x q e := by
  rcases he with he | ⟨S,hS,he⟩
  · exact Or.inl (le_antisymm (hq.2 e) (he ▸ h e))
  · right
    refine ⟨S,⟨hS.1,le_antisymm (hq.1.2.2 _ hS.1) ?_⟩,he⟩
    have hMass : G.mass (realPoint p) (G.internal univ S) ≤ G.mass (realPoint q) (G.internal univ S) :=
      sum_le_sum fun f _ => (Rat.cast_le (K := ℝ)).mpr (h f)
    linarith only [hMass,hS.2]

theorem matchLimit_marksLabel {x p : Guide G} (hp : G.matchCapped x p)
    (hx : ∀ v, G.mass (realPoint x) (G.cut univ {v}) ≤ 1) (e : E G) :
    G.matchLabelDone x (G.matchAdd p e (G.matchLimit x p e)) e := by
  classical
  let t := G.matchLimit x p e
  let q := G.matchAdd p e t
  have hql : G.matchCapped x q := (G.matchLimit_iff hp e (G.matchLimit_nonneg hp e)).mpr le_rfl
  by_cases he : q e = x e
  · exact Or.inl he
  have hlt : q e < x e := lt_of_le_of_ne (hql.2 e) he
  have hAt : q e = p e+t := by simp only [q,matchAdd,ite_true]
  have hSat := G.matchLimit_mem x p e
  rcases mem_insert.mp hSat with h | h
  · exact (he (by rw [hAt,show t = x e-p e from h]; ring)).elim
  rcases mem_union.mp h with h | h
  · obtain ⟨v,hv,hEq⟩ := mem_image.mp h
    have hv' := (mem_filter.mp hv).2
    have hh : G.matchMass q (G.cut univ {v}) = 1 := by
      change G.matchMass (G.matchAdd p e t) (G.cut univ {v}) = 1
      rw [matchMass_add,ite_eq_left hv',show t = G.matchDegreeRoom p v from hEq.symm]
      unfold matchDegreeRoom
      ring
    have hR : G.mass (realPoint q) (G.cut univ {v}) < G.mass (realPoint x) (G.cut univ {v}) :=
      sum_lt_sum (fun f _ => (Rat.cast_le (K := ℝ)).mpr (hql.2 f)) ⟨e,hv',(Rat.cast_lt (K := ℝ)).mpr hlt⟩
    rw [← G.matchMass_cast,hh,Rat.cast_one] at hR
    exact ((hx v).not_gt hR).elim
  · obtain ⟨S,hS,hEq⟩ := mem_image.mp h
    obtain ⟨hO,hS'⟩ := (mem_filter.mp hS).2
    have hh : G.matchMass q (G.internal univ S) = (((S.card-1)/2 : ℕ) : ℚ) := by
      change G.matchMass (G.matchAdd p e t) (G.internal univ S) = _
      rw [matchMass_add,ite_eq_left hS',show t = G.matchOddRoom p S from hEq.symm]
      unfold matchOddRoom
      ring
    refine Or.inr ⟨S,⟨hO,?_⟩,hS'⟩
    rw [← G.matchMass_cast,hh,Rat.cast_natCast]
    obtain ⟨k,hk⟩ := hO
    have heq : (S.card-1)/2 = k := by omega
    rw [heq,hk]
    push_cast
    ring

theorem matchAdd_grid (p : Guide G) (e : E G) (t : ℚ) (Q : ℕ)
    (hp : ∀ f, integralAtScale Q (p f)) (ht : integralAtScale Q t) :
    ∀ f, integralAtScale Q (G.matchAdd p e t f) := by
  classical
  intro f
  apply integral_at_scale_add (hp _)
  by_cases h : f = e
  · simpa only [h,ite_true] using ht
  · simp only [h,ite_false]
    exact integral_at_scale_zero _

end WeightedECSS.Graph
