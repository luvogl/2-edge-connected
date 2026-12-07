module

public import Model
import Solution.Graph.Connectivity

/-! Integral feasible edge sets satisfy the cut, box, and half-CG rows. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

lemma feasible_mono {A B : Edges G} (hAB : A ⊆ B) (hA : G.feasible A) : G.feasible B :=
  fun S hs => (hA S hs).trans (card_le_card (cut_mono G hAB S))

lemma cut_incidence_sum (A B : Edges G) (S : Shore G) :
    (∑ e ∈ G.cut B S, G.incidence A e) = ((G.cut (B ∩ A) S).card : ℝ) := by
  classical
  unfold incidence
  rw [← sum_filter]
  have hfilter : (G.cut B S).filter (· ∈ A) = G.cut (B ∩ A) S := by
    ext e
    simp only [mem_filter, mem_cut_iff, mem_inter]
    tauto
  rw [hfilter, sum_const, nsmul_eq_mul, mul_one]

private lemma row_sum_cut (A : Edges G) (S : Shore G) :
    (∑ e ∈ G.links, (G.coeff (.cut S) e : ℝ) * G.incidence A e) =
      ((G.cut (G.links ∩ A) S).card : ℝ) := by
  classical
  calc
    _ = ∑ e ∈ G.links, if e ∈ G.cut G.links S then G.incidence A e else 0 := by
      simp only [coeff, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul]
    _ = ∑ e ∈ G.cut G.links S, G.incidence A e := by
      rw [← sum_filter]
      congr 1
      ext e
      simp [mem_cut_iff]
    _ = _ := cut_incidence_sum G A G.links S

lemma cutFeasible_incidence_of_free_union {A : Edges G} (hA : G.feasible (G.free ∪ A)) :
    G.cutFeasible (G.incidence A) := by
  classical
  have hsubset : A ⊆ G.free ∪ (G.links ∩ A) := by
    intro e he
    by_cases h : e ∈ G.free
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, h⟩, he⟩)
  have hfeas := feasible_mono G (union_subset subset_union_left hsubset) hA
  intro row hr
  cases row with
  | cut S =>
    have hsplit : Disjoint (G.cut G.free S) (G.cut (G.links ∩ A) S) := by
      refine disjoint_left.mpr fun e he hf => ?_
      have hf' := ((mem_cut_iff G _ _ _).mp hf).1
      exact (mem_sdiff.mp (mem_inter.mp hf').1).2 ((mem_cut_iff G _ _ _).mp he).1
    have hc := hfeas S hr
    rw [cut_union, card_union_of_disjoint hsplit] at hc
    have hcard : (2 : ℝ) ≤ (G.cut G.free S).card + (G.cut (G.links ∩ A) S).card := by
      exact_mod_cast hc
    unfold rowHolds
    rw [row_sum_cut G A S]
    simp only [rhs, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast]
    linarith only [hcard]
  | lower e =>
    have he : e ∈ G.links := hr
    simp only [rowHolds, rhs, coeff, Int.cast_zero, Int.cast_ite, Int.cast_one, ite_mul, one_mul, zero_mul,
      sum_ite_eq', he, ite_true]
    unfold incidence
    split <;> norm_num

  | upper e =>
    have he : e ∈ G.links := hr
    simp only [rowHolds, rhs, coeff, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ite,
      ite_mul, neg_mul, one_mul, zero_mul, sum_ite_eq', he, ite_true]
    unfold incidence
    split <;> norm_num

lemma cutFeasible_incidence {A : Edges G} (hA : G.feasible A) : G.cutFeasible (G.incidence A) :=
  cutFeasible_incidence_of_free_union G (feasible_mono G subset_union_right hA)

private lemma sum_mul_incidence (A : Edges G) (f : E G → ℝ) :
    (∑ e ∈ G.links, f e * G.incidence A e) = ∑ e ∈ G.links ∩ A, f e := by
  classical
  simp only [incidence, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  congr 1

lemma spend_incidence (A B : Edges G) : G.spend (G.incidence A) B = (G.price (B ∩ A) : ℝ) := by
  classical
  simp only [spend, price, incidence, Rat.cast_sum, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  congr 1

lemma z_incidence (A : Edges G) : G.z (G.incidence A) = (G.price A : ℝ) := by
  rw [z,spend_incidence]
  congr 1
  unfold price
  apply sum_subset inter_subset_right
  intro e he hnot
  have hf : e ∈ G.free := by
    by_contra hn
    exact hnot (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hn⟩,he⟩)
  simpa [free] using hf

lemma price_union_free (A : Edges G) : G.price (G.free ∪ A) = G.price A := by
  symm
  apply sum_subset subset_union_right
  intro e he hn
  have hF := (mem_union.mp he).resolve_right hn
  simpa [free] using hF

/-- Half-CG rows follow by rounding up the integer right side of the incidence inequality. -/
lemma half_of_cutFeasible_incidence {A : Edges G} (hA : G.cutFeasible (G.incidence A)) :
    G.half (G.incidence A) := by
  classical
  refine ⟨hA, fun D hD => ?_⟩
  let S := G.links ∩ A
  have hrow (r : Row G) (hr : r ∈ D) :
      (G.rhs r : ℚ) ≤ ∑ e ∈ S, (G.coeff r e : ℚ) := by
    have hh := hA r (hD r hr)
    rw [rowHolds, sum_mul_incidence G A] at hh
    exact_mod_cast hh
  have hsum : (∑ r ∈ D, (G.rhs r : ℚ)) ≤ ∑ e ∈ S, ∑ r ∈ D, (G.coeff r e : ℚ) := by
    rw [sum_comm (s := S) (t := D)]
    exact sum_le_sum hrow
  let k (e : E G) : ℤ := ⌈(∑ r ∈ D, (G.coeff r e : ℚ)) / 2⌉
  have hceil : ⌈(∑ r ∈ D, (G.rhs r : ℚ)) / 2⌉ ≤ ∑ e ∈ S, k e := by
    apply Int.ceil_le.mpr
    rw [Int.cast_sum]
    calc
      _ ≤ (∑ e ∈ S, ∑ r ∈ D, (G.coeff r e : ℚ))/2 := div_le_div_of_nonneg_right hsum (by norm_num)
      _ = ∑ e ∈ S, (∑ r ∈ D, (G.coeff r e : ℚ))/2 := by simp only [div_eq_mul_inv, sum_mul]
      _ ≤ _ := sum_le_sum fun e _ => Int.le_ceil ((∑ r ∈ D, (G.coeff r e : ℚ))/2)
  rw [sum_mul_incidence G A]
  dsimp only [S, k] at hceil
  exact_mod_cast hceil

lemma half_incidence {A : Edges G} (hA : G.feasible A) : G.half (G.incidence A) :=
  half_of_cutFeasible_incidence G (cutFeasible_incidence G hA)

end BoundedWeights.Graph
