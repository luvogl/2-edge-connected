module

public import Solution.ThinSets.Ratio
import Solution.Flow.FlowEncodingBounds
import Solution.Flow.ScaledCuts
import Solution.Optimization.VectorGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! The graph encoding bounds the denominator and spacing of feasible ratios. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace WeightedECSS

open Flow

private lemma graph_cost_lengths (G : Graph) : (vectorWord G.c).length ≤ (graphWord G).length := by
  simp only [graphWord,vectorWord,List.length_append,List.length_replicate,List.length_singleton,
    List.flatMap_def,List.map_ofFn,Function.comp_def,List.length_flatten,List.sum_ofFn]
  apply le_trans ?_ (Nat.le_add_left _ _)
  apply sum_le_sum
  intro e _
  omega

lemma Graph.edgeCount_le_graphWord (G : Graph) : G.m ≤ (graphWord G).length := by
  simp only [graphWord,List.length_append,List.length_replicate,List.length_singleton,
    List.length_flatten,List.map_ofFn,Function.comp_def,List.sum_ofFn]
  calc
    G.m = ∑ _ : E G, 1 := by simp
    _ ≤ ∑ e : E G, (natWord (G.ends e).1.val ++ natWord (G.ends e).2.val ++ ratWord (G.c e)).length := by
      apply sum_le_sum
      intro e _
      simp only [List.length_append,rat_word_length]
      omega
    _ ≤ _ := by
      simp only [List.length_append]
      exact Nat.le_add_left _ (G.n+1+(natWord G.m).length)

private lemma graph_cost_le_height (G : Graph) (e : E G) :
    G.c e ≤ (2:ℚ)^(graphWord G).length := by
  have hD : 0 < ((G.c e).den : ℚ) := by exact_mod_cast (G.c e).pos
  have hDen : (1:ℚ) ≤ (G.c e).den := by exact_mod_cast (G.c e).pos
  have hn : (G.c e).num.natAbs.size ≤ (vectorWord G.c).length := by
    have hs : (ratWord (G.c e)).length ≤ (vectorWord G.c).length := by
      simp only [vectorWord,List.length_flatMap,List.map_ofFn,Function.comp_def,List.sum_ofFn]
      exact single_le_sum (f := fun i => (ratWord (G.c i)).length) (fun _ _ => Nat.zero_le _) (mem_univ e)
    rw [rat_word_length] at hs
    omega
  have hNum : ((G.c e).num : ℚ) ≤ (2:ℚ)^(graphWord G).length := by
    have hAbs := (Nat.lt_size_self (G.c e).num.natAbs).le.trans
      (Nat.pow_le_pow_right (by decide) (hn.trans (graph_cost_lengths G)))
    have h : (G.c e).num ≤ (2^(graphWord G).length : ℤ) :=
      Int.le_natAbs.trans (by exact_mod_cast hAbs)
    exact_mod_cast h
  conv_lhs => rw [← (G.c e).num_div_den]
  exact (div_le_iff₀ hD).mpr (hNum.trans (le_mul_of_one_le_right (by positivity) hDen))

lemma Graph.reference_card_le_edges (G : Graph) {T : Edges G} {r : V G} {U : Finset (Edges G)}
    (h : G.reference T r U) : U.card ≤ G.m := by
  classical
  have hd : (↑U : Set (Edges G)).PairwiseDisjoint id := by
    intro P hP Q hQ hn
    exact h.2.2 P hP Q hQ hn
  have hLe : U.biUnion id ⊆ T := by
    intro e he
    obtain ⟨P,hP,he'⟩ := mem_biUnion.mp he
    obtain ⟨u,v,rfl⟩ := (h.2.1 P hP).1.2.1
    exact (mem_filter.mp he').1
  calc
    U.card = ∑ _ ∈ U, 1 := by simp
    _ ≤ ∑ P ∈ U, P.card := sum_le_sum fun P hP => (card_pos.mpr (h.2.1 P hP).1.1)
    _ = (U.biUnion id).card := (card_biUnion hd).symm
    _ ≤ T.card := card_le_card hLe
    _ ≤ G.m := by simpa only [Fintype.card_fin] using card_le_univ T

private lemma family_price_grid (G : Graph) (T : Edges G) (U : Finset (Edges G))
    (h : ∀ P ∈ U, G.shadow T P) : integralAtScale (capacityScale G.c) (G.familyPrice T U) := by
  unfold Graph.familyPrice
  apply integralAtScale_sum
  intro P hP
  obtain ⟨e,_,he⟩ := G.shadowPrice_attained (h P hP).2.2
  rw [← he]
  exact capacity_integral_at_scale G.c e

/-- The denominator of a thin-set ratio has at most a linear number of input bits. -/
lemma Graph.ratio_den_bound (G : Graph) {T : Edges G} {r : V G} {U C : Finset (Edges G)} {b : ℕ}
    (hu : G.reference T r U) (hc : G.eligible T b U C) :
    (G.ratio T U C).den ≤ 2^(3*(graphWord G).length) := by
  let W := (graphWord G).length
  let U' := G.drop U C
  let D := capacityScale G.c
  have hD : 0 < D := prod_pos fun e _ => (G.c e).pos
  have hCastD : 0 < (D:ℚ) := by exact_mod_cast hD
  have hDmax : D ≤ 2^W := (capacityScale_le_vectorWord G.c).trans
    (Nat.pow_le_pow_right (by decide) (graph_cost_lengths G))
  have hU' : ∀ P ∈ U', G.shadow T P := fun P hP => (hu.2.1 _ (G.drop_subset U C hP)).1
  obtain ⟨j,hj⟩ := family_price_grid G T C hc.1.1
  obtain ⟨z,hz⟩ := family_price_grid G T U' hU'
  have hzPos : (0:ℤ) < z := by exact_mod_cast (hz.symm ▸ mul_pos hCastD hc.2)
  have hzNat : 0 < z.toNat := by omega
  have hzn : (z.toNat : ℚ) = (z:ℚ) := by exact_mod_cast (Int.toNat_of_nonneg hzPos.le)
  have hValue : G.ratio T U C = (j:ℚ)/z.toNat := by
    rw [Graph.ratio,hzn,hz,hj,mul_div_mul_left _ _ hCastD.ne']
  have hSize := (reduced_fraction_size _ j z.toNat hzNat hValue).1
  have hCard : U'.card ≤ G.m := (card_le_card (G.drop_subset U C)).trans (G.reference_card_le_edges hu)
  have hM : G.m ≤ 2^W := G.edgeCount_le_graphWord.trans Nat.lt_two_pow_self.le
  have hPrice : G.familyPrice T U' ≤ (2:ℚ)^(W+W) := by
    unfold Graph.familyPrice
    calc
      _ ≤ ∑ _ ∈ U', (2:ℚ)^W := sum_le_sum fun P hP => by
        obtain ⟨e,_,he⟩ := G.shadowPrice_attained (hU' P hP).2.2
        rw [← he]
        exact graph_cost_le_height G e
      _ = (U'.card:ℚ)*(2:ℚ)^W := by simp [nsmul_eq_mul]
      _ ≤ _ := by rw [pow_add]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard.trans hM) (by positivity)
  have hZmax : (z.toNat:ℚ) ≤ (2:ℚ)^(3*W) := by
    rw [hzn,hz,show 3*W = W+(W+W) by omega,pow_add]
    exact mul_le_mul (by exact_mod_cast hDmax) hPrice hc.2.le (by positivity)
  exact hSize.trans (by exact_mod_cast hZmax)

/-- Two distinct rationals with denominator at most `d` are separated by at least `1/d²`. -/
lemma rational_gap {p q : ℚ} {d : ℕ} (hp : p.den ≤ d) (hq : q.den ≤ d) (hlt : p < q) :
    (1:ℚ)/(d:ℚ)^2 ≤ q-p := by
  let z := q.num*(p.den:ℤ)-p.num*(q.den:ℤ)
  have hp' : 0 < (p.den:ℚ) := by exact_mod_cast p.pos
  have hq' : 0 < (q.den:ℚ) := by exact_mod_cast q.pos
  have hz : (z:ℚ)/(p.den*q.den) = q-p := by
    conv_rhs => rw [← q.num_div_den,← p.num_div_den]
    simp only [z,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    field_simp
  have hPos : 0 < z := by
    have hs : (0:ℚ) < z := (div_pos_iff_of_pos_right (mul_pos hp' hq')).mp (hz ▸ sub_pos.mpr hlt)
    exact_mod_cast hs
  have hD : (p.den:ℚ)*q.den ≤ (d:ℚ)^2 := by
    rw [pow_two]
    exact_mod_cast Nat.mul_le_mul hp hq
  rw [← hz]
  exact (one_div_le_one_div_of_le (mul_pos hp' hq') hD).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast (Int.add_one_le_of_lt hPos)) (mul_nonneg hp'.le hq'.le))

end WeightedECSS
