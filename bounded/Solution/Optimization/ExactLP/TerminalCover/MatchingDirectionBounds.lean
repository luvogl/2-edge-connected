module

public import Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionBoundary
public import Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionQueries
import all Solution.Optimization.ExactLP.Slack.LPObjectiveThreshold
import all Solution.Optimization.ExactLP.Slack.PotentialReport
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionBoundary
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionQueries
import all Solution.Optimization.ExactLP.TerminalCover.MatchingPeelBounds
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualEncoding
import all Solution.Optimization.ExactLP.TerminalCover.MatchingTightDirections
import all Solution.Optimization.ExactLP.WordEncoding
import Solution.Optimization.ExactLP.Imports

/-! # Bit bounds for matching directions and boundary ratios -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private theorem matching_point_wire_length (G : Instance) (x : Point G) :
    (pointWord x).length = ∑ i, (ratWord (x i)).length := by
  simp only [pointWord, List.length_flatMap, List.map_ofFn, List.sum_ofFn, Function.comp_apply]

private structure MatchingDirectionGrid {E : Type*} [Fintype E] (w : Option E → ℚ) (L D : ℕ) : Prop where
  positive : 0 < D
  grid : ∀ i, OnRationalGrid D (w i)
  denominator : D ≤ 2 ^ L
  size : matchingDirectionSize w ≤ (2 : ℚ) ^ (2 * L)

private theorem matching_direction_grid_of_wire_length {E : Type*} [Fintype E] (w : Option E → ℚ) (L : ℕ)
    (hLength : (∑ i, (ratWord (w i)).length) ≤ L) : ∃ D : ℕ, MatchingDirectionGrid w L D := by
  obtain ⟨D, hD, hBits, hGrid⟩ := matching_initial_grid w
  have hWidth : (∑ i, (w i).den.size) ≤ L := (sum_le_sum fun i _ => by rw [rat_word_length]; omega).trans hLength
  have hAbs (i : Option E) : |w i| ≤ (2 : ℚ) ^ L := by
    have hi : (ratWord (w i)).length ≤ L := (single_le_sum (f := fun j : Option E => (ratWord (w j)).length)
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hLength
    have hw : (w i).num.natAbs.size ≤ L := by rw [rat_word_length] at hi; omega
    have h := (Nat.lt_size_self (w i).num.natAbs).le.trans
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hw)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using rat_abs_le_of_numerator_le (w i) ((2 : ℕ) ^ L) h
  have hCount : Fintype.card (Option E) ≤ L := calc
    _ = ∑ _ : Option E, (1 : ℕ) := by simp
    _ ≤ ∑ i, (ratWord (w i)).length := sum_le_sum fun i _ => by rw [rat_word_length]; omega
    _ ≤ L := hLength
  have hCountQ : (Fintype.card (Option E) : ℚ) ≤ (2 : ℚ) ^ L := by
    exact_mod_cast hCount.trans (Nat.lt_two_pow_self (n := L)).le
  refine ⟨D, hD, fun i => hGrid (some i), hBits.trans (Nat.pow_le_pow_right (by decide) hWidth), ?_⟩
  calc
    _ ≤ ∑ _ : Option E, (2 : ℚ) ^ L := sum_le_sum (fun i _ => hAbs i)
    _ = (Fintype.card (Option E) : ℚ) * (2 : ℚ) ^ L := by simp [nsmul_eq_mul]
    _ ≤ (2 : ℚ) ^ L * (2 : ℚ) ^ L := mul_le_mul_of_nonneg_right hCountQ (by positivity)
    _ = _ := by rw [two_mul, pow_add]

private theorem matching_direction_packet_grids (G : Instance) (z d : Option (Fin G.m) → ℚ) (hd : d none = 0) :
    let L := (matchingDirectionPacketWord G z d).length
    ∃ D K : ℕ, MatchingDirectionGrid z L D ∧ MatchingDirectionGrid d L K := by
  let zx : Point G := fun e => z (some e)
  let dx : Point G := fun e => d (some e)
  let L := (matchingDirectionPacketWord G z d).length
  have hWire : L = 2 * (pointWord dx).length + 1 +
      (2 * (graphWord G).length + 1 + (2 * (ratWord (z none)).length + 1 + (pointWord zx).length)) := by
    simp only [L, matchingDirectionPacketWord, matchingResidualInputWord, slack_context_word_length]
    rfl
  have hz : (∑ i, (ratWord (z i)).length) ≤ L := by
    rw [Fintype.sum_option]
    change (ratWord (z none)).length + (∑ i, (ratWord (zx i)).length) ≤ L
    rw [← matching_point_wire_length, hWire]
    omega
  have hdLength : (∑ i, (ratWord (d i)).length) ≤ L := by
    have hZero : (ratWord (0 : ℚ)).length = 5 := by decide
    have hMass : 3 ≤ (ratWord (z none)).length := by rw [rat_word_length]; omega
    rw [Fintype.sum_option]
    change (ratWord (d none)).length + (∑ i, (ratWord (dx i)).length) ≤ L
    rw [hd, hZero, ← matching_point_wire_length, hWire]
    omega
  obtain ⟨D, hD⟩ := matching_direction_grid_of_wire_length z L hz
  obtain ⟨K, hK⟩ := matching_direction_grid_of_wire_length d L hdLength
  exact ⟨D, K, hD, hK⟩

private theorem matching_direction_ratio_size {V E : Type*} [Fintype E] (ends : E → V × V)
    (z d : Option E → ℚ) (L D K : ℕ) (hZ : MatchingDirectionGrid z L D) (hD : MatchingDirectionGrid d L K)
    (r : MatchingConeRow V E) (hSlope : matchingConeRows ends r d < 0) :
    let q := matchingConeRows ends r z / (-matchingConeRows ends r d)
    q.den ≤ 2 ^ (4 * L) ∧ q.num.natAbs ≤ 2 ^ (4 * L) := by
  let q := matchingConeRows ends r z / (-matchingConeRows ends r d)
  obtain ⟨a, b, hb, ha, hbQ, hEq⟩ := matching_direction_positive_ratio_grid ends z d D K hZ.grid hD.grid r hSlope hD.positive
  have hFraction : q = ((a * (K : ℤ) : ℤ) : ℚ) / (D * b : ℕ) := by
    apply (eq_div_iff (by exact_mod_cast (Nat.mul_pos hZ.positive hb).ne')).2
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_comm q, hEq]
  have hAbs := fun w => matching_cone_row_abs_le_direction_size ends w r
  have hProduct (n : ℕ) (c : ℚ) (hn : n ≤ 2 ^ L) (hc : |c| ≤ (2 : ℚ) ^ (2 * L)) :
      (n : ℚ) * |c| ≤ (2 : ℚ) ^ (3 * L) := by
    have hnQ : (n : ℚ) ≤ (2 : ℚ) ^ L := by exact_mod_cast hn
    calc
      _ ≤ (2 : ℚ) ^ L * (2 : ℚ) ^ (2 * L) := mul_le_mul hnQ hc (abs_nonneg _) (by positivity)
      _ = _ := by rw [← pow_add, show L + 2 * L = 3 * L by omega]
  have ha' : a.natAbs ≤ 2 ^ (3 * L) := by
    exact_mod_cast show (a.natAbs : ℚ) ≤ (2 : ℚ) ^ (3 * L) by
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, ha, abs_mul, abs_of_nonneg (Nat.cast_nonneg D)]
      exact hProduct D _ hZ.denominator ((hAbs z).trans hZ.size)
  have hb' : b ≤ 2 ^ (3 * L) := by
    exact_mod_cast show (b : ℚ) ≤ (2 : ℚ) ^ (3 * L) by
      rw [hbQ, ← abs_of_neg hSlope]
      exact hProduct K _ hD.denominator ((hAbs d).trans hD.size)
  have hSize := reduced_fraction_size q (a * (K : ℤ)) (D * b) (Nat.mul_pos hZ.positive hb) hFraction
  refine ⟨hSize.1.trans ?_, hSize.2.trans ?_⟩
  · calc
      D * b ≤ 2 ^ L * 2 ^ (3 * L) := Nat.mul_le_mul hZ.denominator hb'
      _ = _ := by rw [← pow_add, show L + 3 * L = 4 * L by omega]
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    calc
      a.natAbs * K ≤ 2 ^ (3 * L) * 2 ^ L := Nat.mul_le_mul ha' hD.denominator
      _ = _ := by rw [← pow_add, show 3 * L + L = 4 * L by omega]

end BoundedWeights.ExactLP
