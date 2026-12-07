module

public import Solution.Optimization.ExactLP.TerminalCover.MatchingPeeling
public import Solution.Optimization.ExactLP.WordEncoding
import all Solution.Optimization.ExactLP.TerminalCover.MatchingPeeling
import all Solution.Optimization.ExactLP.WordEncoding
import Solution.Optimization.ExactLP.Imports

/-! # Denominator bounds for matching peeling -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

noncomputable section
open Classical

private def OnRationalGrid (D : ℕ) (q : ℚ) : Prop :=
  ∃ a : ℤ, (a : ℚ) = (D : ℚ) * q

private theorem matching_cone_row_on_grid {V E : Type*} [Fintype E] (ends : E → V × V)
    (z : Option E → ℚ) (D : ℕ) (hz : ∀ i, OnRationalGrid D (z i)) (row : MatchingConeRow V E) :
    OnRationalGrid D (matchingConeRows ends row z) := by
  rcases row with _ | (e | ⟨U, hU⟩)
  · exact hz none
  · exact hz (some e)
  · rw [matching_cone_odd_row]
    choose a ha using hz
    refine ⟨(∑ e ∈ matchingCut ends U, a (some e)) - a none, ?_⟩
    rw [Int.cast_sub, Int.cast_sum, mul_sub, mul_sum]
    simp only [ha]

private theorem matching_cone_atom_row_natural {V E : Type*} [Fintype E]
    (ends : E → V × V) (J : Finset E) (row : MatchingConeRow V E)
    (hPositive : 0 < matchingConeRows ends row (matchingResidualAtom J)) :
    ∃ c : ℕ, 0 < c ∧ c ≤ Fintype.card E + 1 ∧ (c : ℚ) = matchingConeRows ends row (matchingResidualAtom J) := by
  rcases row with _ | (e | ⟨U, hU⟩)
  · exact ⟨1, Nat.one_pos, Nat.le_add_left _ _, rfl⟩
  · by_cases he : e ∈ J
    · refine ⟨1, Nat.one_pos, Nat.le_add_left _ _, ?_⟩
      simp [matching_cone_edge_row, matchingResidualAtom, matchingResidual, matchingIncidence, he]
    · simp [matching_cone_edge_row, matchingResidualAtom, matchingResidual, matchingIncidence, he] at hPositive
  · let count := (J ∩ matchingCut ends U).card
    have hEval : matchingConeRows ends (some (.inr ⟨U, hU⟩)) (matchingResidualAtom J) = (count : ℚ) - 1 := by
      rw [matching_cone_odd_row]
      exact congrArg (fun q : ℚ => q - 1) (matchingIncidence_sum_cut ends J U)
    have hPos : 1 < count := by
      rw [hEval, sub_pos] at hPositive
      exact_mod_cast hPositive
    have hBound : count ≤ Fintype.card E := card_le_univ _
    refine ⟨count - 1, by omega, by omega, ?_⟩
    rw [hEval, Nat.cast_sub hPos.le, Nat.cast_one]

private theorem matching_cone_ratio_on_grid {V E : Type*} [Fintype E]
    (ends : E → V × V) (z : Option E → ℚ) (D : ℕ) (hz : ∀ i, OnRationalGrid D (z i))
    (J : Finset E) (row : MatchingConeRow V E)
    (hPositive : 0 < matchingConeRows ends row (matchingResidualAtom J)) :
    ∃ c : ℕ, 0 < c ∧ c ≤ Fintype.card E + 1 ∧
      OnRationalGrid (D * c) (matchingConeRows ends row z / matchingConeRows ends row (matchingResidualAtom J)) := by
  obtain ⟨c, hc, hBound, hSlope⟩ := matching_cone_atom_row_natural ends J row hPositive
  obtain ⟨a, ha⟩ := matching_cone_row_on_grid ends z D hz row
  refine ⟨c, hc, hBound, a, ?_⟩
  rw [ha, Nat.cast_mul, mul_assoc, hSlope]
  rw [mul_comm (matchingConeRows ends row (matchingResidualAtom J)), div_mul_cancel₀ _ hPositive.ne']

private theorem matching_residual_atom_on_grid {E : Type*} (J : Finset E) (i : Option E) :
    OnRationalGrid 1 (matchingResidualAtom J i) := by
  cases i with
  | none => exact ⟨1, by simp [matchingResidualAtom, matchingResidual]⟩
  | some e =>
    by_cases he : e ∈ J
    · exact ⟨1, by simp [matchingResidualAtom, matchingResidual, matchingIncidence, he]⟩
    · exact ⟨0, by simp [matchingResidualAtom, matchingResidual, matchingIncidence, he]⟩

/-- A step multiplies the common denominator by at most the number of labels plus one. -/
private theorem matching_peel_step_on_grid {V E : Type*} [Fintype E]
    {ends : E → V × V} {z : Option E → ℚ} {J : Finset E} {t : ℚ}
    (step : MatchingPeelStep ends z J t) (D : ℕ) (hz : ∀ i, OnRationalGrid D (z i)) :
    ∃ c : ℕ, 0 < c ∧ c ≤ Fintype.card E + 1 ∧ OnRationalGrid (D * c) t ∧
      ∀ i, OnRationalGrid (D * c) ((z - t • matchingResidualAtom J) i) := by
  obtain ⟨row, hSlope, hRatio⟩ := step.limiting
  obtain ⟨c, hc, hBound, hGrid⟩ := matching_cone_ratio_on_grid ends z D hz J row hSlope
  have ht : OnRationalGrid (D * c) t := hRatio ▸ hGrid
  obtain ⟨a, ha⟩ := ht
  refine ⟨c, hc, hBound, ⟨a, ha⟩, fun i => ?_⟩
  obtain ⟨n, hn⟩ := hz i
  obtain ⟨b, hb⟩ := matching_residual_atom_on_grid J i
  refine ⟨(c : ℤ) * n - a * b, ?_⟩
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, hn, ha, hb, Nat.cast_one, one_mul,
    Nat.cast_mul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem rational_grid_unit_bits {D : ℕ} {q : ℚ} (hD : 0 < D) (hq : OnRationalGrid D q)
    (hLow : 0 ≤ q) (hHigh : q ≤ 1) : q.den ≤ D ∧ q.num.natAbs ≤ D := by
  obtain ⟨a, ha⟩ := hq
  have hFrac : q = (a : ℚ) / (D : ℚ) :=
    (eq_div_iff (Nat.cast_ne_zero.mpr hD.ne')).mpr (by rw [ha, mul_comm])
  have hA0 : 0 ≤ a := by
    exact_mod_cast show (0 : ℚ) ≤ (a : ℚ) by rw [ha]; exact mul_nonneg (Nat.cast_nonneg _) hLow
  have hA1 : a ≤ (D : ℤ) := by
    exact_mod_cast show (a : ℚ) ≤ (D : ℚ) by rw [ha]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) hHigh
  have hAbs : a.natAbs ≤ D := by
    exact_mod_cast show (a.natAbs : ℤ) ≤ (D : ℤ) by rw [Int.natAbs_of_nonneg hA0]; exact hA1
  have hSize := reduced_fraction_size q a D hD hFrac
  exact ⟨hSize.1, hSize.2.trans hAbs⟩

private theorem matching_peel_step_mass_le {V E : Type*} [Fintype E]
    {ends : E → V × V} {z : Option E → ℚ} {J : Finset E} {t : ℚ}
    (step : MatchingPeelStep ends z J t) : t ≤ z none := by
  have h := ((step.maximal t).mpr le_rfl).nonneg none
  rw [matching_cone_mass_row] at h
  simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, matchingResidualAtom, matchingResidual,
    Option.elim_none, mul_one, sub_nonneg] using h

private theorem matching_peel_trace_bits {V E : Type*} [Fintype E]
    {ends : E → V × V} {z : Option E → ℚ} {entries : List (Finset E × ℚ)}
    (trace : MatchingPeelTrace ends z entries) (D : ℕ) (hD : 0 < D)
    (hz : ∀ i, OnRationalGrid D (z i)) (hMass : z none ≤ 1) :
    ∀ entry ∈ entries,
      entry.2.den ≤ D * (Fintype.card E + 1) ^ entries.length ∧
      entry.2.num.natAbs ≤ D * (Fintype.card E + 1) ^ entries.length := by
  induction trace generalizing D with
  | done => simp
  | @peel point J t rest step tail ih =>
    obtain ⟨c, hc, hBound, hGrid, hNext⟩ := matching_peel_step_on_grid step D hz
    have hPos : 0 < D * c := Nat.mul_pos hD hc
    have hT := matching_peel_step_mass_le step
    have hRestMass : (point - t • matchingResidualAtom J) none ≤ 1 := by
      change point none - t * 1 ≤ 1
      linarith [step.positive]
    let B := Fintype.card E + 1
    have hProduct : D * c * B ^ rest.length ≤ D * B ^ ((J, t) :: rest).length := by
      rw [List.length_cons, pow_succ', ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hBound)
    intro entry hEntry
    rcases List.mem_cons.mp hEntry with rfl | he
    · have hp := rational_grid_unit_bits hPos hGrid step.positive.le (hT.trans hMass)
      have hSmall : D * c ≤ D * B ^ ((J, t) :: rest).length :=
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by dsimp [B]; omega))).trans hProduct
      exact ⟨hp.1.trans hSmall, hp.2.trans hSmall⟩
    · have hs := ih (D * c) hPos hNext hRestMass entry he
      exact ⟨hs.1.trans hProduct, hs.2.trans hProduct⟩

private theorem matching_initial_grid {E : Type*} [Fintype E] (x : E → ℚ) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ (∑ e, (x e).den.size) ∧
      ∀ i, OnRationalGrid D (matchingResidual 1 x i) := by
  let D := ∏ e, (x e).den
  have hD : 0 < D := prod_pos fun e _ => (x e).pos
  refine ⟨D, hD, ?_, fun i => ?_⟩
  · calc
      D ≤ ∏ e, 2 ^ (x e).den.size := prod_le_prod fun e _ => (Nat.lt_size_self _).le
      _ = 2 ^ (∑ e, (x e).den.size) := by rw [← prod_pow_eq_pow_sum]
  · cases i with
    | none => exact ⟨(D : ℤ), by simp [matchingResidual]⟩
    | some e =>
      obtain ⟨k, hk⟩ := dvd_prod_of_mem (fun e => (x e).den) (mem_univ e)
      refine ⟨(k : ℤ) * (x e).num, ?_⟩
      rw [Int.cast_mul, Int.cast_natCast, show D = (x e).den * k from hk, Nat.cast_mul]
      change (k : ℚ) * ((x e).num : ℚ) = ((x e).den : ℚ) * (k : ℚ) * x e
      rw [mul_comm ((x e).den : ℚ), mul_assoc, mul_comm ((x e).den : ℚ), Rat.mul_den_eq_num]

private def matchingPeelBitExponent {E : Type*} [Fintype E] (x : E → ℚ) : ℕ :=
  (∑ e, (x e).den.size) + (Fintype.card E + 1).size * (Fintype.card E + 1)

/-- The greedy decomposition has a polynomial bound on its length and on
the bit length of each canonical rational weight. -/
private theorem fractional_perfect_matching_greedy_binary_trace {V E : Type*} [Fintype V] [Fintype E]
    (ends : E → V × V) (hn : ∀ e, (ends e).1 ≠ (ends e).2)
    (x : E → ℚ) (hx : FractionalPerfectMatching ends x) :
    ∃ entries, MatchingPeelTrace ends (matchingResidual 1 x) entries ∧
      entries.length ≤ Fintype.card E + 1 ∧
      (∀ entry ∈ entries, LabelPerfectMatching ends entry.1 ∧ 0 < entry.2 ∧
        (ratWord entry.2).length ≤ 4 * matchingPeelBitExponent x + 7) ∧
      (entries.map (fun entry => entry.2 • matchingResidualAtom entry.1)).sum = matchingResidual 1 x := by
  obtain ⟨entries, hTrace, hLen, hAtoms, hSum⟩ := fractional_perfect_matching_greedy_trace ends hn x hx
  obtain ⟨D, hD, hDSize, hGrid⟩ := matching_initial_grid x
  let B := Fintype.card E + 1
  have hPower : B ^ entries.length ≤ 2 ^ (B.size * B) := calc
    B ^ entries.length ≤ (2 ^ B.size) ^ entries.length := Nat.pow_le_pow_left (Nat.lt_size_self B).le _
    _ ≤ (2 ^ B.size) ^ B := Nat.pow_le_pow_right (by positivity) hLen
    _ = 2 ^ (B.size * B) := (pow_mul _ _ _).symm
  have hMax := (Nat.mul_le_mul hDSize hPower).trans_eq (pow_add _ _ _).symm
  refine ⟨entries, hTrace, hLen, fun entry he => ⟨(hAtoms entry he).1, (hAtoms entry he).2, ?_⟩, hSum⟩
  have hBits := matching_peel_trace_bits hTrace D hD hGrid le_rfl entry he
  have hDen := Nat.size_le_size (hBits.1.trans hMax)
  have hNum := Nat.size_le_size (hBits.2.trans hMax)
  rw [Nat.size_pow] at hDen hNum
  rw [rat_word_length, matchingPeelBitExponent]
  change _ ≤ 4 * ((∑ e, (x e).den.size) + B.size * B) + 7
  omega

end

end BoundedWeights.ExactLP
