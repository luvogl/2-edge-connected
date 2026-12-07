module

public import Solution.Optimization.ExactLP.TerminalCover.ConePeeling
public import Solution.Optimization.ExactLP.TerminalCover.PerfectMatching
import all Solution.Optimization.ExactLP.TerminalCover.ConePeeling
import all Solution.Optimization.ExactLP.TerminalCover.PerfectMatching
import Solution.Optimization.ExactLP.Imports

/-! # Greedy decomposition of a fractional perfect matching -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

noncomputable section
open Classical

private theorem label_perfect_matching_crosses_odd_cut {V E : Type*} [Fintype V] [Fintype E]
    (ends : E → V × V) (hn : ∀ e, (ends e).1 ≠ (ends e).2)
    (J : Finset E) (hJ : LabelPerfectMatching ends J) (U : Finset V) (hU : Odd U.card) :
    1 ≤ (J ∩ matchingCut ends U).card := by
  classical
  by_contra! he
  have hEmpty : J ∩ matchingCut ends U = ∅ := card_eq_zero.mp (by omega)
  have hDegree (v : V) :
      (∑ e ∈ J, if e ∈ matchingCut ends {v} then 1 else 0) = (1 : ℕ) := by
    rw [sum_boole, filter_mem_eq_inter, hJ v]
    simp
  have hSum (e : E) :
      (∑ v ∈ U, if e ∈ matchingCut ends {v} then 1 else 0) =
        (if (ends e).1 ∈ U then 1 else 0) + (if (ends e).2 ∈ U then 1 else 0) := by
    have hTerm (v : V) :
        (if e ∈ matchingCut ends {v} then 1 else 0) =
          (if (ends e).1 = v then 1 else 0) + (if (ends e).2 = v then 1 else 0) := by
      by_cases ha : (ends e).1 = v <;> by_cases hb : (ends e).2 = v
      · exact (hn e (ha.trans hb.symm)).elim
      all_goals simp [matchingCut_singleton_mem ends hn, ha, hb]
    simp only [hTerm, sum_add_distrib, sum_ite_eq]
  have hEvenTerm (e : E) (he : e ∈ J) :
      (∑ v ∈ U, if e ∈ matchingCut ends {v} then 1 else 0) = 2 * (if (ends e).1 ∈ U then 1 else 0) := by
    have hNoCross : ¬ separatesEndpoints U (ends e) := by
      intro hc
      have hm := mem_inter.mpr ⟨he, (mem_matchingCut ends U e).mpr hc⟩
      rw [hEmpty] at hm
      exact notMem_empty e hm
    rw [hSum]
    by_cases ha : (ends e).1 ∈ U <;> by_cases hb : (ends e).2 ∈ U
    · simp [ha, hb]
    · exact (hNoCross (Or.inl ⟨ha, hb⟩)).elim
    · exact (hNoCross (Or.inr ⟨hb, ha⟩)).elim
    · simp [ha, hb]
  have hEven : Even U.card := by
    have hCard : U.card = 2 * (∑ e ∈ J, if (ends e).1 ∈ U then 1 else 0) := calc
      U.card = ∑ v ∈ U, ∑ e ∈ J, if e ∈ matchingCut ends {v} then 1 else 0 := by simp [hDegree]
      _ = ∑ e ∈ J, ∑ v ∈ U, if e ∈ matchingCut ends {v} then 1 else 0 := sum_comm
      _ = _ := by rw [mul_sum]; exact sum_congr rfl hEvenTerm
    exact even_iff_two_dvd.mpr ⟨_, hCard⟩
  exact (Nat.not_odd_iff_even.mpr hEven) hU

private abbrev MatchingConeRow (V E : Type*) :=
  Option (E ⊕ {U : Finset V // Odd U.card})

/-- The unnormalized residual stores the remaining total mass at `none`
and the remaining label weights at `some e`. -/
private def matchingResidual {E : Type*} (mass : ℚ) (weights : E → ℚ) : Option E → ℚ :=
  fun e => e.elim mass weights

private noncomputable def matchingConeRows {V E : Type*} [Fintype E] (ends : E → V × V) :
    MatchingConeRow V E → (Option E → ℚ) →ₗ[ℚ] ℚ
  | none => LinearMap.proj none
  | some (.inl e) => LinearMap.proj (some e)
  | some (.inr U) =>
      (∑ e ∈ matchingCut ends U.val, LinearMap.proj (some e)) - LinearMap.proj none

private theorem matching_cone_mass_row {V E : Type*} [Fintype E] (ends : E → V × V) (z : Option E → ℚ) :
    matchingConeRows ends none z = z none := rfl

private theorem matching_cone_edge_row {V E : Type*} [Fintype E] (ends : E → V × V) (z : Option E → ℚ) (e : E) :
    matchingConeRows ends (some (.inl e)) z = z (some e) := rfl

private theorem matching_cone_odd_row {V E : Type*} [Fintype E] (ends : E → V × V) (z : Option E → ℚ)
    (U : Finset V) (hU : Odd U.card) :
    matchingConeRows ends (some (.inr ⟨U, hU⟩)) z = (∑ e ∈ matchingCut ends U, z (some e)) - z none := by
  simp [matchingConeRows, LinearMap.sum_apply]

private structure ScaledPerfectMatching {V E : Type*} [Fintype E]
    (ends : E → V × V) (z : Option E → ℚ) : Prop where
  nonneg : ∀ r, 0 ≤ matchingConeRows ends r z
  degree : ∀ v, ∑ e ∈ matchingCut ends {v}, z (some e) = z none

private def matchingResidualAtom {E : Type*} (J : Finset E) : Option E → ℚ :=
  matchingResidual 1 (matchingIncidence J)

private theorem scaled_perfect_matching_atom {V E : Type*} [Fintype V] [Fintype E]
    (ends : E → V × V) (hn : ∀ e, (ends e).1 ≠ (ends e).2)
    (J : Finset E) (hJ : LabelPerfectMatching ends J) :
    ScaledPerfectMatching ends (matchingResidualAtom J) := by
  refine ⟨fun r => ?_, fun v => ?_⟩
  · rcases r with _ | (_ | ⟨U, hU⟩)
    · rw [matching_cone_mass_row]
      exact zero_le_one
    · rw [matching_cone_edge_row]
      change 0 ≤ matchingIncidence J _
      simp only [matchingIncidence]
      split <;> norm_num
    · rw [matching_cone_odd_row]
      change 0 ≤ (∑ e ∈ matchingCut ends U, (matchingIncidence J e : ℚ)) - 1
      rw [sub_nonneg, matchingIncidence_sum_cut]
      exact_mod_cast label_perfect_matching_crosses_odd_cut ends hn J hJ U hU
  · change (∑ e ∈ matchingCut ends {v}, (matchingIncidence J e : ℚ)) = 1
    rw [matchingIncidence_sum_cut, hJ v, Nat.cast_one]

private theorem scaled_perfect_matching_of_fractional {V E : Type*} [Fintype E]
    (ends : E → V × V) (x : E → ℚ) (hx : FractionalPerfectMatching ends x) :
    ScaledPerfectMatching ends (matchingResidual 1 x) := by
  refine ⟨fun r => ?_, hx.2.1⟩
  rcases r with _ | (e | ⟨U, hU⟩)
  · rw [matching_cone_mass_row]
    exact zero_le_one
  · exact hx.1 e
  · rw [matching_cone_odd_row]
    exact sub_nonneg.mpr (hx.2.2 U hU)

private theorem scaled_perfect_matching_zero_of_mass_zero {V E : Type*} [Fintype E]
    (ends : E → V × V) (hn : ∀ e, (ends e).1 ≠ (ends e).2)
    (z : Option E → ℚ) (hz : ScaledPerfectMatching ends z) (hm : z none = 0) : z = 0 := by
  funext r
  cases r with
  | none => exact hm
  | some e =>
    have hcut := hz.degree (ends e).1
    rw [hm] at hcut
    exact (sum_eq_zero_iff_of_nonneg (fun i _ => hz.nonneg (some (.inl i)))).mp hcut e
      ((matchingCut_singleton_mem ends hn _ _).mpr (Or.inl rfl))

private theorem scaled_perfect_matching_normalize {V E : Type*} [Fintype E]
    (ends : E → V × V) (z : Option E → ℚ) (hz : ScaledPerfectMatching ends z) (hm : 0 < z none) :
    FractionalPerfectMatching ends (fun e => z (some e) / z none) := by
  refine ⟨fun e => div_nonneg (hz.nonneg (some (.inl e))) hm.le, fun v => ?_, fun U hU => ?_⟩
  · rw [← sum_div, hz.degree v, div_self hm.ne']
  · rw [← sum_div, le_div_iff₀ hm, one_mul]
    have h := hz.nonneg (some (.inr ⟨U, hU⟩))
    rw [matching_cone_odd_row] at h
    exact sub_nonneg.mp h

/-- A positive residual has a perfect matching satisfying every currently tight row. -/
private theorem scaled_perfect_matching_exists_tight_atom {V E : Type*} [Fintype V] [Fintype E]
    (ends : E → V × V) (hn : ∀ e, (ends e).1 ≠ (ends e).2)
    (z : Option E → ℚ) (hz : ScaledPerfectMatching ends z) (hm : 0 < z none) :
    ∃ J : Finset E, LabelPerfectMatching ends J ∧
      matchingResidualAtom J ∈ coneTightSpace (matchingConeRows ends) z := by
  let norm (e : E) := z (some e) / z none
  have hHull := fractional_perfect_matching_hull ends norm hn (scaled_perfect_matching_normalize ends z hz hm)
  obtain ⟨ι, inst, w, points, hWeight, hTotal, hPoints, hSum⟩ := mem_convexHull_iff_exists_fintype.mp hHull
  let J (i : ι) := Classical.choose (hPoints i)
  have hJ (i : ι) : LabelPerfectMatching ends (J i) ∧ matchingIncidence (J i) = points i :=
    Classical.choose_spec (hPoints i)
  have hRepresentation : (∑ i, (z none * w i) • matchingResidualAtom (J i)) = z := by
    funext r
    rw [matching_eval_sum]
    cases r with
    | none =>
      simp only [Pi.smul_apply, smul_eq_mul, matchingResidualAtom, matchingResidual, Option.elim_none, mul_one]
      rw [← mul_sum, hTotal, mul_one]
    | some e =>
      have hE := congrFun hSum e
      rw [matching_eval_sum] at hE
      simp only [Pi.smul_apply, smul_eq_mul] at hE
      simp only [Pi.smul_apply, smul_eq_mul, matchingResidualAtom, matchingResidual, Option.elim_some, mul_assoc]
      have hPoint (i : ι) : (matchingIncidence (J i) e : ℚ) = points i e := congrFun (hJ i).2 e
      simp only [hPoint, ← mul_sum, hE, norm]
      rw [mul_comm, div_mul_cancel₀ _ hm.ne']
  have hPositive : ∃ i, 0 < w i := by
    by_contra! h
    have hZero : ∑ i, w i = 0 := by
      simp only [fun i => le_antisymm (h i) (hWeight i), sum_const_zero]
    exact zero_ne_one (hZero.symm.trans hTotal)
  obtain ⟨i, hwi⟩ := hPositive
  refine ⟨J i, (hJ i).1, (mem_cone_tight_space _ _ _).mpr ?_⟩
  intro row hTight
  rw [← hRepresentation, map_sum] at hTight
  simp only [map_smul, smul_eq_mul] at hTight
  have hNonneg (j : ι) (_ : j ∈ univ) :
      0 ≤ (z none * w j) * matchingConeRows ends row (matchingResidualAtom (J j)) :=
    mul_nonneg (mul_nonneg hm.le (hWeight j)) (scaled_perfect_matching_atom ends hn (J j) (hJ j).1 |>.nonneg row)
  have hZero := (sum_eq_zero_iff_of_nonneg hNonneg).mp hTight i (mem_univ i)
  exact (mul_eq_zero.mp hZero).resolve_left (mul_pos hm hwi).ne'

private def matchingPeelDimension {V E : Type*} [Fintype E]
    (ends : E → V × V) (z : Option E → ℚ) : ℕ :=
  Module.finrank ℚ (coneTightSpace (matchingConeRows ends) z)

private theorem matching_peel_dimension_le {V E : Type*} [Fintype E]
    (ends : E → V × V) (z : Option E → ℚ) :
    matchingPeelDimension ends z ≤ Fintype.card E + 1 := by
  simpa only [matchingPeelDimension, Module.finrank_fintype_fun_eq_card, Fintype.card_option] using
    Submodule.finrank_le (coneTightSpace (matchingConeRows ends) z)

/-- An admissible greedy subtraction preserves the degree equations. The
remaining inequalities decide whether the subtraction is feasible. -/
private theorem scaled_perfect_matching_subtract_iff {V E : Type*} [Fintype V] [Fintype E]
    (ends : E → V × V) (point direction : Option E → ℚ)
    (hx : ScaledPerfectMatching ends point) (hd : ScaledPerfectMatching ends direction) (t : ℚ) :
    ScaledPerfectMatching ends (point - t • direction) ↔
      ∀ r, 0 ≤ matchingConeRows ends r (point - t • direction) := by
  refine ⟨ScaledPerfectMatching.nonneg, fun h => ⟨h, fun v => ?_⟩⟩
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum, hx.degree v, hd.degree v]

private structure MatchingPeelStep {V E : Type*} [Fintype E]
    (ends : E → V × V) (z : Option E → ℚ) (J : Finset E) (t : ℚ) : Prop where
  matching : LabelPerfectMatching ends J
  tight : matchingResidualAtom J ∈ coneTightSpace (matchingConeRows ends) z
  positive : 0 < t
  limiting : ∃ row, 0 < matchingConeRows ends row (matchingResidualAtom J) ∧
    t = matchingConeRows ends row z / matchingConeRows ends row (matchingResidualAtom J)
  maximal : ∀ s : ℚ, ScaledPerfectMatching ends (z - s • matchingResidualAtom J) ↔ s ≤ t
  progress : matchingPeelDimension ends (z - t • matchingResidualAtom J) < matchingPeelDimension ends z

private theorem scaled_perfect_matching_peel_atom {V E : Type*} [Fintype V] [Fintype E]
    (ends : E → V × V) (hn : ∀ e, (ends e).1 ≠ (ends e).2)
    (z : Option E → ℚ) (hz : ScaledPerfectMatching ends z)
    (J : Finset E) (hJ : LabelPerfectMatching ends J)
    (hFace : matchingResidualAtom J ∈ coneTightSpace (matchingConeRows ends) z) :
    ∃ t : ℚ, MatchingPeelStep ends z J t := by
  let _ : Fintype (MatchingConeRow V E) := Fintype.ofFinite _
  have hAtom := scaled_perfect_matching_atom ends hn J hJ
  obtain ⟨t, row, ht, hRow, hRatio, hMax, hDrop⟩ := cone_peel_maximum (matchingConeRows ends)
    z (matchingResidualAtom J) hz.nonneg hAtom.nonneg hFace ⟨none, zero_lt_one⟩
  exact ⟨t, hJ, hFace, ht, ⟨row, hRow, hRatio⟩,
    fun s => (scaled_perfect_matching_subtract_iff ends z _ hz hAtom s).trans (hMax s),
    Submodule.finrank_lt_finrank_of_lt hDrop⟩

/-- A greedy run continues with the unnormalized residual after each peel. -/
private inductive MatchingPeelTrace {V E : Type*} [Fintype E] (ends : E → V × V) :
    (Option E → ℚ) → List (Finset E × ℚ) → Prop
  | done : MatchingPeelTrace ends 0 []
  | peel {z : Option E → ℚ} {J : Finset E} {t : ℚ} {rest : List (Finset E × ℚ)}
      (step : MatchingPeelStep ends z J t)
      (tail : MatchingPeelTrace ends (z - t • matchingResidualAtom J) rest) :
      MatchingPeelTrace ends z ((J, t) :: rest)

private theorem scaled_perfect_matching_greedy_trace {V E : Type*} [Fintype V] [Fintype E]
    (ends : E → V × V) (hn : ∀ e, (ends e).1 ≠ (ends e).2)
    (z : Option E → ℚ) (hz : ScaledPerfectMatching ends z) :
    ∃ entries, MatchingPeelTrace ends z entries := by
  generalize hSize : matchingPeelDimension ends z = dim
  induction dim using Nat.strong_induction_on generalizing z with
  | ind dim ih =>
    have hMass : 0 ≤ z none := hz.nonneg none
    by_cases hm : z none = 0
    · have hZero := scaled_perfect_matching_zero_of_mass_zero ends hn z hz hm
      rw [hZero]
      exact ⟨[], .done⟩
    · obtain ⟨J, hJ, hTight⟩ :=
        scaled_perfect_matching_exists_tight_atom ends hn z hz (hMass.lt_of_ne (Ne.symm hm))
      obtain ⟨t, hStep⟩ := scaled_perfect_matching_peel_atom ends hn z hz J hJ hTight
      obtain ⟨rest, hRest⟩ := ih _ (hStep.progress.trans_eq hSize) _ ((hStep.maximal t).mpr le_rfl) rfl
      exact ⟨(J, t) :: rest, .peel hStep hRest⟩

private theorem matching_peel_trace_length {V E : Type*} [Fintype E]
    {ends : E → V × V} {z : Option E → ℚ} {entries : List (Finset E × ℚ)}
    (trace : MatchingPeelTrace ends z entries) :
    entries.length ≤ matchingPeelDimension ends z := by
  induction trace with
  | done => exact Nat.zero_le _
  | peel step _ ih => exact Nat.succ_le_of_lt (ih.trans_lt step.progress)

private theorem matching_peel_trace_atoms {V E : Type*} [Fintype E]
    {ends : E → V × V} {z : Option E → ℚ} {entries : List (Finset E × ℚ)}
    (trace : MatchingPeelTrace ends z entries) :
    ∀ entry ∈ entries, LabelPerfectMatching ends entry.1 ∧ 0 < entry.2 := by
  induction trace with
  | done => simp
  | peel step _ ih =>
    intro entry h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨step.matching, step.positive⟩
    · exact ih entry h

private theorem matching_peel_trace_sum {V E : Type*} [Fintype E]
    {ends : E → V × V} {z : Option E → ℚ} {entries : List (Finset E × ℚ)}
    (trace : MatchingPeelTrace ends z entries) :
    (entries.map (fun entry => entry.2 • matchingResidualAtom entry.1)).sum = z := by
  induction trace with
  | done => rfl
  | peel step _ ih =>
    rw [List.map_cons, List.sum_cons, ih, add_comm, sub_add_cancel]

/-- Maximal peeling gives at most one more positive term than the number of
labelled edges, even though the perfect matching polytope has exponentially
many possible odd-cut rows. -/
private theorem fractional_perfect_matching_greedy_trace {V E : Type*} [Fintype V] [Fintype E]
    (ends : E → V × V) (hn : ∀ e, (ends e).1 ≠ (ends e).2)
    (x : E → ℚ) (hx : FractionalPerfectMatching ends x) :
    ∃ entries, MatchingPeelTrace ends (matchingResidual 1 x) entries ∧
      entries.length ≤ Fintype.card E + 1 ∧
      (∀ entry ∈ entries, LabelPerfectMatching ends entry.1 ∧ 0 < entry.2) ∧
      (entries.map (fun entry => entry.2 • matchingResidualAtom entry.1)).sum = matchingResidual 1 x := by
  obtain ⟨entries, hTrace⟩ :=
    scaled_perfect_matching_greedy_trace ends hn _ (scaled_perfect_matching_of_fractional ends x hx)
  exact ⟨entries, hTrace, (matching_peel_trace_length hTrace).trans (matching_peel_dimension_le _ _),
    matching_peel_trace_atoms hTrace, matching_peel_trace_sum hTrace⟩

end

end BoundedWeights.ExactLP
