module

public import Solution.Optimization.ExactLP.TerminalCover.MatchingPeeling
import all Solution.Optimization.ExactLP.TerminalCover.MatchingPeeling
import all Solution.Optimization.ExactLP.TerminalCover.PerfectMatching
import Solution.Optimization.ExactLP.Imports

/-! # Matching feasibility and decomposition under finite label orders -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private def matchingEndsOnFin {V E : Type*} {n m : ℕ} (ends : E → V × V)
    (vertices : V ≃ Fin n) (labels : E ≃ Fin m) (e : Fin m) : Fin n × Fin n :=
  (vertices (ends (labels.symm e)).1, vertices (ends (labels.symm e)).2)

private theorem matching_ends_on_fin_loopless {V E : Type*} {n m : ℕ} (ends : E → V × V)
    (hn : ∀ e, (ends e).1 ≠ (ends e).2) (vertices : V ≃ Fin n) (labels : E ≃ Fin m) (e : Fin m) :
    (matchingEndsOnFin ends vertices labels e).1 ≠ (matchingEndsOnFin ends vertices labels e).2 :=
  fun h => hn (labels.symm e) (vertices.injective h)

private theorem matching_cut_on_fin {V E : Type*} [Fintype E] {n m : ℕ} (ends : E → V × V)
    (vertices : V ≃ Fin n) (labels : E ≃ Fin m) (U : Finset (Fin n)) :
    matchingCut (matchingEndsOnFin ends vertices labels) U =
      (matchingCut ends (U.map vertices.symm.toEmbedding)).map labels.toEmbedding := by
  ext e
  simp only [mem_map_equiv, mem_matchingCut, matchingEndsOnFin, separatesEndpoints, Equiv.symm_symm]

private theorem fractional_perfect_matching_on_fin {V E : Type*} [Fintype E] {n m : ℕ}
    (ends : E → V × V) (vertices : V ≃ Fin n) (labels : E ≃ Fin m)
    (x : E → ℚ) (hx : FractionalPerfectMatching ends x) :
    FractionalPerfectMatching (matchingEndsOnFin ends vertices labels) (fun e => x (labels.symm e)) := by
  have hCut (U : Finset (Fin n)) :
      (∑ e ∈ matchingCut (matchingEndsOnFin ends vertices labels) U, x (labels.symm e)) =
        ∑ e ∈ matchingCut ends (U.map vertices.symm.toEmbedding), x e := by
    rw [matching_cut_on_fin, sum_map]
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
  refine ⟨fun e => hx.1 _, fun v => ?_, fun U hU => ?_⟩
  · rw [hCut, map_singleton, Equiv.toEmbedding_apply]
    exact hx.2.1 _
  · rw [hCut]
    exact hx.2.2 _ (by simpa only [card_map] using hU)

private theorem labelled_perfect_matching_from_fin {V E : Type*} [Fintype E] {n m : ℕ}
    (ends : E → V × V) (vertices : V ≃ Fin n) (labels : E ≃ Fin m)
    (J : Finset (Fin m)) (hJ : LabelPerfectMatching (matchingEndsOnFin ends vertices labels) J) :
    LabelPerfectMatching ends (J.map labels.symm.toEmbedding) := by
  classical
  intro v
  have hCut := matching_cut_on_fin ends vertices labels ({vertices v} : Finset (Fin n))
  simp only [map_singleton, Equiv.toEmbedding_apply, Equiv.symm_apply_apply] at hCut
  have hSet : ((J.map labels.symm.toEmbedding) ∩ matchingCut ends {v}).map labels.toEmbedding =
      J ∩ matchingCut (matchingEndsOnFin ends vertices labels) {vertices v} := by
    ext e
    simp only [hCut, mem_map_equiv, mem_inter, Equiv.symm_symm, Equiv.apply_symm_apply]
  have hCard := congrArg Finset.card hSet
  rw [card_map] at hCard
  refine hCard.trans ?_
  convert hJ (vertices v) using 1
  congr 1
  ext e
  simp only [mem_inter]

private theorem matching_peel_trace_mass {V E : Type*} [Fintype E]
    {ends : E → V × V} {z : Option E → ℚ} {entries : List (Finset E × ℚ)} (trace : MatchingPeelTrace ends z entries) :
    (entries.map Prod.snd).sum = z none := by
  induction trace with
  | done => rfl
  | peel step rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      matchingResidualAtom, matchingResidual, Option.elim_none, mul_one]
    ring

private theorem matching_peel_trace_marginal {V E : Type*} [Fintype E]
    {ends : E → V × V} {z : Option E → ℚ} {entries : List (Finset E × ℚ)} (trace : MatchingPeelTrace ends z entries) (e : E) :
    letI := Classical.decEq E
    (entries.map (fun item => if e ∈ item.1 then item.2 else 0)).sum = z (some e) := by
  classical
  induction trace with
  | done => rfl
  | peel step rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      matchingResidualAtom, matchingResidual, Option.elim_some, matchingIncidence]
    split <;> simp

private theorem matching_peel_trace_label_supported {V E : Type*} [Fintype E]
    {ends : E → V × V} {z : Option E → ℚ} {entries : List (Finset E × ℚ)} (trace : MatchingPeelTrace ends z entries)
    (item : Finset E × ℚ) (hi : item ∈ entries) (e : E) (he : e ∈ item.1) : 0 < z (some e) := by
  classical
  induction trace with
  | done => simp at hi
  | @peel z J t tail step rest ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · have h := ((step.maximal t).mpr le_rfl).nonneg (some (.inl e))
      have hLe : t ≤ z (some e) := by
        simpa [matching_cone_edge_row, matchingResidualAtom, matchingResidual, matchingIncidence, he, smul_eq_mul] using h
      exact step.positive.trans_le hLe
    · have hSmall : (z - t • matchingResidualAtom J) (some e) ≤ z (some e) := by
        change z (some e) - t * (matchingIncidence J e : ℚ) ≤ z (some e)
        apply sub_le_self
        exact mul_nonneg step.positive.le (by unfold matchingIncidence; split <;> norm_num)
      exact (ih hi).trans_le hSmall

end BoundedWeights.ExactLP
