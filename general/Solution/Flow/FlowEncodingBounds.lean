module

public import Solution.Flow.AugmentingFlow
public import Solution.Machines.BinaryCanonical
import all Solution.Flow.ResidualSearch
import all Solution.Flow.AugmentingFlow
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.NormNum.Basic

/-! A common denominator bounds the encoded length of every intermediate rational flow.

Adapted from `forest-augmentation/Solution/Flow/Residual.lean and Solution/WordEncoding.lean` at revision `ff10561`.
-/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS.Flow

open Finset

@[expose] def integralAtScale (D : ℕ) (q : ℚ) : Prop :=
  ∃ z : ℤ, (z : ℚ) = (D : ℚ) * q

private theorem integral_at_scale_of_den_dvd (D : ℕ) (q : ℚ) (hD : q.den ∣ D) :
    integralAtScale D q := by
  obtain ⟨k, hk⟩ := hD
  refine ⟨(k : ℤ) * q.num, ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, hk, Nat.cast_mul, mul_comm (q.den : ℚ),
    mul_assoc, mul_comm (q.den : ℚ), Rat.mul_den_eq_num]

theorem nat_word_length (n : ℕ) : (natWord n).length = 2 * n.size + 1 := by
  simp [natWord, binary_digits_length]
  omega

theorem rat_word_length (q : ℚ) :
    (ratWord q).length = 2 * q.num.natAbs.size + 2 * q.den.size + 3 := by
  simp [ratWord, nat_word_length]
  omega

theorem reduced_fraction_size (p : ℚ) (z : ℤ) (d : ℕ) (hd : 0 < d)
    (h : p = (z : ℚ) / d) : p.den ≤ d ∧ p.num.natAbs ≤ z.natAbs := by
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have heq : Rat.divInt z (d : ℤ) = p := by rw [Rat.divInt_eq_div, Int.cast_natCast, h]
  have hfactor : ∃ k : ℤ, k ≠ 0 ∧ z = p.num * k ∧ (d : ℤ) = p.den * k := by
    cases p with
    | div a b hb hc => exact Rat.divInt_num_den hd' heq
  obtain ⟨k, hk, hn, hd⟩ := hfactor
  have hk' : 1 ≤ k.natAbs := by omega
  constructor
  · have he := congrArg Int.natAbs hd
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at he
    rw [he]
    exact Nat.le_mul_of_pos_right _ (by omega)
  · rw [hn, Int.natAbs_mul]
    exact Nat.le_mul_of_pos_right _ (by omega)

theorem integral_at_scale_zero (D : ℕ) : integralAtScale D 0 :=
  ⟨0, by simp⟩

theorem integral_at_scale_add {D : ℕ} {a b : ℚ}
    (ha : integralAtScale D a) (hb : integralAtScale D b) : integralAtScale D (a + b) := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  exact ⟨u + v, by rw [Int.cast_add, hu, hv, mul_add]⟩

theorem integral_at_scale_sub {D : ℕ} {a b : ℚ}
    (ha : integralAtScale D a) (hb : integralAtScale D b) : integralAtScale D (a - b) := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  exact ⟨u - v, by rw [Int.cast_sub, hu, hv, mul_sub]⟩

private theorem residual_capacity_integral_at_scale {E : Type*}
    (D : ℕ) (c f : E → ℚ) (hc : ∀ e, integralAtScale D (c e))
    (hf : ∀ e, integralAtScale D (f e)) (a : E × Bool) :
    integralAtScale D (residualCapacity c f a) := by
  rcases a with ⟨e, b⟩
  cases b
  · exact integral_at_scale_sub (hc e) (hf e)
  · exact hf e

/-- Augmentations do not introduce denominators beyond a common scale for
the original capacities. The bottleneck is itself a residual capacity. -/
private theorem residual_augmentation_preserves_scale {E : Type*} [DecidableEq E]
    (D : ℕ) (c f g : E → ℚ) (hc : ∀ e, integralAtScale D (c e))
    (hf : ∀ e, integralAtScale D (f e)) (P : List (E × Bool)) (d : ℚ)
    (hcrit : ∃ a ∈ P, residualCapacity c f a = d)
    (hupdate : ∀ a, residualCapacity c g a =
      if a ∈ P then residualCapacity c f a - d
      else if reverseResidualArc a ∈ P then residualCapacity c f a + d
      else residualCapacity c f a) :
    ∀ e, integralAtScale D (g e) := by
  obtain ⟨a, _, ha⟩ := hcrit
  have hold := residual_capacity_integral_at_scale D c f hc hf
  have hd : integralAtScale D d := ha ▸ hold a
  intro e
  change integralAtScale D (residualCapacity c g (e, true))
  rw [hupdate]
  split
  · exact integral_at_scale_sub (hold _) hd
  · split
    · exact integral_at_scale_add (hold _) hd
    · exact hold _

private theorem run_residual_flows_preserves_scale {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (c : E → ℚ) (arcs : List (E × Bool)) (hall : ∀ a, a ∈ arcs)
    (source sink : V) (hne : source ≠ sink) (fuel D : ℕ)
    (hc : ∀ e, integralAtScale D (c e)) (f : E → ℚ)
    (hf : FeasibleArcFlow tail head c f source sink)
    (hGrid : ∀ e, integralAtScale D (f e)) :
    let g := runResidualFlows tail head c arcs source sink fuel f
    FeasibleArcFlow tail head c g source sink ∧ ∀ e, integralAtScale D (g e) := by
  induction fuel generalizing f with
  | zero => exact ⟨hf, hGrid⟩
  | succ fuel ih =>
    by_cases h : source ∈ leastResidualShore tail head c f sink
    · obtain ⟨P, d, g, hstep, _, _, _, ⟨a, ha, hcrit, _⟩, _, hupdate, hg, _⟩ :=
        residual_flow_step_augments tail head c f arcs hall source sink hne hf h
      simp only [runResidualFlows, hstep]
      exact ih g hg (residual_augmentation_preserves_scale D c f g hc hGrid P d ⟨a, ha, hcrit⟩ hupdate)
    · have hstep : residualFlowStep tail head c f arcs source sink = none := by
        rw [residualFlowStep, ite_eq_right h]
      simp only [runResidualFlows, hstep]
      exact ⟨hf, hGrid⟩

@[expose] def capacityScale {E : Type*} [Fintype E] (c : E → ℚ) : ℕ := ∏ e, (c e).den

theorem capacity_integral_at_scale {E : Type*} [Fintype E] (c : E → ℚ) (e : E) :
    integralAtScale (capacityScale c) (c e) :=
  integral_at_scale_of_den_dvd _ _ (dvd_prod_of_mem (fun e => (c e).den) (mem_univ e))

private theorem word_length_on_capacity_scale {E : Type*} [Fintype E] (c : E → ℚ) (e : E) (q : ℚ)
    (hq : 0 ≤ q) (hle : q ≤ c e) (hGrid : integralAtScale (capacityScale c) q) :
    (ratWord q).length ≤ 6 * (∑ e, (ratWord (c e)).length) + 7 := by
  let D := capacityScale c
  let b := ∑ e, (c e).den.size
  let bits := ∑ e, (ratWord (c e)).length
  have hD : 0 < D := prod_pos (fun e _ => (c e).pos)
  have hDCast : (0 : ℚ) < D := Nat.cast_pos.mpr hD
  have hpow : D ≤ 2 ^ b := by
    change (∏ e, (c e).den) ≤ 2 ^ ∑ e, (c e).den.size
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod fun e _ => (Nat.lt_size_self _).le
  obtain ⟨z, hz⟩ := hGrid
  have hq' : q = (z : ℚ) / D := (eq_div_iff hDCast.ne').mpr (by rw [hz, mul_comm])
  obtain ⟨hden, hnum⟩ := reduced_fraction_size q z D hD hq'
  have hpos : 0 ≤ c e := hq.trans hle
  have hn : 0 ≤ (c e).num := Rat.num_nonneg.mpr hpos
  have hcap : c e ≤ ((c e).num.natAbs : ℚ) := by
    calc
      c e = ((c e).num : ℚ) / (c e).den := (Rat.num_div_den _).symm
      _ ≤ ((c e).num : ℚ) := div_le_self (by exact_mod_cast hn) (by exact_mod_cast (c e).pos)
      _ = _ := by
        simpa only [Int.cast_natCast] using congrArg (fun q : ℤ => (q : ℚ)) (Int.natAbs_of_nonneg hn).symm
  have hzpos : 0 ≤ z := by
    have h : (0 : ℚ) ≤ z := hz.symm ▸ mul_nonneg hDCast.le hq
    exact_mod_cast h
  have hmag : z.natAbs ≤ D * (c e).num.natAbs := by
    have h : (z : ℚ) ≤ (D : ℚ) * ((c e).num.natAbs : ℚ) := by
      rw [hz]
      exact mul_le_mul_of_nonneg_left (hle.trans hcap) hDCast.le
    have h' : z ≤ ((D * (c e).num.natAbs : ℕ) : ℤ) := by
      apply (Int.cast_le (R := ℚ)).mp
      simpa only [Int.cast_natCast, Int.cast_mul, Nat.cast_mul] using h
    omega
  have hdenSize := Nat.size_le_size (hden.trans hpow)
  rw [Nat.size_pow] at hdenSize
  have hnPow : q.num.natAbs ≤ 2 ^ (b + (c e).num.natAbs.size) := by
    rw [pow_add]
    exact (hnum.trans hmag).trans (Nat.mul_le_mul hpow (Nat.lt_size_self _).le)
  have hnumSize := Nat.size_le_size hnPow
  rw [Nat.size_pow] at hnumSize
  have hbitsDen : b ≤ bits :=
    sum_le_sum (fun i _ => by rw [rat_word_length]; omega)
  have hbitsNum : (c e).num.natAbs.size ≤ bits := by
    have hWord : (ratWord (c e)).length ≤ bits :=
      single_le_sum (f := fun i : E => (ratWord (c i)).length) (fun _ _ => Nat.zero_le _) (mem_univ e)
    rw [rat_word_length] at hWord
    omega
  rw [rat_word_length]
  change _ ≤ 6 * bits + 7
  omega

/-- The flow and every residual capacity stay within a linear bit bound
in the capacity words, at every prefix of the bounded loop. -/
theorem residual_flow_prefix_word_bound {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (tail head : E → V) (c : E → ℚ) (hc : ∀ e, 0 ≤ c e)
    (arcs : List (E × Bool)) (hall : ∀ a, a ∈ arcs) (source sink : V) (hne : source ≠ sink)
    (fuel : ℕ) :
    let f := runResidualFlows tail head c arcs source sink fuel (fun _ => 0)
    let bound := 6 * (∑ e, (ratWord (c e)).length) + 7
    (∀ e, (ratWord (f e)).length ≤ bound) ∧
      ∀ a, (ratWord (residualCapacity c f a)).length ≤ bound := by
  intro f bound
  have hzero : FeasibleArcFlow tail head c (fun _ => 0) source sink :=
    ⟨fun e => ⟨le_rfl, hc e⟩, fun v _ _ => by simp [flowDivergence]⟩
  obtain ⟨hf, hGrid⟩ := run_residual_flows_preserves_scale tail head c arcs hall source sink hne fuel
    (capacityScale c) (capacity_integral_at_scale c) (fun _ => 0) hzero (fun _ => integral_at_scale_zero _)
  refine ⟨fun e => word_length_on_capacity_scale c e _ (hf.1 e).1 (hf.1 e).2 (hGrid e), fun a => ?_⟩
  have hnon := residual_capacity_nonneg tail head c f source sink hf a
  have hle : residualCapacity c f a ≤ c a.1 := by
    obtain ⟨e, b⟩ := a
    cases b
    · exact sub_le_self _ (hf.1 e).1
    · exact (hf.1 e).2
  exact word_length_on_capacity_scale c a.1 _ hnon hle
    (residual_capacity_integral_at_scale _ c f (capacity_integral_at_scale c) hGrid a)

end WeightedECSS.Flow
