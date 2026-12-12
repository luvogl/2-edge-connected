module

public import Solution.Surplus.JoinRelaxation
public import Solution.Surplus.JoinCutEncoding
public import Solution.Optimization.BoxSeparationProgress
import Solution.Graph.Connectivity
import Mathlib.Tactic.FieldSimp

/-! A polynomial search radius suffices to decide an integral join budget. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Graph

@[expose] def joinScale (m : ℕ) : ℕ := 4*(m+1)
@[expose] def joinCap (m : ℕ) : ℕ := joinScale m*(m+1)
@[expose] def joinRadius (m : ℕ) : ℚ := 1/(24*(joinCap m : ℚ)*((m+1 : ℕ) : ℚ))
@[expose] def joinStep (m : ℕ) : ℚ := joinRadius m / joinCap m
@[expose] def joinTicks (m : ℕ) : ℕ := 2304*((m+1)^3)*(joinCap m)^3

lemma joinCap_pos (m : ℕ) : 0 < joinCap m := by unfold joinCap joinScale; positivity

lemma joinRadius_real (m : ℕ) : (joinRadius m : ℝ) = 1/(24*(joinCap m : ℝ)*(m+1)) := by
  unfold joinRadius
  push_cast
  rfl
lemma joinRadius_pos (m : ℕ) : 0 < (joinRadius m : ℝ) := by
  have h := joinCap_pos m
  rw [joinRadius_real]
  positivity

lemma joinRadius_mass (m : ℕ) : 3*(joinRadius m : ℝ)*(joinCap m : ℝ)*(m+1) = 1/8 := by
  have h : (0 : ℝ) < joinCap m := by exact_mod_cast joinCap_pos m
  have hm : (0 : ℝ) < m+1 := by positivity
  rw [joinRadius_real]
  field_simp
  ring

lemma joinRadius_small (m : ℕ) : (joinRadius m : ℝ) ≤ 1/24 := by
  have h : (1 : ℝ) ≤ joinCap m := by exact_mod_cast Nat.one_le_of_lt (joinCap_pos m)
  have hm : (1 : ℝ) ≤ m+1 := le_add_of_nonneg_left (Nat.cast_nonneg m)
  rw [joinRadius_real]
  have hp : (0 : ℝ) < 24*(joinCap m : ℝ)*(m+1) := by positivity
  rw [div_le_div_iff₀ hp (by norm_num : (0 : ℝ) < 24)]
  nlinarith only [h,hm,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hm)]

lemma joinTicks_progress (m : ℕ) :
    (joinTicks m : ℝ)*((joinRadius m : ℝ)^2/joinCap m) = 4*(m+1) := by
  have h : (0 : ℝ) < joinCap m := by exact_mod_cast joinCap_pos m
  have hm : (0 : ℝ) < m+1 := by positivity
  rw [joinRadius_real]
  unfold joinTicks
  push_cast
  field_simp
  ring

structure JoinBudget where
  graph : JoinGraph
  enabled : Edges graph.G
  terminals : Shore graph.G
  cost : E graph.G → ℕ
  prices : ∀ e, graph.G.c e = cost e
  positive : ∀ e, 0 < cost e
  bounded : ∀ e, cost e ≤ joinCap graph.G.m
  budget : ℕ

namespace JoinBudget

abbrev G (a : JoinBudget) := a.graph.G

@[expose] def threshold (a : JoinBudget) : ℚ := a.budget + 1/2

@[expose] def region (a : JoinBudget) (x : Point a.G) : Prop :=
  a.G.joinRelaxation a.enabled a.terminals x ∧ a.G.spend x a.enabled ≤ a.threshold

@[expose] def existsJoin (a : JoinBudget) : Prop :=
  ∃ J ⊆ a.enabled, a.G.odd J = a.terminals ∧ a.G.joinWeight a.cost J ≤ a.budget

theorem existsJoin_of_region (a : JoinBudget) (x : Point a.G) (hx : a.region x) : a.existsJoin := by
  obtain ⟨J,hJ,hCost⟩ := integral_join_le_relaxation a.G a.cost hx.1
  have hSp := hx.2
  simp only [Graph.spend,a.prices,Rat.cast_natCast,threshold,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] at hSp
  have hlt : (a.G.joinWeight a.cost J : ℝ) < ((a.budget+1 : ℕ) : ℝ) := by
    push_cast
    linarith only [hCost,hSp]
  exact ⟨J,hJ.1,hJ.2.1,Nat.lt_succ_iff.mp (by exact_mod_cast hlt)⟩

theorem region_box_of_existsJoin (a : JoinBudget) (h : a.existsJoin) :
    ∃ w : Point a.G, (∀ e, 0 ≤ w e ∧ w e ≤ 2) ∧
      ∀ y : Point a.G, (∀ e, |y e-w e| ≤ (joinRadius a.G.m : ℝ)) → a.region y := by
  classical
  obtain ⟨J,hJ,hT,hBudget⟩ := h
  let δ : ℝ := joinRadius a.G.m
  let w (e : E a.G) := (if e ∈ J then 1 else 0)+2*δ
  have hδ : 0 < δ := joinRadius_pos _
  have hd : δ ≤ 1/24 := joinRadius_small _
  have hI (e : E a.G) : (0 : ℝ) ≤ (if e ∈ J then 1 else 0 : ℝ) ∧ (if e ∈ J then 1 else 0 : ℝ) ≤ 1 := by
    split <;> norm_num
  refine ⟨w,fun e => by dsimp [w]; constructor <;> linarith [(hI e).1,(hI e).2],?_⟩
  intro y hy
  have hLow (e : E a.G) : (if e ∈ J then 1 else 0 : ℝ) + δ ≤ y e := by
    have h := (abs_le.mp (hy e)).1
    dsimp only [w] at h
    linarith
  have hHigh (e : E a.G) : y e ≤ (if e ∈ J then 1 else 0 : ℝ) + 3*δ := by
    have h := (abs_le.mp (hy e)).2
    dsimp only [w] at h
    linarith
  have hNonneg (e : E a.G) : 0 ≤ y e := by linarith [hLow e,(hI e).1]
  refine ⟨⟨hNonneg,?_⟩,?_⟩
  · intro S hS
    have hOdd := (cut_odd_iff a.G J S).mpr (by simpa only [hT,inter_comm] using hS)
    obtain ⟨e,he⟩ := card_pos.mp hOdd.pos
    have he' := (mem_cut_iff a.G J S e).mp he
    have heA := cut_mono a.G hJ S he
    have hOne := hLow e
    rw [ite_eq_left he'.1] at hOne
    exact (by linarith : (1 : ℝ) ≤ y e).trans
      (single_le_sum (f := y) (fun i _ => hNonneg i) heA)
  · have hUpper := sum_le_sum (s := a.enabled) fun e _ =>
      mul_le_mul_of_nonneg_left (hHigh e) (show (0 : ℝ) ≤ a.G.c e by exact_mod_cast a.G.nonneg e)
    simp only [mul_add,sum_add_distrib] at hUpper
    have hFirst : (∑ e ∈ a.enabled, (a.G.c e : ℝ)*(if e ∈ J then 1 else 0)) = a.G.joinWeight a.cost J := by
      simp only [mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hJ,
        joinWeight,Nat.cast_sum,a.prices,Rat.cast_natCast]
    have hSecond : (∑ e ∈ a.enabled, (a.G.c e : ℝ)*(3*δ)) ≤ ((a.G.m : ℝ)+1)*((joinCap a.G.m : ℝ)*(3*δ)) := by
      calc
        _ ≤ ∑ _ ∈ a.enabled, (joinCap a.G.m : ℝ)*(3*δ) := sum_le_sum fun e _ => by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [a.prices,Rat.cast_natCast]
          exact_mod_cast a.bounded e
        _ = (a.enabled.card : ℝ)*((joinCap a.G.m : ℝ)*(3*δ)) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by
          have h := card_le_univ a.enabled
          simp only [Fintype.card_fin] at h
          exact (show (a.enabled.card : ℝ) ≤ a.G.m by exact_mod_cast h).trans (by linarith)) (by positivity)
    have hδeq : ((a.G.m : ℝ)+1)*((joinCap a.G.m : ℝ)*(3*δ)) = 1/8 := by
      rw [show ((a.G.m : ℝ)+1)*((joinCap a.G.m : ℝ)*(3*δ)) =
        3*(joinRadius a.G.m : ℝ)*(joinCap a.G.m : ℝ)*(a.G.m+1) by ring]
      exact joinRadius_mass a.G.m
    rw [hFirst] at hUpper
    rw [hδeq] at hSecond
    have hb : (a.G.joinWeight a.cost J : ℝ) ≤ a.budget := by exact_mod_cast hBudget
    unfold Graph.spend threshold
    push_cast
    linarith only [hUpper,hSecond,hb]

end JoinBudget
end BoundedWeights
