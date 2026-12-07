module

public import Solution.Rounding.Benchmark
public import Solution.Optimization.BoxSeparationProgress
import Solution.Graph.DegreeAccounting
import Solution.Graph.Connectivity
import Solution.Relaxation.Benchmarks
import Solution.Relaxation.ClosedFeasibleSets
import Mathlib.Tactic.Linarith

/-! A box contained in the clamped feasible region at a slightly larger budget. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

@[expose] def upperClamp (x : Point G) : Point G := fun e => min 1 (x e)

@[expose] def relaxedRegion (K : ℚ) (B : ℝ) (y : Point G) : Prop :=
  (∀ e, 0 ≤ y e) ∧ G.cutFeasible (G.upperClamp y) ∧
    G.thinFeasible K (G.upperClamp y) ∧ G.z y ≤ B

lemma clamp_monotone_from_feasible {K : ℚ} {x y : Point G} (hx : G.cutFeasible x)
    (ht : G.thinFeasible K x) (hy : ∀ e, 0 ≤ y e) (hxy : ∀ e ∈ G.links, x e ≤ y e) :
    G.cutFeasible (G.upperClamp y) ∧ G.thinFeasible K (G.upperClamp y) := by
  have hMono (e : E G) (he : e ∈ G.links) : x e ≤ G.upperClamp y e :=
    le_min (cut_box G hx he).2 (hxy e he)
  refine ⟨(cutFeasible_iff_capacity G _).mpr ⟨?_,?_⟩,?_⟩
  · intro e _
    exact ⟨le_min zero_le_one (hy e),min_le_left _ _⟩
  · intro S hS
    have hOld := ((cutFeasible_iff_capacity G x).mp hx).2 S hS
    exact hOld.trans (add_le_add_right (sum_le_sum fun e he => hMono e ((mem_cut_iff G _ _ _).mp he).1) _)
  · intro T hT r U hU
    have hOld := ht T hT r U hU
    exact hOld.trans (sum_le_sum fun e he =>
      mul_le_mul_of_nonneg_left (hMono e (mem_sdiff.mp he).1) (by exact_mod_cast G.nonneg e))

theorem weak_lp_box (K : ℚ) (hK : 1 ≤ K) (hN : G.normal K) (hf : G.feasible univ)
    {δ B : ℝ} (hδ : 0 ≤ δ) (hB : G.weakLp K + 3*δ*(G.m:ℝ)*K ≤ B) :
    ∃ w : Point G, (∀ e, 0 ≤ w e ∧ w e ≤ 1+2*δ) ∧
      ∀ y : Point G, (∀ e, |y e-w e| ≤ δ) → G.relaxedRegion K B y := by
  obtain ⟨x,hx,ht,hz⟩ := exists_weak_lp_point G K hK hf
  let x₀ := G.zeroFreeCoordinates x
  have hx₀ := zeroFreeCoordinates_cutFeasible G hx
  have ht₀ := zeroFreeCoordinates_thinFeasible G ht
  have hz₀ : G.z x₀ = G.weakLp K := by
    exact (spend_zeroFreeCoordinates G x Subset.rfl).trans hz.symm
  have hBounds₀ := zeroFreeCoordinates_box G hx
  have hbox (e : E G) : 0 ≤ x₀ e ∧ x₀ e ≤ 1 := ⟨hBounds₀.1 e,hBounds₀.2 e⟩
  let w : Point G := fun e => x₀ e+2*δ
  refine ⟨w,fun e => ⟨by have := (hbox e).1; dsimp [w]; linarith,add_le_add_left (hbox e).2 _⟩,?_⟩
  intro y hy
  have hBounds (e : E G) : x₀ e ≤ y e ∧ y e ≤ x₀ e+3*δ := by
    have ht := abs_le.mp (hy e)
    dsimp [w] at ht
    exact ⟨by linarith only [ht.1,hδ],by linarith only [ht.2]⟩
  have hNonneg (e : E G) : 0 ≤ y e := (hbox e).1.trans (hBounds e).1
  have hc := G.clamp_monotone_from_feasible hx₀ ht₀ hNonneg (fun e _ => (hBounds e).1)
  refine ⟨hNonneg,hc.1,hc.2,?_⟩
  have hSpend : G.z y ≤ G.z x₀ + 3*δ*(G.m:ℝ)*K := by
    have hPrice (e : E G) (he : e ∈ G.links) : (G.c e : ℝ) ≤ (K : ℝ) := by exact_mod_cast (hN.2.2.2 e he).2
    have hδ' : 0 ≤ 3*δ := by positivity
    have hP : (∑ e ∈ G.links, (3*δ)*(G.c e : ℝ)) ≤ 3*δ*(G.m:ℝ)*K := by
      calc
        _ ≤ ∑ _ ∈ G.links, (3*δ)*(K:ℝ) := sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hPrice e he) hδ'
        _ = (G.links.card : ℝ)*((3*δ)*K) := by simp
        _ ≤ (G.m:ℝ)*((3*δ)*K) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hδ' (by exact_mod_cast zero_le_one.trans hK))
          have hc : G.links.card ≤ G.m := by simpa using card_le_univ G.links
          exact_mod_cast hc
        _ = _ := by ring
    have hS (e : E G) : (G.c e : ℝ)*y e ≤ (G.c e : ℝ)*x₀ e + 3*δ*(G.c e : ℝ) := by
      have hce : 0 ≤ (G.c e : ℝ) := by exact_mod_cast G.nonneg e
      have hb := mul_le_mul_of_nonneg_left (hBounds e).2 hce
      linarith only [hb]
    unfold z spend
    exact (sum_le_sum fun e _ => hS e).trans (by rw [sum_add_distrib]; exact add_le_add_right hP _)
  exact hSpend.trans (hz₀ ▸ hB)

end BoundedWeights.Graph

namespace BoundedWeights

@[expose] def clampNormal {n : ℕ} (x c : Fin n → ℝ) (i : Fin n) : ℝ :=
  if x i ≤ 1 then c i else 0

theorem clamp_row_separates {n : ℕ} {x y c : Fin n → ℝ} {rhs : ℝ}
    (hc : ∀ i, 0 ≤ c i) (hx : (∑ i, c i * min 1 (x i)) < rhs)
    (hy : rhs ≤ ∑ i, c i * min 1 (y i)) :
    (∑ i, clampNormal x c i * x i) < ∑ i, clampNormal x c i * y i := by
  have h (i : Fin n) :
      c i * min 1 (y i) - c i * min 1 (x i) ≤ clampNormal x c i * y i - clampNormal x c i * x i := by
    by_cases hs : x i ≤ 1
    · simp only [clampNormal,hs,ite_true,min_eq_right hs]
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (hc i)) _
    · simp only [clampNormal,hs,ite_false,zero_mul,sub_self,min_eq_left (le_of_not_ge hs)]
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (min_le_left _ _) (hc i))
  have hh := sum_le_sum (s := (univ : Finset (Fin n))) fun i _ => h i
  simp only [sum_sub_distrib] at hh
  linarith only [hx,hy,hh]

end BoundedWeights
