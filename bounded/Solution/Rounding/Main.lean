module

public import Solution.Normalization.RoundingMachine
import Solution.Graph.Connectivity
import Solution.Normalization.Optimum
import Solution.Normalization.Projection
import Solution.Normalization.ReductionEquivalence
import Solution.Relaxation.Benchmarks
import Solution.Relaxation.IntegralPoints
import Solution.Rounding.Decision
import Solution.ThinSets.ScaledRelabeling

/-! Transfer the computed purchase to every valid normalization and to original coordinates. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph

private lemma quotient_feasible {G N : Graph} (R : Reduction G N) (hR : R.valid G) (hf : G.feasible univ) : N.feasible univ := by
  obtain ⟨A,hA,_⟩ := Reduction.feasible_project R hR hf
  exact feasible_mono N (subset_univ _) hA.2

theorem Machine.runs_roundingAgainstNormalizedPoint (G : Graph) (K : ℚ) (hK : 1 ≤ K)
    (hf : G.feasible univ) (hB : G.bounded K) :
    ∃ H, (Machine.normalizedRounding K hK).runs (graphWord G) (setWord H) ∧ G.feasible H ∧
      (∃ N : Graph, ∃ R : Reduction G N, R.valid G ∧ N.normal K) ∧
      ∀ (N : Graph) (R : Reduction G N), R.valid G → N.normal K → ∀ y : Point N,
        N.cutFeasible y → N.thinFeasible K y → (G.price H : ℝ) ≤ (2-sigma K)*(N.z y/R.scale) := by
  obtain ⟨M,S,hS,hM,hfM,H,hRun,hH,hCost⟩ := Machine.runs_normalizedRounding G K hK hf hB
  refine ⟨H,hRun,hH,⟨M,S,hS,hM⟩,?_⟩
  intro N R hR hN y hy ht
  obtain ⟨f,hs⟩ := Reduction.scaledRelabeling_exists R S hR hS K hN hM
  let z := f.point y
  have hz : M.weakLp K ≤ M.z z := weak_lp_le_point M K hK hfM z (f.cutFeasible_map y hy) (f.thinFeasible_map K hK y ht)
  change M.weakLp K ≤ M.z (f.point y) at hz
  rw [f.spend_total_map,hs,Rat.cast_div] at hz
  have hα : 0 ≤ (2 : ℝ)-(sigma K : ℝ) := by linarith [sigma_upper hK]
  have hS₀ : (0 : ℝ) < S.scale := by exact_mod_cast hS.2.2.1
  apply le_of_mul_le_mul_left _ hS₀
  calc
    _ ≤ (2-(sigma K : ℝ))*M.weakLp K := hCost
    _ ≤ (2-(sigma K : ℝ))*((S.scale : ℝ)/R.scale*N.z y) := mul_le_mul_of_nonneg_left hz hα
    _ = _ := by ring

/-- thm:main. The LP value on the quotient is in scaled units. -/
theorem bounded_weights (K : ℚ) (hK : 1 ≤ K) :
    ∃ M : Machine, ∀ G : Graph, 2 ≤ G.n → G.feasible univ → G.bounded K →
      ∃ H, M.runs (graphWord G) (setWord H) ∧ G.feasible H ∧
        (∃ N : Graph, ∃ R : Reduction G N, R.valid G ∧ N.normal K) ∧
        ∀ (N : Graph) (R : Reduction G N), R.valid G → N.normal K →
          (G.price H : ℝ) ≤ (2 - sigma K) * (N.lp K / R.scale) ∧
          N.lp K / R.scale ≤ G.opt := by
  refine ⟨Machine.normalizedRounding K hK,?_⟩
  intro G _ hf hb
  obtain ⟨H,hRun,hFeas,hNorm,hPrice⟩ := Machine.runs_roundingAgainstNormalizedPoint G K hK hf hb
  refine ⟨H,hRun,hFeas,hNorm,?_⟩
  intro N R hR hN
  have hfN := quotient_feasible R hR hf
  have hPos : 0 < (R.scale : ℝ) := by exact_mod_cast hR.2.2.1
  obtain ⟨y,hy,ht,hz⟩ := exists_weak_lp_point N K hK hfN
  have h := hPrice N R hR hN y hy ht
  rw [← hz] at h
  have hFactor : 0 ≤ (2:ℝ)-(sigma K:ℝ) := by linarith [sigma_upper hK]
  refine ⟨h.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (weak_lp_le_lp N K hK hfN) hPos.le) hFactor),?_⟩
  apply (div_le_iff₀ hPos).mpr
  simpa only [Reduction.opt_eq_scaled R hR hf,mul_comm (R.scale : ℝ) G.opt] using lp_le_opt N K hK hfN

/-- rem:orig-coords. The same purchase is bounded by every coupled feasible point. -/
theorem original_coordinates (K : ℚ) (hK : 1 ≤ K) : ∃ M : Machine,
    ∀ (G N : Graph) (R : Reduction G N), 2 ≤ G.n → G.feasible univ → G.bounded K →
      R.valid G → N.normal K →
      let coupled := fun (x : Point G) (y : Point N) =>
        G.allVariableGraph.half x ∧ N.cutFeasible y ∧ N.thinFeasible K y ∧
          N.z y ≤ R.scale * G.spend x univ
      (∀ A, G.feasible A → ∃ y, coupled (G.incidence A) y) ∧
      ∃ H, M.runs (graphWord G) (setWord H) ∧ G.feasible H ∧
        ∀ x y, coupled x y → (G.price H : ℝ) ≤ (2-sigma K)*G.spend x univ := by
  refine ⟨Machine.normalizedRounding K hK,?_⟩
  intro G N R _ hf hb hR hN
  refine ⟨fun A hA => original_incidence_extension G K hK R hR hA,?_⟩
  obtain ⟨H,hRun,hFeas,_,hPrice⟩ := Machine.runs_roundingAgainstNormalizedPoint G K hK hf hb
  refine ⟨H,hRun,hFeas,?_⟩
  intro x y h
  have hPos : 0 < (R.scale : ℝ) := by exact_mod_cast hR.2.2.1
  have hFactor : 0 ≤ (2 : ℝ)-(sigma K : ℝ) := by linarith [sigma_upper hK]
  have hCost : N.z y/R.scale ≤ G.spend x univ := (div_le_iff₀ hPos).mpr (by simpa only [mul_comm] using h.2.2.2)
  exact (hPrice N R hR hN y h.2.1 h.2.2.1).trans (mul_le_mul_of_nonneg_left hCost hFactor)

end BoundedWeights
