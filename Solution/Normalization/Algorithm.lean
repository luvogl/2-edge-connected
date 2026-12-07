module

public import Model
import Solution.Normalization.Cuts
import Solution.Normalization.LiftMachine
import Solution.Normalization.Optimum
import Solution.Normalization.OutputEncoding

/-! The normalization and lift machines preserve feasibility and the scaled optimum. -/

public section
set_option autoImplicit false
open Finset

namespace BoundedWeights

open Graph

/-- Compute the quotient and retain a map for lifting every feasible purchase. -/
theorem normalization :
    ∃ normalize lift : Machine, ∀ (K : ℚ) (G : Graph), 1 ≤ K → 2 ≤ G.n →
      G.feasible univ → G.bounded K → ∃ N : Graph, ∃ R : Reduction G N,
        normalize.runs (graphWord G) (R.word G) ∧ R.valid G ∧ N.normal K ∧
        N.opt = R.scale * G.opt ∧ ∀ A, N.purchase A →
          let H := R.liftEdges G A
          lift.runs (graphWord G ++ R.word G ++ setWord A) (setWord H) ∧
          G.feasible H ∧ R.scale * G.price H ≤ N.price A := by
  refine ⟨Machine.normalizeGraph,Machine.liftReduction,?_⟩
  intro K G _ _ hfeas hbound
  let N := G.canonicalGraph
  let R := G.canonicalReduction
  have hr := G.canonicalReduction_valid
  refine ⟨N,R,Machine.runs_normalizeGraph G,hr,G.canonicalGraph_normal K hbound,R.opt_eq_scaled hr hfeas,?_⟩
  intro A hA
  exact ⟨Machine.runs_liftReduction G N R A,R.feasible_lift hr hA,(R.price_lift hr A).le⟩

end BoundedWeights
