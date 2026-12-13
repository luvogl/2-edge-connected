module

public import Model
import Solution.Normalization.CanonicalReduction
import Solution.Normalization.LiftMachine
import Solution.Normalization.OutputEncoding
import Solution.Normalization.SpanningTree

/-! The two normalization machines produce and lift a robust free-block quotient. -/

public section
noncomputable section
set_option autoImplicit false
open Finset

namespace WeightedECSS
open Graph

/-- Contract robust free components, discard loops, and preserve the
integral, ordinary cut, and spanning-tree benchmarks. -/
theorem normalization :
    ∃ normalize lift : Machine, ∀ G : Graph, 1 ≤ G.n → G.feasible univ →
      ∃ N : Graph, ∃ R : Reduction G N, normalize.runs (graphWord G) (R.word G) ∧
        R.valid G ∧ N.normal ∧ N.feasible univ ∧ N.opt = G.opt ∧ N.z₀ = G.z₀ ∧
        N.mst N.c = G.mst G.c ∧ ∀ A, N.feasible A →
          let H := R.liftEdges G A
          lift.runs (graphWord G ++ R.word G ++ setWord A) (setWord H) ∧
          G.integral H ∧ G.price H = N.price A := by
  refine ⟨Machine.normalizeGraph,Machine.liftReduction,?_⟩
  intro G hn hf
  let N := G.canonicalGraph
  let R := G.canonicalReduction
  have hr : R.valid G := G.canonicalReduction_valid
  refine ⟨N,R,Machine.runs_normalizeGraph G,hr,G.canonicalGraph_normal,R.feasible_univ hr hf,
    R.opt_eq hr hf,R.z₀_eq hr hf,R.mst_eq hr hn hf,?_⟩
  intro A hA
  exact ⟨Machine.runs_liftReduction G N R A,R.integral_lift hr hA,R.price_lift hr A⟩

end WeightedECSS
