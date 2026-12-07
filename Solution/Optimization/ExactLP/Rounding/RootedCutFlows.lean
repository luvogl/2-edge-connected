module

public import Solution.Optimization.ExactLP.Flow.Residual
import all Solution.Optimization.ExactLP.Flow.DirectedCuts
import all Solution.Optimization.ExactLP.Flow.Residual
import Solution.Optimization.ExactLP.Imports

/-! # Rooted cut constraints via flows

One directed flow per terminal certifies all cuts separating that terminal
from the root. The flow copies share the same capacity variables.
-/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private def RootedCutFeasible {n m : ℕ} (tail head : Fin m → Fin n) (root : Fin n)
    (demand : ℤ) (enabled : Fin m → Bool) (p : Fin m → ℚ) : Prop :=
  (∀ a, 0 ≤ p a ∧ p a ≤ if enabled a then 1 else 0) ∧
    ∀ U : Finset (Fin n), U.Nonempty → root ∉ U → (demand : ℚ) ≤ directedCutValue tail head p U

private def RootedFlowFeasible {n m : ℕ} (tail head : Fin m → Fin n) (root : Fin n)
    (demand : ℤ) (enabled : Fin m → Bool) (p : Fin m → ℚ) (f : Fin n → Fin m → ℚ) : Prop :=
  (∀ a, 0 ≤ p a ∧ p a ≤ if enabled a then 1 else 0) ∧
    (∀ t a, 0 ≤ f t a ∧ f t a ≤ p a) ∧
    (∀ t v, t ≠ root → v ≠ root → v ≠ t → flowDivergence tail head (f t) v = 0) ∧
    ∀ t, t ≠ root → (demand : ℚ) ≤ flowDivergence tail head (f t) root

private theorem rooted_flow_feasible_projection {n m : ℕ} (tail head : Fin m → Fin n) (root : Fin n)
    (demand : ℤ) (enabled : Fin m → Bool) (p : Fin m → ℚ) :
    RootedCutFeasible tail head root demand enabled p ↔
      ∃ f, RootedFlowFeasible tail head root demand enabled p f := by
  constructor
  · intro hp
    let arcs := (List.finRange m).flatMap fun a => [(a, false), (a, true)]
    have hArcs (a : Fin m × Bool) : a ∈ arcs := by
      rcases a with ⟨a, b⟩
      cases b <;>
        exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a, by simp⟩
    let f (t : Fin n) := if t = root then fun _ => 0 else shortestAugmentingFlow tail head p arcs root t
    have hFlow (t : Fin n) (ht : t ≠ root) :
        FeasibleArcFlow tail head p (f t) root t ∧
          (demand : ℚ) ≤ flowDivergence tail head (f t) root := by
      obtain ⟨hFlow, hSource⟩ := shortest_augmenting_flow_saturated tail head p (fun a => (hp.1 a).1)
        arcs hArcs root t (Ne.symm ht)
      have hFlow' : FeasibleArcFlow tail head p (f t) root t := by simpa only [f, ht, ite_false] using hFlow
      have hSource' : root ∉ leastResidualShore tail head p (f t) t := by simpa only [f, ht, ite_false] using hSource
      obtain ⟨htU, hrU, hCut, _⟩ := least_residual_shore_cut_certificate tail head p (f t) root t hFlow' hSource'
      refine ⟨hFlow', ?_⟩
      rw [← hCut]
      exact hp.2 _ ⟨t, htU⟩ hrU
    refine ⟨f, hp.1, ?_, fun t v ht hv ht' => (hFlow t ht).1.2 v hv ht', fun t ht => (hFlow t ht).2⟩
    intro t a
    by_cases ht : t = root
    · simpa only [f, ht, ite_true] using And.intro (le_refl (0 : ℚ)) ((hp.1 a).1)
    · exact (hFlow t ht).1.1 a
  · rintro ⟨f, hBox, hCap, hBalance, hValue⟩
    refine ⟨hBox, fun U hU hr => ?_⟩
    obtain ⟨t, ht⟩ := hU
    have hne : t ≠ root := fun h => hr (h ▸ ht)
    exact (hValue t hne).trans (flow_value_le_cut tail head p (f t) root t
      ⟨hCap t, fun v => hBalance t v hne⟩ U ht hr)

end BoundedWeights.ExactLP
