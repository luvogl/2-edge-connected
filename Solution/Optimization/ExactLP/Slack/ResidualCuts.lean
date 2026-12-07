module

public import Solution.Optimization.ExactLP.Machines.Reachability
public import Solution.Optimization.ExactLP.Slack.LPCertificate
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Machines.Reachability
import all Solution.Optimization.ExactLP.Slack.LPCertificate

/-! # Extracting minimum cuts from residual reachability -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset
open Function Turing

private def residualPositive {E : Type*} (c f : E → ℚ) (a : E × Bool) : Bool :=
  if a.2 then decide (0 < f a.1) else decide (f a.1 < c a.1)

private theorem residual_positive_iff {E : Type*} (c f : E → ℚ) (a : E × Bool) :
    residualPositive c f a = true ↔ 0 < residualCapacity c f a := by
  rcases a with ⟨e, b⟩
  cases b <;> simp [residualPositive, residualCapacity, sub_pos]

private def residualAdjacent {n : ℕ} {E : Type*} (tail head : E → Fin n)
    (c f : E → ℚ) (arcs : List (E × Bool)) (v w : Fin n) : Bool :=
  decide (v = w) || arcs.any fun a =>
    decide (residualTail tail head a = v) && decide (residualHead tail head a = w) && residualPositive c f a

private theorem residual_adjacency_extends_shore {n : ℕ} {E : Type*} [Fintype E]
    (tail head : E → Fin n) (c f : E → ℚ) (arcs : List (E × Bool))
    (hall : ∀ a, a ∈ arcs) (U : Finset (Fin n)) (v : Fin n) :
    (∃ w, residualAdjacent tail head c f arcs v w = true ∧ w ∈ U) ↔
      v ∈ extendResidualShore (residualTail tail head) (residualHead tail head) (residualCapacity c f) U := by
  simp only [residualAdjacent, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
    residual_positive_iff, extendResidualShore, mem_union, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨w, rfl | ⟨a, _, ⟨ha, hw⟩, hp⟩, hwU⟩
    · exact Or.inl hwU
    · exact Or.inr ⟨a, ⟨hp, hw ▸ hwU⟩, ha⟩
  · rintro (hv | ⟨a, ⟨hp, hwU⟩, ha⟩)
    · exact ⟨v, Or.inl rfl, hv⟩
    · exact ⟨residualHead tail head a, Or.inr ⟨a, hall a, ⟨ha, rfl⟩, hp⟩, hwU⟩

/-- Construct the Boolean adjacency word for a flow computation.
Diagonal entries preserve the current mask during each round. -/
private def residualReachabilityWord {n : ℕ} {E : Type*} (tail head : E → Fin n) (c f : E → ℚ)
    (arcs : List (E × Bool)) (sink : Fin n) : Word :=
  reachabilityWord n (adjacencyRows (residualAdjacent tail head c f arcs)) (vertexMask {sink})

private theorem residual_reachability_word_length {n : ℕ} {E : Type*}
    (tail head : E → Fin n) (c f : E → ℚ) (arcs : List (E × Bool)) (sink : Fin n) :
    (residualReachabilityWord tail head c f arcs sink).length = 2 * n ^ 2 + 4 * n + 2 :=
  adjacency_reachability_word_length _ _

/-- The uniform stack machine finds the least residual sink shore from the
serialized adjacency matrix and singleton sink mask. -/
private theorem residual_reachability_machine_computes {n : ℕ} {E : Type*} [Fintype E]
    (tail head : E → Fin n) (c f : E → ℚ) (arcs : List (E × Bool))
    (hall : ∀ a, a ∈ arcs) (sink : Fin n) :
    reachabilityMachine.computes (residualReachabilityWord tail head c f arcs sink)
      (vertexMask (leastResidualShore tail head c f sink)) := by
  simpa only [residualReachabilityWord, leastResidualShore, Fintype.card_fin] using
    adjacency_reachability_computes (residualAdjacent tail head c f arcs)
      (extendResidualShore (residualTail tail head) (residualHead tail head) (residualCapacity c f))
      (residual_adjacency_extends_shore tail head c f arcs hall) {sink} n

private def slackLPFlowShoreWord (G : Instance) (x : Point G)
    (X : SlackFlowColumn G → ℚ) (z s : Fin G.n) : Word :=
  residualReachabilityWord (slackNetworkTail G s) (slackNetworkHead G z)
    (splitSlackNetworkCapacity G x (fun v => X (.inl (v, false))) (fun v => X (.inl (v, true))) s)
    (fun a => X (.inr ((z, s), a))) (slackResidualArcOrder G) z

private theorem slack_lp_flow_shore_machine_computes (G : Instance) (x : Point G)
    (X : SlackFlowColumn G → ℚ) (z s : Fin G.n) :
    reachabilityMachine.computes (slackLPFlowShoreWord G x X z s) (shoreWord (slackLPFlowShore G x X z s)) :=
  residual_reachability_machine_computes _ _ _ _ _ (slack_residual_arc_order_complete G) z

private theorem slack_lp_flow_shore_word_length (G : Instance) (x : Point G)
    (X : SlackFlowColumn G → ℚ) (z s : Fin G.n) :
    (slackLPFlowShoreWord G x X z s).length = 2 * G.n ^ 2 + 4 * G.n + 2 :=
  residual_reachability_word_length _ _ _ _ _ _

end BoundedWeights.ExactLP
