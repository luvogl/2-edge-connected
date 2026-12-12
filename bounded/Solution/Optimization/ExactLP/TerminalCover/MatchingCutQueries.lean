module

public import Solution.Optimization.ExactLP.Separation.ContractedOrdinaryCutMinimum
public import Solution.Optimization.ExactLP.TerminalCover.PerfectMatching
import all Solution.Optimization.ExactLP.Foundation
import all Solution.Optimization.ExactLP.Separation.ContractedOrdinaryCutLPEncoding
import all Solution.Optimization.ExactLP.Separation.ContractedOrdinaryCutMinimum
import all Solution.Optimization.ExactLP.Separation.OddCuts
import all Solution.Optimization.ExactLP.Separation.OrdinaryCutRelaxation
import all Solution.Optimization.ExactLP.Slack.Duality
import all Solution.Optimization.ExactLP.TerminalCover.PerfectMatching
import Solution.Optimization.ExactLP.Imports

/-! # Weighted minimum-cut queries for the perfect-matching polytope -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private abbrev matchingCutInstance {n m : ℕ} (hn : 2 ≤ n) (ends : Fin m → Fin n × Fin n)
    (hEnds : ∀ e, (ends e).1 ≠ (ends e).2) : Instance where
  n := n
  f := 0
  m := m
  two_vertices := hn
  free := Fin.elim0
  link := ends
  link_loopless := hEnds
  forest := fun e => e.elim0

private noncomputable def matchingCutMass {V E : Type*} [Fintype E]
    (ends : E → V × V) (x : E → ℚ) (U : Finset V) : ℚ :=
  ∑ e ∈ matchingCut ends U, x e

private theorem matching_cut_cost_symmetric {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → V × V) (x : E → ℚ) : cutCostSymmetric (matchingCutMass ends x) := by
  intro U
  simp only [matchingCutMass, cutComplement, matchingCut_compl]

private theorem matching_cut_cost_submodular {V E : Type*} [Fintype E] [DecidableEq V]
    (ends : E → V × V) (x : E → ℚ) (hx : ∀ e, 0 ≤ x e) : cutCostSubmodular (matchingCutMass ends x) := by
  classical
  have hForm (U : Finset V) :
      matchingCutMass ends x U = ∑ e, if ((ends e).1 ∈ U) ≠ ((ends e).2 ∈ U) then x e else 0 := by
    rw [← sum_filter]
    have hFilter : univ.filter (fun e => ((ends e).1 ∈ U) ≠ ((ends e).2 ∈ U)) = matchingCut ends U := by
      ext e
      simp only [matchingCut, mem_filter, mem_univ, true_and]
      by_cases hp : (ends e).1 ∈ U <;> by_cases hq : (ends e).2 ∈ U <;> simp [separatesEndpoints, hp, hq]
    rw [hFilter, matchingCutMass]
  intro U W
  simp only [hForm]
  exact sum_finset_cut_submodular (fun e => (ends e).1) (fun e => (ends e).2) x hx U W

private theorem matching_cut_instance_value {n m : ℕ} (hn : 2 ≤ n) (ends : Fin m → Fin n × Fin n)
    (hEnds : ∀ e, (ends e).1 ≠ (ends e).2) (x : Fin m → ℚ) (U : Finset (Fin n)) :
    ordinaryCutValue (matchingCutInstance hn ends hEnds) x U = matchingCutMass ends x U := by
  let G := matchingCutInstance hn ends hEnds
  have hFree : G.cutFree U = ∅ := by
    ext e
    exact e.elim0
  change (G.cutFree U).card + G.mass x (G.cutLinks U) = matchingCutMass ends x U
  rw [hFree, card_empty, Nat.cast_zero, zero_add]
  rfl

private theorem matching_contracted_cut_query_computes {n m : ℕ} (hn : 2 ≤ n) (ends : Fin m → Fin n × Fin n)
    (hEnds : ∀ e, (ends e).1 ≠ (ends e).2) (x : Fin m → ℚ) (hx : ∀ e, 0 ≤ x e)
    (s t : Fin n) (hne : s ≠ t) (blocks : List (Finset (Fin n))) (hSource : ∀ B ∈ blocks, s ∉ B) :
    let G := matchingCutInstance hn ends hEnds
    ∃ U : Finset (Fin n), MinimumPairCut blocks (matchingCutMass ends x) s t U ∧
      ordinaryContractedPairMinimumMachine.computes (ordinaryContractedCutRequestWord G x s t blocks)
        (slackContextWord (ratWord (matchingCutMass ends x U)) (shoreWord (G := G) U)) := by
  dsimp only
  obtain ⟨U, hMin, hRun⟩ :=
    ordinary_contracted_pair_minimum_machine_computes (matchingCutInstance hn ends hEnds) x hx s t hne blocks hSource
  have hCost : ordinaryCutValue (matchingCutInstance hn ends hEnds) x = matchingCutMass ends x :=
    funext (matching_cut_instance_value hn ends hEnds x)
  rw [hCost] at hMin hRun
  exact ⟨U, hMin, hRun⟩

end BoundedWeights.ExactLP
