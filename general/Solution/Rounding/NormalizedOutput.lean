module

public import Solution.Normalization.UniqueReduction
public import Solution.Rounding.OracleBounds
import Solution.Normalization.Algorithm
import Solution.Relaxation.Diamond
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.GraphRows
import Solution.Machines.TrimSuffix
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Lift a rounding algorithm from the normalized graph and compare the
result against the benchmark of every valid reduction. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS
open Graph

theorem lift_normalized_rounding (assembly : Machine) (ha : assembles assembly qGrid largeL)
    (round : Machine)
    (hr : ∀ N : Graph, 1 ≤ N.n → N.normal → N.feasible univ →
      ∃ H, round.runs (graphWord N) (setWord H) ∧ N.feasible H ∧
        (N.price H : ℝ) ≤ (2-(epsilon kappa : ℝ))*N.zDiamond assembly) :
    ∃ M : Machine, ∀ G : Graph, 1 ≤ G.n → G.feasible univ →
      ∃ H, M.runs (graphWord G) (setWord H) ∧ G.integral H ∧
        (∃ N : Graph, ∃ R : Reduction G N, R.valid G ∧ N.normal) ∧
        ∀ (N : Graph) (R : Reduction G N), R.valid G → N.normal →
          (G.price H : ℝ) ≤ (2-(epsilon kappa : ℝ))*N.zDiamond assembly ∧
          (2-(epsilon kappa : ℝ))*N.zDiamond assembly ≤ (2-(epsilon kappa : ℝ))*G.opt := by
  obtain ⟨normalize,lift,hNorm⟩ := normalization
  let graph := (Machine.dropGraph.pairOutput Machine.identityWord).compose Machine.trimSuffix
  let built := normalize.concatOutput (normalize.compose (graph.compose round))
  refine ⟨(Machine.identityWord.concatOutput built).compose lift,fun G hn hG => ?_⟩
  obtain ⟨N,R,hN,hrN,hNormal,hf,ho,_,_,hLift⟩ := hNorm G hn hG
  have hn' : 1 ≤ N.n := by
    let v : V G := ⟨0,by omega⟩
    exact Nat.succ_le_of_lt (Nat.zero_lt_of_lt (R.vertex v).isLt)
  obtain ⟨A,hA,hFA,hCost⟩ := hr N hn' hNormal hf
  obtain ⟨hRun,hInt,hPrice⟩ := hLift A hFA
  refine ⟨R.liftEdges G A,?_,hInt,⟨N,R,hrN,hNormal⟩,?_⟩
  · let suffix := (List.ofFn fun v => natWord (R.vertex v).val).flatten ++
        (List.ofFn fun e => natWord (R.edge e).val).flatten
    have hWord : R.word G = graphWord N ++ suffix := by simp only [Reduction.word,suffix,List.append_assoc]
    have hRead : graph.runs (R.word G) (graphWord N) := by
      rw [hWord]
      exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_dropGraph N suffix)
        (Machine.runs_identityWord _)) (Machine.runs_trimSuffix suffix (graphWord N) suffix rfl)
    have hBuy := Machine.runs_compose _ _ _ _ _ hN (Machine.runs_compose _ _ _ _ _ hRead hA)
    have hBuild : built.runs (graphWord G) (R.word G ++ setWord A) :=
      Machine.runs_concatOutput _ _ _ _ _ hN hBuy
    have hStart := Machine.runs_concatOutput _ _ _ _ _ (Machine.runs_identityWord (graphWord G)) hBuild
    rw [← List.append_assoc] at hStart
    exact Machine.runs_compose _ _ _ _ _ hStart hRun
  · intro P S hs _
    have he : N = P := Reduction.valid_graph_eq hrN hs
    subst P
    have hBench := (relaxation_valid assembly ha N hn' hNormal hf).2.2.2.2.2
    have heps : 0 ≤ (2-(epsilon kappa : ℝ)) := sub_nonneg.mpr (Rat.cast_le.mpr epsilon_kappa_lt_two.le)
    exact ⟨by simpa only [hPrice] using hCost, mul_le_mul_of_nonneg_left (hBench.trans_eq ho) heps⟩

end WeightedECSS
