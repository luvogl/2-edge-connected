module

public import Solution.Rounding.WeakerRelaxation
import Solution.Graph.Connectivity
import Solution.Graph.DegreeAccounting
import Solution.Normalization.Cuts
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.GraphHeader
import Solution.Machines.GraphPrefix
import Solution.Machines.GraphRows
import Solution.Machines.NaturalQueries
import Solution.Machines.WordTransforms
import Solution.Normalization.Algorithm
import Solution.Normalization.LiftMachine
import Solution.Normalization.OutputEncoding
import Solution.Normalization.Projection
import Solution.Relaxation.Benchmarks
import Solution.Relaxation.IntegralPoints
import Solution.Rounding.Decision

/-! Round the canonical quotient and lift the resulting purchase. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Graph

private lemma all_feasible_small (N : Graph) (hn : N.n < 2) (A : Edges N) : N.feasible A := by
  intro S hS
  obtain ⟨u,hu⟩ := hS.1
  have hEq : S = univ := eq_univ_of_forall fun v => by
    have he : u = v := Fin.ext (by have := u.isLt; have := v.isLt; omega)
    exact he ▸ hu
  exact (hS.2 hEq).elim

private def needsRounding : WordQuery graphWord (fun G => [decide (1 < G.n)]) :=
  let size : WordQuery graphWord (fun G => List.replicate G.n true) :=
    ⟨Machine.takeUnaryPrefix,fun G => by
      simpa only [graphWord,List.append_assoc,List.singleton_append,List.cons_append] using
        Machine.runs_takeUnaryPrefix G.n _⟩
  (WordQuery.const graphWord (natWord 1)).compareNat size.natValue

private def emptyPurchase : WordQuery graphWord (fun G => setWord (∅ : Edges G)) :=
  let width : WordQuery graphWord (fun G => List.replicate G.m true) := ⟨Machine.edgeCount,fun G => by
    simpa only [List.append_nil] using Machine.runs_edgeCount G []⟩
  width.mapOutput (Machine.mapWord (fun _ => [false]) []) fun G => by
    simpa only [← List.map_eq_flatMap,List.map_replicate,List.append_nil,setWord,notMem_empty,decide_false,List.ofFn_const]
      using Machine.runs_mapWord (fun _ => [false]) [] (List.replicate G.m true)

private def quotientRounding (K : ℚ) (hK : 1 ≤ K) : Machine :=
  needsRounding.machine.chooseQuery (Machine.weakRounding K hK) emptyPurchase.machine

private lemma runs_quotientRounding (N : Graph) (K : ℚ) (hK : 1 ≤ K) (hN : N.normal K) (hf : N.feasible univ) :
    ∃ A, (quotientRounding K hK).runs (graphWord N) (setWord A) ∧ N.purchase A ∧
      (N.price A : ℝ) ≤ (2-sigma K)*N.weakLp K := by
  have ht := needsRounding.runs N
  by_cases hn : 2 ≤ N.n
  · obtain ⟨A,hRun,hBuy,hCost⟩ := Machine.runs_weakRounding N K hK hn hN hf
    rw [decide_eq_true (show 1 < N.n from hn)] at ht
    exact ⟨A,Machine.runs_chooseQuery _ _ _ ht (fun _ => hRun) (by simp),hBuy,hCost⟩
  · have hSmall := lt_of_not_ge hn
    have hBuy : N.purchase ∅ := ⟨empty_subset _,all_feasible_small N hSmall _⟩
    have hNonneg : 0 ≤ N.weakLp K := by
      obtain ⟨x,hx,_,hEq⟩ := exists_weak_lp_point N K hK hf
      rw [hEq,Graph.z,Graph.spend]
      exact sum_nonneg fun e he => mul_nonneg (by exact_mod_cast N.nonneg e) (cut_box N hx he).1
    have hFactor : 0 ≤ (2 : ℝ)-(sigma K : ℝ) := by linarith [sigma_upper hK]
    rw [decide_eq_false (show ¬ 1 < N.n from hn)] at ht
    exact ⟨∅,Machine.runs_chooseQuery _ _ _ ht (by simp) (fun _ => emptyPurchase.runs N),hBuy,
      by simpa only [Graph.price,sum_empty,Rat.cast_zero] using mul_nonneg hFactor hNonneg⟩

def Machine.normalizedRounding (K : ℚ) (hK : 1 ≤ K) : Machine :=
  let reduction := Machine.normalizeGraph
  let purchase := (reduction.compose Machine.graphPrefix).compose (quotientRounding K hK)
  ((Machine.identityWord.concatOutput reduction).concatOutput purchase).compose Machine.liftReduction

theorem Machine.runs_normalizedRounding (G : Graph) (K : ℚ) (hK : 1 ≤ K)
    (hf : G.feasible univ) (hBound : G.bounded K) :
    ∃ N : Graph, ∃ R : Reduction G N, R.valid G ∧ N.normal K ∧ N.feasible univ ∧
      ∃ H, (Machine.normalizedRounding K hK).runs (graphWord G) (setWord H) ∧ G.feasible H ∧
        (R.scale : ℝ)*(G.price H : ℝ) ≤ (2-sigma K)*N.weakLp K := by
  let N := G.canonicalGraph
  let R := G.canonicalReduction
  have hR := G.canonicalReduction_valid
  have hN := G.canonicalGraph_normal K hBound
  obtain ⟨P,hP,_⟩ := Reduction.feasible_project R hR hf
  have hfN := feasible_mono N (subset_univ _) hP.2
  obtain ⟨A,hA,hPurchase,hPrice⟩ := runs_quotientRounding N K hK hN hfN
  let H := R.liftEdges G A
  have hNormalize := Machine.runs_normalizeGraph G
  let tail := ratWord R.scale ++ (List.ofFn fun v => natWord (R.vertex v).val).flatten ++
    (List.ofFn fun e => natWord (R.edge e).val).flatten
  have hGraph : Machine.graphPrefix.runs (R.word G) (graphWord N) := by
    simpa only [Reduction.word,tail,List.append_assoc] using Machine.runs_graphPrefix N tail
  have hPick := Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ hNormalize hGraph) hA
  have hArgs := Machine.runs_concatOutput _ _ (graphWord G) _ _
    (Machine.runs_concatOutput _ _ (graphWord G) _ _ (Machine.runs_identityWord _) hNormalize) hPick
  have hLift := Machine.runs_liftReduction G N R A
  have hPrice' : (R.scale : ℝ)*(G.price H : ℝ) ≤ (N.price A : ℝ) := by exact_mod_cast (R.price_lift hR A).le
  exact ⟨N,R,hR,hN,hfN,H,Machine.runs_compose _ _ _ _ _ hArgs hLift,R.feasible_lift hR hPurchase,hPrice'.trans hPrice⟩

end BoundedWeights
