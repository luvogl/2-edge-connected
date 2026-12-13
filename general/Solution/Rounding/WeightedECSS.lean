module

public import Solution.Rounding.SearchLoopWire
public import Solution.Rounding.NormalizedOutput
public import Solution.Assembly.CycleAssembly
import Solution.Ascending.Hierarchy
import Solution.Ascending.EligibilityEncoding
import Solution.Graph.QueryOperations
import Solution.Parameters
import Solution.Relaxation.IntegralPoints
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Mathlib.Tactic

/-! Run the objective search on a normalized graph, then lift its purchase
to the original physical edges. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph Rounding

private def allEdges : WordQuery graphWord (fun G => setWord (univ : Edges G)) :=
  ((WordQuery.id graphWord).edgeTicks (G := id)).univMask

private def allFixed : WordQuery graphWord (fun G => [decide (G.fixedEdges = univ)]) :=
  fixedMaskQuery.equalMaskBit allEdges

private def normalizedSearch {oracle assembly : Machine} (ho : GuideOracleCorrect oracle assembly)
    (ha : assembles assembly qGrid largeL) : Machine :=
  freeFeasibleQuery.machine.chooseQuery freeMaskQuery.machine
    (allFixed.machine.chooseQuery allEdges.machine (searchMachine ho ha))

private theorem normalized_search (assembly : Machine) (ha : assembles assembly qGrid largeL) :
    ∃ M : Machine, ∀ G : Graph, 1 ≤ G.n → G.normal → G.feasible univ →
      ∃ H, M.runs (graphWord G) (setWord H) ∧ G.feasible H ∧
        (G.price H : ℝ) ≤ targetFactor*G.zDiamond assembly := by
  obtain ⟨oracle,ho⟩ := search_rounding_oracle assembly ha
  have hO : GuideOracleCorrect oracle assembly := ho
  refine ⟨normalizedSearch hO ha,fun G hn hN hf => ?_⟩
  let M := searchMachine hO ha
  have hFreeTest := freeFeasibleQuery.runs G
  by_cases hFree : G.feasible G.free
  · rw [decide_eq_true hFree] at hFreeTest
    have hZ : 0 ≤ G.zDiamond assembly := by
      obtain ⟨x,hx,hCost⟩ := (relaxation_valid assembly ha G hn hN hf).2.2.1
      rw [← hCost]
      exact G.z_nonneg_of_boxed hx.1.1
    have hz : G.price G.free = 0 := sum_eq_zero fun e he => (G.mem_free_iff e).mp he
    exact ⟨G.free,Machine.runs_chooseQuery _ _ _ hFreeTest (fun _ => freeMaskQuery.runs G) (by simp),hFree,by
      rw [hz,Rat.cast_zero]
      exact mul_nonneg (oracleFactor_pos.le.trans oracleFactor_lt_target.le) hZ⟩
  · rw [decide_eq_false hFree] at hFreeTest
    have hFixTest := allFixed.runs G
    by_cases hFix : G.fixedEdges = univ
    · rw [decide_eq_true hFix] at hFixTest
      obtain ⟨x,hx,hCost⟩ := (relaxation_valid assembly ha G hn hN hf).2.2.1
      have hh : x = G.incidence univ := by
        funext e
        have hE : e ∈ G.fixedEdges := hFix.symm ▸ mem_univ e
        simpa only [incidence,mem_univ,ite_true] using G.fixed_eq_one hx.1 hf hE
      have hFull : (G.price univ : ℝ) = G.zDiamond assembly := by
        rw [← hCost,hh,G.z_incidence]
      have hZ : (0 : ℝ) ≤ (G.price univ : ℝ) := Rat.cast_nonneg.mpr (G.price_nonneg univ)
      have hF : 1 ≤ targetFactor := by
        have hE : (epsilon searchTolerance : ℝ) ≤ 1 := by exact_mod_cast epsilon_search_le
        change 1 ≤ (2 : ℝ)-(epsilon kappa : ℝ)
        have hLt : (epsilon kappa : ℝ) < (epsilon searchTolerance : ℝ) := Rat.cast_lt.mpr epsilon_search_gt
        linarith only [hE,hLt]
      refine ⟨univ,Machine.runs_chooseQuery _ _ _ hFreeTest (by simp) (fun _ =>
        Machine.runs_chooseQuery _ _ _ hFixTest (fun _ => allEdges.runs G) (by simp)),hf,?_⟩
      rw [← hFull]
      exact le_mul_of_one_le_left hZ hF
    · rw [decide_eq_false hFix] at hFixTest
      let a : SearchInstance := ⟨G,hN,hf,hFree,hFix⟩
      obtain ⟨H,hRun,hF,hCost⟩ := search_machine_runs hO ha a
      exact ⟨H,Machine.runs_chooseQuery _ _ _ hFreeTest (by simp) (fun _ =>
        Machine.runs_chooseQuery _ _ _ hFixTest (by simp) (fun _ => hRun)),hF,hCost⟩

/-- An assembly generator exists, and each fixed generator gives a
rounding algorithm with the same guarantee for every valid reduction. -/
theorem weighted_ecss :
    0 < epsilon kappa ∧ epsilon kappa < 2 ∧
    (∃ assembly : Machine, assembles assembly qGrid largeL) ∧
    ∀ assembly : Machine, assembles assembly qGrid largeL →
      ∃ M : Machine, ∀ G : Graph, 1 ≤ G.n → G.feasible univ →
        ∃ H, M.runs (graphWord G) (setWord H) ∧ G.integral H ∧
          (∃ N : Graph, ∃ R : Reduction G N, R.valid G ∧ N.normal) ∧
          ∀ (N : Graph) (R : Reduction G N), R.valid G → N.normal →
            (G.price H : ℝ) ≤ (2 - (epsilon kappa : ℝ)) * N.zDiamond assembly ∧
            (2 - (epsilon kappa : ℝ)) * N.zDiamond assembly ≤
              (2 - (epsilon kappa : ℝ)) * G.opt := by
  refine ⟨epsilon_kappa_positive,epsilon_kappa_lt_two,?_,?_⟩
  · have hq : (1 : ℝ) < qGrid := by exact_mod_cast qGrid_gt_one
    have hq' : (qGrid : ℝ) ≤ 2 := by norm_num [qGrid]
    have hL : 2 ≤ largeL := by norm_num [largeL]
    exact cycle_assembly qGrid hq hq' largeL hL
  · intro assembly ha
    obtain ⟨round,hRound⟩ := normalized_search assembly ha
    exact lift_normalized_rounding assembly ha round hRound

end WeightedECSS
