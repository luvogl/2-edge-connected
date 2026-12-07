module

public import Solution.Rounding.BudgetIteration
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.GraphValues
import Solution.Machines.NaturalQueries
import Solution.Machines.UnaryArithmetic
import Solution.Machines.WordFolds
import Solution.Machines.WordTransforms
import Mathlib.Tactic.FieldSimp

/-! Prepare a polynomial number of search steps for one budget. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.BudgetInput

open Graph

def mWidth : WordQuery word (fun a => List.replicate a.G.m true) :=
  (WordQuery.id word).left.mapOutput Machine.edgeCount fun a => by
    simpa only [List.append_nil] using Machine.runs_edgeCount a.G []

private def paddedWidth : WordQuery word (fun a => List.replicate (6*a.G.m) true) :=
  mWidth.mapOutput (Machine.unaryLengthAffine 6 0) fun a => by
    simpa only [List.length_replicate,Nat.add_zero,Nat.mul_comm] using Machine.runs_unaryLengthAffine 6 0 (List.replicate a.G.m true)

private def mPlus : WordQuery word (fun a => List.replicate (a.G.m+1) true) :=
  mWidth.unaryAdd (WordQuery.const word [true])

private def stepSize (K : ℚ) (hK : 1 ≤ K) : WordQuery word (fun a => ratWord (searchStep K a.G.m)) :=
  let q := sigma K/(12*K*K)
  let numerator := WordQuery.const word (ratWord q)
  let denominator := mPlus.natValue.ratNaturals
  (numerator.pair denominator).mapOutput Machine.divideRat fun a => by
    have h : ((a.G.m+1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a.G.m
    have hEq : q / ((a.G.m+1 : ℕ) : ℚ) = searchStep K a.G.m := by
      have hK' : K ≠ 0 := (zero_lt_one.trans_le hK).ne'
      unfold searchStep searchRadius q
      push_cast at h ⊢
      field_simp
    rw [← hEq]
    exact Machine.runs_divideRat q _ h

private def runData (K : ℚ) (hK : 1 ≤ K) : WordQuery word (iterationData K) :=
  let input := WordQuery.id word
  let prices := input.left.mapOutput Machine.graphPriceVector fun a => by
    simpa only [List.append_nil] using Machine.runs_graphPriceVector a.G []
  paddedWidth.pair (input.left.pair (input.right.pair ((stepSize K hK).pair prices)))

private def ticks (K : ℚ) : WordQuery word (fun a => List.replicate (searchTicks K a.G.m) true) :=
  let square := (mPlus.pair mPlus).mapOutput Machine.repeatWord fun a =>
    Machine.runs_multiplyUnary (a.G.m+1) (a.G.m+1)
  let cube := (square.pair mPlus).mapOutput Machine.repeatWord fun a =>
    Machine.runs_multiplyUnary ((a.G.m+1)*(a.G.m+1)) (a.G.m+1)
  cube.mapOutput (Machine.unaryLengthAffine (tickMultiplier K) 0) fun a => by
    simpa only [searchTicks,List.length_replicate,Nat.add_zero,pow_succ,pow_zero,one_mul,Nat.mul_comm] using
      Machine.runs_unaryLengthAffine (tickMultiplier K) 0 (List.replicate ((a.G.m+1)*(a.G.m+1)*(a.G.m+1)) true)

private def init : WordQuery word (fun a => a.stateWord (.inl (SearchCounters.zero a.G))) :=
  (WordQuery.const word [false]).append (mWidth.mapOutput SearchCounters.Machine.initSearchCounters fun a =>
    SearchCounters.Machine.runs_initSearchCounters a.G)

private def jobs (K : ℚ) (hK : 1 ≤ K) : WordQuery word
    (fun a => wordBatch (List.replicate (searchTicks K a.G.m) (a.iterationData K))) :=
  ((ticks K).pair (runData K hK).frame).mapOutput Machine.repeatWord fun a => by
    simpa only [wordBatch,List.flatMap_def,List.map_replicate] using
      Machine.runs_repeatWord (searchTicks K a.G.m) (batchEntryWord (a.iterationData K))

private def finalWord (a : BudgetInput) : a.SearchState → Word
  | .inl _ => [false]
  | .inr H => true :: setWord H

private def finish : Machine := Machine.firstBit.chooseQuery Machine.identityWord (Machine.constantWord [false])

private lemma runs_finish (a : BudgetInput) (s : a.SearchState) : finish.runs (a.stateWord s) (a.finalWord s) := by
  cases s with
  | inl c =>
    exact Machine.runs_chooseQuery _ _ _ (Machine.runs_firstBit false c.word) (by simp)
      (fun _ => Machine.runs_constantWord _ [false])
  | inr H =>
    exact Machine.runs_chooseQuery _ _ _ (Machine.runs_firstBit true (setWord H))
      (fun _ => Machine.runs_identityWord _) (by simp)

def solveBudget (K : ℚ) (hK : 1 ≤ K) : Machine :=
  (((init.pair (jobs K hK)).machine).compose (Machine.foldWords (iteration K hK))).compose finish

theorem runs_solveBudget (a : BudgetInput) (K : ℚ) (hK : 1 ≤ K) (hn : 2 ≤ a.G.n) (hN : a.G.normal K)
    (hf : a.G.feasible univ) :
    (∃ H, a.FoundPurchase K H ∧ (solveBudget K hK).runs a.word (true :: setWord H)) ∨
      ((solveBudget K hK).runs a.word [false] ∧
        ¬ ∃ w : Point a.G, (∀ e, 0 ≤ w e ∧ w e ≤ 1+2*(searchRadius K a.G.m : ℝ)) ∧ a.BudgetBox K w) := by
  obtain ⟨state,hSpec,hTrace⟩ := iteration_trace a K hK hn hN hf (searchTicks K a.G.m) (SearchCounters.zero a.G)
  have hLoop := Machine.runs_foldWords_inputBounded _ _ _ _ hTrace
  have hAll := Machine.runs_compose _ _ _ _ _
    (Machine.runs_compose _ _ _ _ _ ((init.pair (jobs K hK)).runs a) hLoop) (runs_finish a state)
  cases state with
  | inr H => exact Or.inl ⟨H,hSpec,hAll⟩
  | inl c =>
    exact Or.inr ⟨hAll,fun ⟨w,hw,hBox⟩ => exhausted_contradicts_box a K hK c hSpec w hw hBox⟩

end BoundedWeights.BudgetInput
