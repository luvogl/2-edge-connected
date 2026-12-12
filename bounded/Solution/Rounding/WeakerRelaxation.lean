module

public import Solution.Rounding.BudgetMachine
import Solution.Machines.BinaryFields
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.GraphRows
import Solution.Machines.IndexedChoice
import Solution.Machines.UnaryArithmetic
import Solution.Relaxation.Benchmarks

/-! Select the first successful budget on the grid and compare it with the weak LP. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph

private abbrev BudgetIndex (K : ℚ) := (G : Graph) × Fin (budgetCount K G.m)

private def indexWord (K : ℚ) (x : BudgetIndex K) : Word :=
  frameWord (List.replicate x.2.val true) (graphWord x.1)

private def indexedBudget (K : ℚ) (x : BudgetIndex K) : BudgetInput := ⟨x.1,budgetAt K x.2.val⟩

private def budgetQuery (K : ℚ) : WordQuery (indexWord K) (fun x => (indexedBudget K x).word) :=
  let fields := WordQuery.id (indexWord K)
  let i := fields.left.natValue.ratNaturals
  let step := WordQuery.const (indexWord K) (ratWord (budgetSpacing K))
  let one := WordQuery.const (indexWord K) (ratWord 1)
  fields.right.pair (one.addRat (i.mulRat step))

private def solveIndexed (K : ℚ) (hK : 1 ≤ K) : Machine := (budgetQuery K).machine.compose (BudgetInput.solveBudget K hK)

private def testIndex (K : ℚ) (hK : 1 ≤ K) : Machine := (solveIndexed K hK).compose Machine.firstBit

private def readIndex (K : ℚ) (hK : 1 ≤ K) : Machine := (solveIndexed K hK).compose Machine.dropBit

private def gridWidth (K : ℚ) : WordQuery graphWord (fun G => List.replicate (budgetCount K G.m) true) :=
  let m : WordQuery graphWord (fun G => List.replicate G.m true) := ⟨Machine.edgeCount,fun G => by
    simpa only [List.append_nil] using Machine.runs_edgeCount G []⟩
  let base := m.unaryAdd (n := fun _ => 1) (WordQuery.const graphWord [true])
  base.mapOutput (Machine.unaryLengthAffine (budgetMultiplier K) 1) fun G => by
    simpa only [budgetCount,List.length_replicate,Nat.mul_comm] using
      Machine.runs_unaryLengthAffine (budgetMultiplier K) 1 (List.replicate (G.m+1) true)

def Machine.weakRounding (K : ℚ) (hK : 1 ≤ K) : Machine :=
  (((gridWidth K).pair (WordQuery.id graphWord)).machine).compose (Machine.indexedFirst (testIndex K hK) (readIndex K hK))

theorem Machine.runs_weakRounding (G : Graph) (K : ℚ) (hK : 1 ≤ K) (hn : 2 ≤ G.n)
    (hN : G.normal K) (hf : G.feasible univ) :
    ∃ H, (Machine.weakRounding K hK).runs (graphWord G) (setWord H) ∧
      G.purchase H ∧ (G.price H : ℝ) ≤ (2-sigma K)*G.weakLp K := by
  classical
  let n := budgetCount K G.m
  let input (i : Fin n) : BudgetInput := indexedBudget K ⟨G,i⟩
  let spec (i : Fin n) (H : Edges G) : Prop :=
    (input i).FoundPurchase K H ∧ (BudgetInput.solveBudget K hK).runs (input i).word (true :: setWord H)
  let output (i : Fin n) : Option (Edges G) := if h : ∃ H, spec i H then some h.choose else none
  have hOut (i : Fin n) : match output i with
      | some H => spec i H
      | none => (BudgetInput.solveBudget K hK).runs (input i).word [false] := by
    by_cases h : ∃ H, spec i H
    · simpa only [output,dite_eq_left h] using h.choose_spec
    · simp only [output,dite_eq_right h]
      exact ((BudgetInput.runs_solveBudget (input i) K hK hn hN hf).resolve_left h).1
  obtain ⟨i,hiN,hLo,hHi⟩ := finds_grid_budget G K hK hn hN hf
  let good : Fin n := ⟨i,hiN⟩
  have goodWorks : (output good).isSome = true := by
    have hBox := box_at_grid_budget G K hK hN hf i hLo
    have hExist : ∃ H, spec good H :=
      (BudgetInput.runs_solveBudget (input good) K hK hn hN hf).resolve_right (fun h => h.2 hBox)
    simp only [output,dite_eq_left hExist,Option.isSome_some]
  let pred (i : Fin n) := (output i).isSome
  have hn' : ((List.finRange n).find? pred).isSome := by
    rw [List.find?_isSome]
    exact ⟨good,List.mem_finRange _,goodWorks⟩
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp hn'
  have hFirst := (List.find?_ofFn_eq_some_of_injective (f := id) (i := j) Function.injective_id).mp
    (by rwa [List.ofFn_id])
  have hjLe : j ≤ good := le_of_not_gt fun hn => hFirst.2 good hn goodWorks
  obtain ⟨H,hH⟩ := Option.isSome_iff_exists.mp hFirst.1
  change output j = some H at hH
  have hSpec : spec j H := by simpa only [hH] using hOut j
  let record (i : Fin n) := setWord ((output i).getD ∅)
  have hTest (i : Fin n) : (testIndex K hK).runs (indexWord K ⟨G,i⟩) [pred i] := by
    have h := (budgetQuery K).runs ⟨G,i⟩
    have hs := hOut i
    cases he : output i with
    | none =>
      rw [he] at hs
      simp only [pred,he,Option.isSome_none]
      exact Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ h hs) (Machine.runs_firstBit false [])
    | some J =>
      rw [he] at hs
      have hr := Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ h hs.2) (Machine.runs_firstBit true (setWord J))
      simpa only [testIndex,solveIndexed,pred,he,Option.isSome_some] using hr
  have hRecord (i : Fin n) (hi : pred i = true) : (readIndex K hK).runs (indexWord K ⟨G,i⟩) (record i) := by
    obtain ⟨J,hJ⟩ := Option.isSome_iff_exists.mp hi
    change output i = some J at hJ
    have hs : spec i J := by simpa only [hJ] using hOut i
    have hr := Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ ((budgetQuery K).runs ⟨G,i⟩) hs.2)
      (Machine.runs_dropBit true (setWord J))
    simpa only [readIndex,solveIndexed,record,hJ,Option.getD_some] using hr
  have hSelect := Machine.runs_indexedFirst (testIndex K hK) (readIndex K hK) n (graphWord G) pred record j hTest hRecord hj
  have hWord : record j = setWord H := by simp only [record,hH,Option.getD_some]
  rw [hWord] at hSelect
  have hRun := Machine.runs_compose _ _ _ _ _ (((gridWidth K).pair (WordQuery.id graphWord)).runs G) hSelect
  have hb : ((input j).budget : ℝ) ≤ G.weakLp K + 2*(budgetSpacing K : ℝ) := by
    have hBound := budgetAt_mono hK hjLe
    exact (Rat.cast_le.mpr hBound).trans hHi
  exact ⟨H,hRun,hSpec.1.1,hSpec.1.2.trans (grid_budget_price G K hK (one_le_weakLp G K hK hn hN hf) hb)⟩

/-- The computed purchase obeys the approximation bound against the weaker LP. -/
theorem weaker_relaxation (K : ℚ) (hK : 1 ≤ K) : ∃ M : Machine, ∀ G : Graph,
    2 ≤ G.n → G.normal K → G.feasible univ → ∃ H, M.runs (graphWord G) (setWord H) ∧
      G.purchase H ∧ (G.price H : ℝ) ≤ (2-sigma K)*G.weakLp K ∧ G.weakLp K ≤ G.lp K := by
  refine ⟨Machine.weakRounding K hK,?_⟩
  intro G hn hN hf
  obtain ⟨H,hRun,hBuy,hPrice⟩ := Machine.runs_weakRounding G K hK hn hN hf
  exact ⟨H,hRun,hBuy,hPrice,weak_lp_le_lp G K hK hf⟩

end BoundedWeights
