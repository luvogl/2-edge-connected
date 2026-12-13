module

public import Solution.Frontier.GuessSearch
public import Solution.Frontier.CheckedRoute
public import Solution.Frontier.StatePurchaseQuery
import Solution.Machines.Conditional
import Solution.Machines.Composition
import Solution.Machines.FiniteLookup
import Mathlib.Tactic

/-! Search for and purchase a frontier. The same machine serves all
comparison pairs because neither the comparison partition nor its
joining labels participate in the search's input. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph Frontier

namespace Frontier.FrontierInput

variable (a : FrontierInput)

private abbrev Live := {a : FrontierInput // ¬ a.bestGuess.fallback}

private def chosen (x : Live) : ChosenFrontier :=
  x.val.bestGuess.frontierRoutes.decoded (x.val.bestGuess.success x.property)

private def extractFrontier : WordQuery (searchData ∘ (Subtype.val : Live → FrontierInput))
    (ChosenFrontier.assembleWord ∘ chosen) :=
  let raw := WordQuery.id (searchData ∘ (Subtype.val : Live → FrontierInput))
  raw.right.pair raw.left.right.right

private abbrev FinishJob := (x : Live) × {B : Finset (chosen x).quotient.Label //
  MachineSelective.runs (chosen x).request (setWord B)}

private def selected (r : FinishJob) : ChosenFrontier.SelectedPurchase :=
  ⟨chosen r.1,r.2.val,r.2.property⟩

private def completePurchase : WordQuery (searchData ∘ (fun r : FinishJob => r.1.val))
    (fun r => true :: setWord ((chosen r.1).physicalPurchase r.2.val)) :=
  let bare := (extractFrontier.reindex (fun r : FinishJob => r.1)).pipe
    (ChosenFrontier.SelectedPurchase.purchaseQuery.reindex selected)
  (WordQuery.const (searchData ∘ (fun r : FinishJob => r.1.val)) [true]).append bare

private def fallbackBit : WordQuery searchData (fun a => [decide a.bestGuess.fallback]) :=
  (WordQuery.id searchData).left.left

def joinMachine : Machine := searchQuery.machine.compose
  (fallbackBit.machine.chooseQuery (Machine.constantWord [false]) completePurchase.machine)

private lemma unavailable (h : a.bestGuess.fallback) : joinMachine.runs a.word [false] := by
  apply Machine.runs_compose _ _ _ _ _ (searchQuery.runs a)
  apply Machine.runs_chooseQuery _ _ _ (fallbackBit.runs a)
  · intro _
    exact Machine.runs_constantWord _ _
  · intro hFalse
    exact (of_decide_eq_false hFalse h).elim

private lemma join_success (h : ¬ a.bestGuess.fallback) :
    ∃ H, joinMachine.runs a.word (true :: setWord H) ∧ a.G.statePurchase a.C a.X H ∧
      a.G.cost a.d H ≤ a.bestGuess.charge := by
  let x : Live := ⟨a,h⟩
  let R := a.bestGuess.success h
  obtain ⟨B,hRun,hFeas,hCost⟩ := a.bestGuess.frontierRoutes.decoded_purchase R
  let r : FinishJob := ⟨x,⟨B,hRun⟩⟩
  refine ⟨(chosen x).physicalPurchase B,?_,hFeas,?_⟩
  · apply Machine.runs_compose _ _ _ _ _ (searchQuery.runs a)
    apply Machine.runs_chooseQuery _ _ _ (fallbackBit.runs a)
    · intro hTrue
      exact (h (of_decide_eq_true hTrue)).elim
    · intro _
      exact completePurchase.runs r
  · rw [a.bestGuess.charge_eq_budget h]
    exact hCost

theorem solve :
    (joinMachine.runs a.word [false] ∧ ¬ ∃ F B, a.G.frontier a.d a.C a.X a.table F ∧ a.G.joinsFrontier a.C a.X F B) ∨
    ∃ H, joinMachine.runs a.word (true :: setWord H) ∧ a.G.statePurchase a.C a.X H ∧
      ∀ F B, a.G.frontier a.d a.C a.X a.table F → a.G.joinsFrontier a.C a.X F B →
        (a.G.cost a.d H : ℝ) ≤ (∑ D ∈ F, a.G.stopPrice a.d a.C a.X a.table D) +
          2500 * (∑ e ∈ a.G.interCluster a.C F, (a.d e : ℝ) * realPoint a.g e) + 2500 * a.G.cost a.d B := by
  by_cases h : a.bestGuess.fallback
  · exact Or.inl ⟨a.unavailable h,fun ⟨_,_,hF,hB⟩ => (a.best_guess_budget hF hB).1 h⟩
  · obtain ⟨H,hRun,hS,hCost⟩ := a.join_success h
    refine Or.inr ⟨H,hRun,hS,?_⟩
    intro F B hF hB
    let f : ChosenFrontier := ⟨a,F,hF,B⟩
    have hc : a.G.cost a.d H ≤ f.budget := hCost.trans (a.best_guess_budget hF hB).2
    have hR := (Rat.cast_le (K := ℝ)).mpr hc
    rw [f.budget_real] at hR
    have hM : 0 ≤ ∑ e ∈ a.G.interCluster a.C F, (a.d e : ℝ) * realPoint a.g e :=
      sum_nonneg fun e _ => mul_nonneg (Rat.cast_nonneg.mpr (a.hD e)) (a.boxed.1 e).1
    change (a.G.cost a.d H : ℝ) ≤ (∑ D ∈ F,a.G.stopPrice a.d a.C a.X a.table D) +
      400 * (∑ e ∈ a.G.interCluster a.C F,(a.d e : ℝ) * realPoint a.g e) + 2500 * a.G.cost a.d B at hR
    linarith only [hR,hM]

end Frontier.FrontierInput

/-- Find a frontier and purchase the state within the comparison cost. -/
theorem join_frontier : ∃ M : Machine, ∀ (G : Graph) (d g : Guide G) (C : Shore G)
    (X : Edges G) (table : List (State G)),
    let u := realPoint g
    let input := graphWord G ++ guideWord d ++ guideWord g ++ setWord C ++ setWord X ++
      listWord G.stateWord table
    G.normal → G.feasible univ → 1 < G.k → G.spaced d 1 → G.boxed u →
    G.stateIndex d u C X → G.stateTable d u C table →
      (M.runs input [false] ∧ ¬ ∃ F B, G.frontier d C X table F ∧ G.joinsFrontier C X F B) ∨
      ∃ H, M.runs input (true :: setWord H) ∧ G.statePurchase C X H ∧
        ∀ F B, G.frontier d C X table F → G.joinsFrontier C X F B →
          let Q := G.interCluster C F
          (G.cost d H : ℝ) ≤ (∑ D ∈ F, G.stopPrice d C X table D) +
            2500 * (∑ e ∈ Q, (d e : ℝ) * u e) + 2500 * G.cost d B := by
  refine ⟨FrontierInput.joinMachine,?_⟩
  intro G d g C X table u input hNormal _ _ hPrice hBox hIndex hTable
  have hn : 0 < G.n := by
    have h : C.card ≤ G.n := by simpa using card_le_card (subset_univ C)
    have h' := hIndex.2.1
    omega
  let a : FrontierInput := ⟨⟨G,d,C,X,table⟩,g,hn,(fun e => (hPrice.1 e).1),hNormal,hBox,hIndex,hTable⟩
  have he : a.word = input := by simp only [a,FrontierInput.word,FrontierInput.trailing,FrontierInput.stateList,input,List.append_assoc]
  have h := a.solve
  rw [he] at h
  exact h

end WeightedECSS
