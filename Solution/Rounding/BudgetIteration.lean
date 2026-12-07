module

public import Solution.Rounding.SearchCounters
public import Solution.Rounding.SearchDecision
import Solution.Machines.BinaryFields
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.WordFolds
import Solution.Machines.WordTransforms

/-! Iterate inward corrections until the oracle returns a purchase. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Graph

structure BudgetInput where
  G : Graph
  budget : ℚ

namespace BudgetInput

@[expose] def word (a : BudgetInput) : Word := frameWord (graphWord a.G) (ratWord a.budget)

@[expose] def iterationData (K : ℚ) (a : BudgetInput) : Word :=
  frameWord (List.replicate (6*a.G.m) true)
    (frameWord (graphWord a.G) (frameWord (ratWord a.budget) (frameWord (ratWord (searchStep K a.G.m)) (vectorWord a.G.c))))

abbrev SearchState (a : BudgetInput) := Sum (SearchCounters a.G) (Edges a.G)

@[expose] def stateWord (a : BudgetInput) : a.SearchState → Word
  | .inl c => false :: c.word
  | .inr H => true :: setWord H

private structure RunningInput (K : ℚ) where
  input : BudgetInput
  counters : SearchCounters input.G

private def runningWord {K : ℚ} (x : RunningInput K) : Word :=
  frameWord (x.input.stateWord (.inl x.counters)) (iterationData K x.input)

private def readCounters (K : ℚ) : WordQuery (runningWord (K := K)) (fun x => x.counters.word) :=
  (WordQuery.id (runningWord (K := K))).left.mapOutput Machine.dropBit fun x =>
    Machine.runs_dropBit false x.counters.word

private abbrev searchInput (K : ℚ) (x : RunningInput K) : OracleInput :=
  ⟨x.input.G,x.counters.guide K,x.input.budget⟩

private def writeSearchInput (K : ℚ) : WordQuery (runningWord (K := K)) (fun x => (searchInput K x).word) :=
  let fields := WordQuery.id (runningWord (K := K))
  let dataWord := fields.right.right
  let graph := dataWord.left
  let budget := dataWord.right.left
  let step := dataWord.right.right.left
  let prices := dataWord.right.right.right
  let guide := (step.pair (prices.pair (readCounters K))).mapOutput SearchCounters.Machine.searchGuide fun x =>
    SearchCounters.Machine.runs_searchGuide x.counters K
  (graph.append (guide.append budget)).castOutput fun _ => by
    simp only [OracleInput.word,searchInput,vectorWord,guideWord,List.flatMap_def,List.map_ofFn,Function.comp_def]

private def processDecision (K : ℚ) : Machine :=
  let response := Machine.keepFrameContext
  let saved := Machine.takeFramePayload.compose (readCounters K).machine
  let masks := response.compose Machine.dropBit
  let updated := (saved.pairOutput masks).compose SearchCounters.Machine.updateSearchCounters
  (response.compose Machine.firstBit).chooseQuery response ((Machine.constantWord [false]).concatOutput updated)

private def updateWhenRunning (K : ℚ) (hK : 1 ≤ K) : Machine :=
  let decision := (writeSearchInput K).machine.compose (OracleInput.searchDecision K hK)
  (decision.pairOutput Machine.identityWord).compose (processDecision K)

def iteration (K : ℚ) (hK : 1 ≤ K) : Machine :=
  let state := Machine.keepFrameContext
  (state.compose Machine.firstBit).chooseQuery state (updateWhenRunning K hK)

private lemma runs_iteration_bought (a : BudgetInput) (K : ℚ) (hK : 1 ≤ K) (H : Edges a.G) :
    (iteration K hK).runs (frameWord (a.stateWord (.inr H)) (a.iterationData K)) (a.stateWord (.inr H)) := by
  let w := a.iterationData K
  have hs := Machine.runs_keepFrameContext (true :: setWord H) w
  exact Machine.runs_chooseQuery _ _ _ (Machine.runs_compose _ _ _ _ _ hs (Machine.runs_firstBit true (setWord H)))
    (fun _ => hs) (by simp)

private lemma runs_process_buy (K : ℚ) (x : RunningInput K) (H : Edges x.input.G) :
    (processDecision K).runs (frameWord (true :: setWord H) (runningWord x)) (true :: setWord H) := by
  have hs := Machine.runs_keepFrameContext (true :: setWord H) (runningWord x)
  exact Machine.runs_chooseQuery _ _ _ (Machine.runs_compose _ _ _ _ _ hs (Machine.runs_firstBit true (setWord H)))
    (fun _ => hs) (by simp)

private lemma runs_process_update (K : ℚ) (x : RunningInput K) (d : Correction x.input.G) :
    (processDecision K).runs (frameWord (false :: d.word) (runningWord x)) (false :: (x.counters.advance d).word) := by
  let input := frameWord (false :: d.word) (runningWord x)
  have hs := Machine.runs_keepFrameContext (false :: d.word) (runningWord x)
  have ht := Machine.runs_compose _ _ _ _ _ hs (Machine.runs_firstBit false d.word)
  have hd := Machine.runs_compose _ _ _ _ _ hs (Machine.runs_dropBit false d.word)
  have hc := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (false :: d.word) (runningWord x))
    ((readCounters K).runs x)
  have hFields := Machine.runs_pairOutput _ _ input _ _ hc hd
  have hAdvance := Machine.runs_compose _ _ _ _ _ hFields (SearchCounters.Machine.runs_updateSearchCounters x.counters d)
  exact Machine.runs_chooseQuery _ _ _ ht (by simp) (fun _ => Machine.runs_concatOutput _ _ input _ _
    (Machine.runs_constantWord input [false]) hAdvance)

private lemma runs_iteration_running (K : ℚ) (hK : 1 ≤ K) (x : RunningInput K) {r final : Word}
    (hr : (OracleInput.searchDecision K hK).runs (searchInput K x).word r)
    (hFinal : (processDecision K).runs (frameWord r (runningWord x)) final) :
    (iteration K hK).runs (runningWord x) final := by
  have hDec := Machine.runs_compose _ _ _ _ _ ((writeSearchInput K).runs x) hr
  have hNext := Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ (runningWord x) _ _ hDec (Machine.runs_identityWord _)) hFinal
  have ht := Machine.runs_compose _ _ _ _ _
    (Machine.runs_keepFrameContext (false :: x.counters.word) (iterationData K x.input))
    (Machine.runs_firstBit false x.counters.word)
  exact Machine.runs_chooseQuery _ _ _ ht (by simp) (fun _ => hNext)

private lemma bought_trace (a : BudgetInput) (K : ℚ) (hK : 1 ≤ K) (H : Edges a.G) (n : ℕ) :
    InputBoundedWordFold (iteration K hK) (a.stateWord (.inr H)) (List.replicate n (a.iterationData K)) (a.stateWord (.inr H)) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.replicate_succ]
    exact .cons (runs_iteration_bought a K hK H) (Nat.le_add_right _ _) ih

@[expose] def FoundPurchase (a : BudgetInput) (K : ℚ) (H : Edges a.G) : Prop :=
  a.G.purchase H ∧ (a.G.price H : ℝ) ≤ (2-4*sigma K)*(a.budget : ℝ)

@[expose] def BudgetBox (a : BudgetInput) (K : ℚ) (w : Point a.G) : Prop :=
  ∀ y, (∀ e, |y e-w e| ≤ (searchRadius K a.G.m : ℝ)) → a.G.relaxedRegion K a.budget y

@[expose] def advancesBy (a : BudgetInput) (K : ℚ) (n : ℕ) (c : SearchCounters a.G) : a.SearchState → Prop
  | .inr H => a.FoundPurchase K H
  | .inl final => ∀ w, a.BudgetBox K w →
      squaredDistance (realPoint (final.guide K)) w + (n : ℝ)*((searchRadius K a.G.m : ℝ)^2 / (K : ℝ)) ≤
        squaredDistance (realPoint (c.guide K)) w

theorem iteration_trace (a : BudgetInput) (K : ℚ) (hK : 1 ≤ K) (hn : 2 ≤ a.G.n)
    (hN : a.G.normal K) (hf : a.G.feasible univ) (n : ℕ) (c : SearchCounters a.G) :
    ∃ final, a.advancesBy K n c final ∧
      InputBoundedWordFold (iteration K hK) (a.stateWord (.inl c)) (List.replicate n (a.iterationData K)) (a.stateWord final) := by
  induction n generalizing c with
  | zero => exact ⟨.inl c,fun _ _ => by simp,.nil _⟩
  | succ n ih =>
    let x : RunningInput K := ⟨a,c⟩
    rcases OracleInput.runs_searchDecision (searchInput K x) K hK hn hN hf with ⟨H,hFeas,hPrice,hFound⟩ | ⟨d,hd,hSep,hFix⟩
    · have hRun := runs_iteration_running K hK x hFound (runs_process_buy K x H)
      refine ⟨.inr H,⟨hFeas,hPrice⟩,?_⟩
      rw [List.replicate_succ]
      refine .cons hRun ?_ (bought_trace a K hK H n)
      have hLen : a.G.m ≤ (a.iterationData K).length := by
        rw [iterationData,frameWord_length,List.length_replicate]
        omega
      simpa only [stateWord,List.length_cons,setWord,List.length_ofFn] using
        (show a.G.m+1 ≤ (a.stateWord (.inl c)).length + (a.iterationData K).length from by
          simp only [stateWord,List.length_cons]; omega)
    · let next := c.advance d
      change Correction a.G at d
      change d.separates K a.budget (realPoint (c.guide K)) at hSep
      obtain ⟨final,hSpec,hTrace⟩ := ih next
      have hRun := runs_iteration_running K hK x hFix (runs_process_update K x d)
      refine ⟨final,?_,?_⟩
      · cases final with
        | inr H => exact hSpec
        | inl final =>
          intro w hBox
          have hAdvance := Correction.update_decreases hK (searchRadius_pos hK a.G.m) hd hSep hBox
          have hGuide : realPoint (next.guide K) =
              fun i => realPoint (c.guide K) i + ((searchRadius K a.G.m : ℝ)/(K : ℝ))*d.normal i := by
            funext i
            rw [show next = c.advance d from rfl,SearchCounters.guide_advance]
            simp only [searchStep,Rat.cast_div]
          rw [← hGuide] at hAdvance
          have h := hSpec w hBox
          change squaredDistance (realPoint (final.guide K)) w + (n : ℝ)*((searchRadius K a.G.m : ℝ)^2 / K) ≤
            squaredDistance (realPoint (next.guide K)) w at h
          change squaredDistance (realPoint (final.guide K)) w + (↑(n+1) : ℝ)*((searchRadius K a.G.m : ℝ)^2 / K) ≤
            squaredDistance (realPoint (c.guide K)) w
          push_cast
          linarith only [h,hAdvance]
      · rw [List.replicate_succ]
        refine .cons hRun ?_ hTrace
        have hLen : 6*a.G.m ≤ (a.iterationData K).length := by
          rw [iterationData,frameWord_length,List.length_replicate]
          omega
        have hWidth := SearchCounters.advance_length c d
        simp only [stateWord,List.length_cons]
        change (c.advance d).word.length + 1 ≤ c.word.length + 1 + (a.iterationData K).length
        omega

theorem exhausted_contradicts_box (a : BudgetInput) (K : ℚ) (hK : 1 ≤ K)
    (final : SearchCounters a.G) (hTrace : a.advancesBy K (searchTicks K a.G.m) (SearchCounters.zero a.G) (.inl final))
    (w : Point a.G) (hw : ∀ e, 0 ≤ w e ∧ w e ≤ 1+2*(searchRadius K a.G.m : ℝ)) (hBox : a.BudgetBox K w) : False := by
  have hz : squaredDistance (realPoint ((SearchCounters.zero a.G).guide K)) w ≤ 4*(a.G.m : ℝ) := by
    rw [SearchCounters.guide_zero]
    unfold squaredDistance
    calc
      _ ≤ ∑ _ : E a.G, (4 : ℝ) := sum_le_sum fun e _ => by
        have hu := (hw e).2
        have hLo := (hw e).1
        have hSmall := searchRadius_small hK a.G.m
        have h2 : w e ≤ 2 := by linarith only [hu,hSmall]
        nlinarith only [mul_nonneg hLo (sub_nonneg.mpr h2),h2]
      _ = _ := by simp [mul_comm]
  have hFin : 0 ≤ squaredDistance (realPoint (final.guide K)) w := sum_nonneg fun _ _ => sq_nonneg _
  have h := (hTrace w hBox).trans hz
  have ht := exceeds_search_distance hK a.G.m
  change squaredDistance (realPoint (final.guide K)) w + _ ≤ _ at h
  rw [mul_div_assoc] at ht
  linarith only [h,hFin,ht]

end BudgetInput
end BoundedWeights
