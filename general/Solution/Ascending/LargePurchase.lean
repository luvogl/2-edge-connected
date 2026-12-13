module

public import Solution.Ascending.MergerTerminalEncoding
public import Solution.Ascending.BankPurchaseMachine
import all Solution.Ascending.MergerTerminalEncoding
import all Solution.Ascending.BankPurchaseMachine
import all Solution.Ascending.MergerScopeEncoding
import all Solution.Ascending.MergerSelectors
import all Solution.Ascending.SplitEncoding
import all Solution.Ascending.MergerTables
import all Solution.Ascending.MatchingPurchaseMachine
import Solution.Ascending.TerminalPenaltyBudget
import Solution.Terminal.TerminalMatching
import Solution.Terminal.Histories
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.CountedWords
import Mathlib.Tactic

/-! Choose complementary banks when the saving threshold is reached, and otherwise purchase from a terminal matching. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb.Merger

private def matchingInput (x : WireInput) : QueryInput := ⟨x.c,x.guide,x.c.discard,x.realGuide,x.c.discard_splits⟩

private def matchingHeader : WordQuery WireInput.working (fun x => (matchingInput x).header) :=
  mergerSave.pair (scopedGraphQuery.pair (mergerGuide.pair (scopedForestQuery.pair
    (mergerExternal.pair (mergerSplits.pair scopedEligibleQuery)))))

private def terminalInput : WordQuery WireInput.working (fun x => graphWord x.c.G ++ guideWord x.guide ++ x.c.G.terminalWord (mergerTerminal x)) :=
  (mergerGraph.append (mergerGuide.append terminalWordQuery)).castOutput fun _ => by rw [List.append_assoc]

private def ValidReply (x : WireInput) (M : Machine) : Prop :=
  (∃ T w, x.c.a.terminalAt x.c.t x.c.i x.c.C T ∧ x.c.G.violates T x.c.a.x w ∧ M.runs x.working (false :: w)) ∨
    ∃ H K, M.runs x.working (true :: (setWord H ++ setWord K)) ∧ x.c.a.largeRule x.c.i x.c.A x.c.C x.c.save H K ∧
      (H.card : ℝ) ≤ x.c.a.largeBudget x.c.i x.c.C x.c.save

private def takeMatching (m : Machine) : Machine :=
  ((Machine.constantWord [true]).pairOutput m).compose Machine.dropCountedPrefix

private theorem takeMatching_runs {M : Machine} {w o : Word} (h : M.runs w (true :: o)) : (takeMatching M).runs w o :=
  Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_constantWord w [true]) h)
    (Machine.runs_dropCountedPrefix [true] o)

private def matchingSuccess (terminal purchase : Machine) : Machine :=
  let packed := matchingHeader.machine.pairOutput (takeMatching terminal)
  let result := packed.compose (purchase.compose (Machine.keepFrameContext.concatOutput Machine.takeFramePayload))
  (Machine.constantWord [true]).concatOutput result

private theorem matching_branch : ∃ M : Machine, ∀ x : WireInput, ¬ (x.c.save ∧ bankMassThreshold x.c) → ValidReply x M := by
  obtain ⟨T,ht⟩ := terminal_matching
  obtain ⟨M,hm⟩ := matching_purchase
  let terminal := terminalInput.machine.compose T
  let test := terminal.compose Machine.firstBit
  let success := matchingSuccess terminal M
  refine ⟨test.chooseQuery success terminal,?_⟩
  intro x hNotBank
  let c := x.c
  let t := mergerTerminal x
  have hT := mergerTerminal_spec x
  have ho : c.G.ordinary (realPoint x.guide) := x.realGuide ▸ c.ready.1.1.2.2.2.1
  have hOK := c.a.terminalAt_terminalOK hT
  have hI : ∀ O, c.G.integral O → ∀ B ∈ t.blocks, c.G.demandHolds t B (c.G.incidence O) :=
    c.a.terminalAt_demandHolds c.ready c.large hT
  rcases ht c.G x.guide t ho hOK hI with ⟨w,hRun,hBad⟩ | ⟨w,hRun,hw,hFit,hMarg,hCount⟩
  · have hReply := Machine.runs_compose _ _ _ _ _ (terminalInput.runs x) hRun
    have hb := Machine.runs_compose _ _ _ _ _ hReply (Machine.runs_firstBit false w)
    have hRun' := Machine.runs_chooseQuery test success terminal hb (fun h => by contradiction) (fun _ => hReply)
    refine Or.inl ⟨t,w,hT,?_,hRun'⟩
    rw [x.realGuide]
    exact hBad
  · have hReply := Machine.runs_compose _ _ _ _ _ (terminalInput.runs x) hRun
    have hb := Machine.runs_compose _ _ _ _ _ hReply (Machine.runs_firstBit true (mixWord setWord w))
    have hFits : ∀ b ∈ w, c.Matching b.1 := fun b hb => c.matching_of_terminal hT (hFit b hb).1 (hFit b hb).2
    have hMarg' : ∀ e, mean w (fun H => c.G.incidence H e) ≤ c.a.x e := x.realGuide.symm ▸ hMarg
    have hCount' : c.G.mass c.a.x t.labels - (∑ B ∈ t.blocks, c.G.evalPenalty (t.penalty B) c.a.x) -
        5*(∑ B ∈ t.blocks, max 0 (c.G.mass c.a.x (c.G.cut t.labels B) - t.demand B))/2 ≤ mean w (fun H => H.card) :=
      x.realGuide.symm ▸ hCount
    have hMean := c.a.terminal_expected_card c.ready c.large hT w hCount'
    have hLow : c.save → c.complementaryMass ≤ (1-(10^12)⁻¹)*(c.kids.card : ℝ) :=
      fun h => (lt_of_not_ge (fun hm => hNotBank ⟨h,hm⟩)).le
    obtain ⟨H,K,hBuy,hRule,hCost⟩ := hm (matchingInput x) w hw hFits hMarg' hMean hLow
    have hPack := Machine.runs_pairOutput _ _ _ _ _ (matchingHeader.runs x) (takeMatching_runs hReply)
    have hUnframe := Machine.runs_concatOutput _ _ _ _ _ (Machine.runs_keepFrameContext (setWord H) (setWord K))
      (Machine.runs_takeFramePayload (setWord H) (setWord K))
    have hSuccess : success.runs x.working (true :: (setWord H ++ setWord K)) := Machine.runs_concatOutput _ _ _ _ _ (Machine.runs_constantWord x.working [true])
      (Machine.runs_compose _ _ _ _ _ hPack (Machine.runs_compose _ _ _ _ _ hBuy hUnframe))
    have hRun' := Machine.runs_chooseQuery test success terminal hb (fun _ => hSuccess) (fun h => by contradiction)
    exact Or.inr ⟨H,K,hRun',hRule,hCost⟩

private theorem large_merger : ∃ M : Machine, ∀ x : WireInput, ValidReply x M := by
  obtain ⟨bank,hBank⟩ := bank_branch
  obtain ⟨chain,hChain⟩ := matching_branch
  refine ⟨bankDecision.machine.chooseQuery bank chain,?_⟩
  intro x
  have h := bankDecision.runs x
  by_cases hb : x.c.save ∧ bankMassThreshold x.c
  · obtain ⟨H,K,hRun,hRule,hCost⟩ := hBank x hb.1 hb.2
    rw [decide_eq_true hb] at h
    exact Or.inr ⟨H,K,Machine.runs_chooseQuery _ _ _ h (fun _ => hRun) (fun h => by contradiction),hRule,hCost⟩
  · rw [decide_eq_false hb] at h
    rcases hChain x hb with ⟨T,w,hT,hBad,hRun⟩ | ⟨H,K,hRun,hRule,hCost⟩
    · exact Or.inl ⟨T,w,hT,hBad,Machine.runs_chooseQuery _ _ _ h (fun h => by contradiction) (fun _ => hRun)⟩
    · exact Or.inr ⟨H,K,Machine.runs_chooseQuery _ _ _ h (fun h => by contradiction) (fun _ => hRun),hRule,hCost⟩

end WeightedECSS.Graph.Climb.Merger

namespace WeightedECSS
open Graph

/-- The large merger can either exhibit a violated terminal row or buy a connected local set with the required deferral guards. -/
theorem large_purchase : ∃ M : Machine, ∀ (G : Graph) (g d : Guide G) (p : Grid)
    (t : Trace G) (i : ℕ) (C : Shore G),
    let a : Climb G := ⟨d,p,realPoint g⟩
    let A := t.entry i
    let save := C ∈ t.saving i
    let input := graphWord G ++ guideWord g ++ guideWord d ++ p.word ++ natWord i ++
      setWord C ++ a.traceWord t i
    a.ready t i → a.large i C →
      (∃ T w, a.terminalAt t i C T ∧ G.violates T a.x w ∧ M.runs input (false :: w)) ∨
      ∃ Y K, M.runs input (true :: (setWord Y ++ setWord K)) ∧ a.largeRule i A C save Y K ∧
        let r : ℝ := (a.kids i C).card
        let b := penaltyBound periodB (¬ save)
        (Y.card : ℝ) ≤ (if save then 2-(beta : ℝ) else 2) * (r-1) +
          10^6 * (b*r + a.F i C) + if save then (2*b*r + 2*a.U i C)/tinyT else 0 := by
  obtain ⟨M,hM⟩ := Climb.Merger.large_merger
  refine ⟨Climb.Merger.readMerger.machine.compose M,?_⟩
  intro G g d p t i C
  dsimp only
  intro hReady hLarge
  let a : Climb G := ⟨d,p,realPoint g⟩
  let x : Climb.Merger.WireInput := ⟨⟨G,a,t,i,C,hReady,hLarge⟩,g,rfl⟩
  have hInput := Climb.Merger.readMerger.runs x
  rcases hM x with ⟨T,w,hT,hBad,hRun⟩ | ⟨H,K,hRun,hRule,hCost⟩
  · refine Or.inl ⟨T,w,hT,hBad,?_⟩
    simpa only [Climb.Merger.WireInput.word,Climb.Merger.WireInput.body,Climb.Merger.WireInput.price,Climb.Merger.WireInput.grid,
      Climb.Merger.WireInput.band,Climb.Merger.WireInput.tail,x,a,List.append_assoc] using Machine.runs_compose _ _ _ _ _ hInput hRun
  · refine Or.inr ⟨H,K,?_,hRule,?_⟩
    · simpa only [Climb.Merger.WireInput.word,Climb.Merger.WireInput.body,Climb.Merger.WireInput.price,Climb.Merger.WireInput.grid,
      Climb.Merger.WireInput.band,Climb.Merger.WireInput.tail,x,a,List.append_assoc] using Machine.runs_compose _ _ _ _ _ hInput hRun
    · by_cases hs : C ∈ t.saving i
      · simpa only [Climb.largeBudget,x,a,Climb.Merger.save,hs,ite_true] using hCost
      · simpa only [Climb.largeBudget,x,a,Climb.Merger.save,hs,ite_false] using hCost

end WeightedECSS
