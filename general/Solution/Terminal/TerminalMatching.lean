module

public import Solution.Terminal.TerminalBounds
public import Solution.Terminal.RootOddCut
public import Solution.Terminal.RowWitness
public import Solution.Terminal.PaddedProjectEncoding
public import Solution.Terminal.DemandCheck
import all Solution.Terminal.TerminalBounds
import all Solution.Terminal.RootOddCut
import all Solution.Terminal.RootEncoding
import all Solution.Terminal.RowWitness
import all Solution.Terminal.PaddedProjectEncoding
import all Solution.Terminal.PaddedErrorEncoding
import all Solution.Terminal.DemandCheck
import all Solution.Terminal.PaddedGuideEncoding
import all Solution.Terminal.PaddedGraphEncoding
import all Solution.Terminal.PaddedPorts
import all Solution.Terminal.ProfileEncoding
import all Solution.Terminal.TrimEncoding
import Solution.Machines.BinaryFields
import Solution.Machines.Conditional
import Solution.Machines.GuidePrefix
import Mathlib.Tactic

/-! Run the demand and odd-cut tests, then project a matching distribution. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

private theorem terminal_vectorWord {G : Graph} (x : Guide G) : vectorWord x = guideWord x := by
  simp only [vectorWord,guideWord,List.flatMap_def,List.map_ofFn,Function.comp_def]

private def preparePadded : WordQuery (fun a : TrimmedPaddedInput => a.val.args.parsed)
    (fun a => a.val.word) :=
  let p := linkedProfiles.reindex (fun a : TrimmedPaddedInput => a.val.args)
  let y := (p.pipe (trimmedFromProfiles.reindex (fun a : TrimmedPaddedInput => a.val.args))).castOutput
    (right := fun a => vectorWord a.val.y) fun a => by
      rw [a.property]
      rfl
  p.left.pair (p.right.pair y)

private def asRootInput (a : PaddedInput) : RootInput :=
  ⟨paddedGadget a.args.T a.valid,paddedGadgetPoint a.args.T a.valid a.y,testErrorPoint a,
    paddedGadgetEnds_loopless a.args.T a.valid⟩

private def prepareRoot : WordQuery (PaddedInput.word ∘ (Subtype.val : TrimmedPaddedInput → PaddedInput))
    (fun a => (asRootInput a.val).word) :=
  (paddedGraphQuery.reindex Subtype.val).pair
    ((paddedGuideQuery.reindex Subtype.val).pair paddedTestErrors)

private def matchingInput : WordQuery PaddedInput.word
    (fun a => graphWord (paddedGadget a.args.T a.valid) ++ guideWord (paddedGadgetPoint a.args.T a.valid a.y)) :=
  (paddedGraphQuery.append paddedGuideQuery).castOutput fun a => by rw [terminal_vectorWord]

private def terminalContext (a : PaddedInput) : Word :=
  frameWord (a.args.G.terminalWord a.args.T) a.word

private def matchingReply (matchMachine : Machine) : Machine :=
  let projected := (Machine.identityWord.pairOutput (matchingInput.machine.compose matchMachine)).compose Machine.projectPaddedMixture
  (Machine.constantWord [true]).concatOutput projected

private theorem runs_matchingReply (matchMachine : Machine) (a : PaddedInput)
    (w : Mix (Edges (paddedGadget a.args.T a.valid)))
    (hw : matchMachine.runs
      (graphWord (paddedGadget a.args.T a.valid) ++ guideWord (paddedGadgetPoint a.args.T a.valid a.y))
      (mixWord setWord w)) :
    (matchingReply matchMachine).runs a.word (true :: mixWord setWord (paddedProjectMix a.args.T a.valid w)) := by
  exact Machine.runs_concatOutput _ _ _ _ _ (Machine.runs_constantWord _ [true])
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_identityWord _)
      (Machine.runs_compose _ _ _ _ _ (matchingInput.runs a) hw)) (paddedProjectMixQuery.runs ⟨a,w⟩))

private def terminalTest : Machine := Machine.takeFramePayload.compose Machine.firstBit

private def terminalHeader : Machine := Machine.keepFrameContext.compose Machine.keepFrameContext

private def terminalPayload : Machine := Machine.keepFrameContext.compose Machine.takeFramePayload

private def terminalWitnessBody : Machine := Machine.takeFramePayload.compose Machine.dropBit

private def terminalReply (odd : Bool) (body : Machine) : Machine :=
  (Machine.constantWord [false,odd]).concatOutput (terminalHeader.concatOutput body)

private theorem runs_terminalReply (odd : Bool) (body : Machine) (a : PaddedInput) (reply msg : Word)
    (hr : body.runs (frameWord (terminalContext a) reply) msg) :
    (terminalReply odd body).runs (frameWord (terminalContext a) reply)
      (false :: odd :: (a.args.G.terminalWord a.args.T ++ msg)) :=
  Machine.runs_concatOutput _ _ _ _ _ (Machine.runs_constantWord _ [false,odd])
    (Machine.runs_concatOutput _ _ _ _ _
      (Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext (terminalContext a) reply)
        (Machine.runs_keepFrameContext (a.args.G.terminalWord a.args.T) a.word)) hr)

private theorem runs_terminalTest (a : PaddedInput) (bit : Bool) (tail : Word) :
    terminalTest.runs (frameWord (terminalContext a) (bit :: tail)) [bit] :=
  Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload _ _) (Machine.runs_firstBit bit tail)

private theorem runs_terminalPayload (a : PaddedInput) (r : Word) :
    terminalPayload.runs (frameWord (terminalContext a) r) a.word :=
  Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext (terminalContext a) r)
    (Machine.runs_takeFramePayload _ _)

private theorem runs_terminalWitnessBody (a : PaddedInput) (bit : Bool) (tail : Word) :
    terminalWitnessBody.runs (frameWord (terminalContext a) (bit :: tail)) tail :=
  Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload _ _) (Machine.runs_dropBit bit tail)

private def oddWitnessBody : Machine :=
  (terminalPayload.pairOutput terminalWitnessBody).compose rowWitness.machine

private def terminalOddReply (matchMachine : Machine) : Machine :=
  terminalTest.chooseQuery (terminalReply true oddWitnessBody) (terminalPayload.compose (matchingReply matchMachine))

private def terminalOddStage (matchMachine : Machine) : Machine :=
  let test := Machine.takeFramePayload.compose (prepareRoot.machine.compose rootOddCut)
  (Machine.identityWord.pairOutput test).compose (terminalOddReply matchMachine)

private def terminalDemandStage (matchMachine : Machine) : Machine :=
  let profile := (Machine.takeFramePayload.compose Machine.takeFramePayload).compose Machine.keepFrameContext
  let test := profile.compose demandWitness
  let branch := terminalTest.chooseQuery (terminalReply false terminalWitnessBody)
    (Machine.keepFrameContext.compose (terminalOddStage matchMachine))
  (Machine.identityWord.pairOutput test).compose branch

private def emptyTerminalMix : Word := true :: mixWord (setWord (n := 0)) [(∅,1)]

private def terminalMachine (matchMachine : Machine) : Machine :=
  let prepared := Machine.dropGraphGuide.pairOutput (Machine.parseTerminal.compose preparePadded.machine)
  Machine.firstBit.chooseQuery (prepared.compose (terminalDemandStage matchMachine)) (Machine.constantWord emptyTerminalMix)

private theorem runs_terminalDemandBad (M : Machine) (a : PaddedInput) (v : Shore a.args.G)
    (h : demandWitness.runs (profileTable a.args) (true :: setWord v)) :
    (terminalDemandStage M).runs (terminalContext a)
      (false :: false :: (a.args.G.terminalWord a.args.T ++ setWord v)) := by
  let reply := true :: setWord v
  have hp := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (a.args.G.terminalWord a.args.T) a.word)
    (Machine.runs_takeFramePayload a.args.shared (frameWord (profileTable a.args) (vectorWord a.y)))
  have ht := Machine.runs_compose _ _ _ _ _
    (Machine.runs_compose _ _ _ _ _ hp (Machine.runs_keepFrameContext (profileTable a.args) (vectorWord a.y))) h
  have hPrep := Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_identityWord (terminalContext a)) ht
  exact Machine.runs_compose _ _ _ _ _ hPrep (Machine.runs_chooseQuery _ _ _ (runs_terminalTest a true _)
    (fun _ => runs_terminalReply false terminalWitnessBody a reply _ (runs_terminalWitnessBody a true _)) (by simp))

private theorem runs_terminalDemandGood (M : Machine) (a : PaddedInput) (answer : Word)
    (h : demandWitness.runs (profileTable a.args) [false])
    (hOdd : (terminalOddStage M).runs (terminalContext a) answer) :
    (terminalDemandStage M).runs (terminalContext a) answer := by
  have hp := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (a.args.G.terminalWord a.args.T) a.word)
    (Machine.runs_takeFramePayload a.args.shared (frameWord (profileTable a.args) (vectorWord a.y)))
  have ht := Machine.runs_compose _ _ _ _ _
    (Machine.runs_compose _ _ _ _ _ hp (Machine.runs_keepFrameContext (profileTable a.args) (vectorWord a.y))) h
  have hPrep := Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_identityWord (terminalContext a)) ht
  exact Machine.runs_compose _ _ _ _ _ hPrep (Machine.runs_chooseQuery _ _ _ (runs_terminalTest a false []) (by simp)
    (fun _ => Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext (terminalContext a) [false]) hOdd))

private theorem runs_terminalOddStage (M : Machine) (a : TrimmedPaddedInput) (reply answer : Word)
    (h : rootOddCut.runs (asRootInput a.val).word reply)
    (hh : (terminalOddReply M).runs (frameWord (terminalContext a.val) reply) answer) :
    (terminalOddStage M).runs (terminalContext a.val) answer :=
  Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_identityWord (terminalContext a.val))
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (a.val.args.G.terminalWord a.val.args.T) a.val.word)
      (Machine.runs_compose _ _ _ _ _ (prepareRoot.runs a) h))) hh

private theorem runs_terminalOddBad (M : Machine) (a : TrimmedPaddedInput)
    (S : Shore (paddedGadget a.val.args.T a.val.valid))
    (h : rootOddCut.runs (asRootInput a.val).word (true :: setWord S)) :
    (terminalOddStage M).runs (terminalContext a.val)
      (false :: true :: (a.val.args.G.terminalWord a.val.args.T ++
        (familyWord (RowWitnessInput.U ⟨a.val,S⟩) ++ setWord (RowWitnessInput.J ⟨a.val,S⟩)))) := by
  let reply := true :: setWord S
  apply runs_terminalOddStage M a reply _ h
  have hWire := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _
    (runs_terminalPayload a.val reply) (runs_terminalWitnessBody a.val true (setWord S))) (rowWitness.runs ⟨a.val,S⟩)
  exact Machine.runs_chooseQuery _ _ _ (runs_terminalTest a.val true _)
    (fun _ => runs_terminalReply true oddWitnessBody a.val reply _ hWire) (by simp)

private theorem runs_terminalOddGood (M : Machine) (a : TrimmedPaddedInput)
    (w : Mix (Edges (paddedGadget a.val.args.T a.val.valid)))
    (h : rootOddCut.runs (asRootInput a.val).word [false])
    (hw : M.runs
      (graphWord (paddedGadget a.val.args.T a.val.valid) ++ guideWord (paddedGadgetPoint a.val.args.T a.val.valid a.val.y))
      (mixWord setWord w)) :
    (terminalOddStage M).runs (terminalContext a.val)
      (true :: mixWord setWord (paddedProjectMix a.val.args.T a.val.valid w)) := by
  apply runs_terminalOddStage M a [false] _ h
  exact Machine.runs_chooseQuery _ _ _ (runs_terminalTest a.val false []) (by simp)
    (fun _ => Machine.runs_compose _ _ _ _ _ (runs_terminalPayload a.val [false]) (runs_matchingReply M a.val w hw))

private theorem runs_terminalNonempty (M : Machine) (a : TrimmedPaddedInput) (out : Word)
    (h : (terminalDemandStage M).runs (terminalContext a.val) out) :
    (terminalMachine M).runs (graphWord a.val.args.G ++ guideWord a.val.args.x ++ a.val.args.G.terminalWord a.val.args.T) out := by
  let b := a.val.args
  let input := graphWord b.G ++ (guideWord b.x ++ b.G.terminalWord b.T)
  have he : ∃ tail, input = true :: tail := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero b.positiveVertices.ne'
    simp only [input,graphWord,hn,List.replicate_succ,List.cons_append]
    exact ⟨_,rfl⟩
  obtain ⟨tail,ht⟩ := he
  have hd := Machine.runs_dropGraphGuide b.G b.x (b.G.terminalWord b.T)
  have hp : Machine.parseTerminal.runs input b.parsed := by
    simpa only [ProfileInput.parsed,input,terminal_vectorWord] using
      Machine.runs_parseTerminal b.G b.x b.T b.positiveVertices
  have hh := Machine.runs_pairOutput _ _ input _ _ hd
    (Machine.runs_compose _ _ _ _ _ hp (preparePadded.runs a))
  simpa only [terminalMachine,input,b,List.append_assoc] using Machine.runs_chooseQuery _ _ _ (ht.symm ▸ Machine.runs_firstBit true tail)
    (fun _ => Machine.runs_compose _ _ _ _ _ hh h) (by simp)

set_option maxHeartbeats 1500000 in
theorem terminal_matching : ∃ M : Machine, ∀ (G : Graph) (g : Guide G) (T : Terminal G),
    let x := realPoint g
    let input := graphWord G ++ guideWord g ++ G.terminalWord T
    let P := ∑ v ∈ T.blocks, max 0 (G.mass x (G.cut T.labels v) - T.demand v)
    let R := ∑ v ∈ T.blocks, G.evalPenalty (T.penalty v) x
    G.ordinary x → G.terminalOK T →
    (∀ O, G.integral O → ∀ v ∈ T.blocks, G.demandHolds T v (G.incidence O)) →
      (∃ w, M.runs input (false :: w) ∧ G.violates T x w) ∨
      ∃ w : Mix (Edges G), M.runs input (true :: mixWord setWord w) ∧ distribution w ∧
        (∀ a ∈ w, a.1 ⊆ T.labels ∧ ∀ v ∈ T.blocks, (G.cut a.1 v).card ≤ T.demand v) ∧
        (∀ e, mean w (fun H => G.incidence H e) ≤ x e) ∧
        G.mass x T.labels - R - 5*P/2 ≤ mean w (fun H => H.card) := by
  obtain ⟨M,hM⟩ := odd_set_loss
  refine ⟨terminalMachine M,?_⟩
  intro G g T x input P R hx hT _
  by_cases hn : 0 < G.n
  · let args : ProfileInput := ⟨G,g,T,hn⟩
    let y := G.trimmedTerminal T g
    let a : PaddedInput := ⟨args,hT,y⟩
    let ta : TrimmedPaddedInput := ⟨a,rfl⟩
    rcases runs_demandWitness args with ⟨hDemandRun,hDemand⟩ | ⟨v,hv,hRun,hBad⟩
    · let Q := paddedGadget T hT
      let w := paddedGadgetPoint T hT y
      let r (v : Shore G) := terminalPenaltyValue (T.penalty v) g
      have hEven : Even Q.n := ⟨(G.orderedTerminals T).length+1+G.m,by simp [Q,paddedGadgetVertices,two_mul]⟩
      have hW := terminal_padded_point_nonneg T hT g hx
      have hE := terminal_padded_test_nonneg T hT g hx
      rcases runs_rootOddCut (asRootInput a) hEven hW hE with ⟨hCuts,hCutRun⟩ | ⟨S,hOdd,hLow,hCutRun⟩
      · have hDeg (v : V Q) : Q.mass (realPoint w) (Q.cut univ {v}) ≤ 1 := by
          have hh := (Rat.cast_le (K := ℝ)).mpr (terminal_padded_point_degree T hT g hx v)
          simpa only [Graph.matchMass_cast,Rat.cast_one] using hh
        obtain ⟨l,hRun,hDist,hMatch,hMarg,hMean⟩ := hM Q w (paddedGadgetEnds_loopless T hT)
          (fun e => (Rat.cast_nonneg (K := ℝ)).mpr (hW e)) hDeg
        have hError := padded_odd_error T hT g y r (terminal_gadget_trim_outside T g)
          (fun _ hv => G.trimmedTerminal_degree T g (fun e => (ordinary_guide_bounds g hx e).1) hv) hCuts
        have hCard := hMean (fun z => (paddedError T hT g r z : ℝ))
          (fun z => (Rat.cast_nonneg (K := ℝ)).mpr (terminal_padded_error_nonneg T hT g hx z)) hError
        have hBudget := terminal_padded_mass_budget T hT g hx
        have hProject := padded_project_mean T hT y l hDist hMatch hMarg
        refine Or.inr ⟨paddedProjectMix T hT l,?_,padded_project_distribution T hT l hDist,
          padded_project_support T hT l hMatch,?_,?_⟩
        · exact runs_terminalNonempty M ta _ (runs_terminalDemandGood M a _ hDemandRun
            (runs_terminalOddGood M ta l hCutRun hRun))
        · intro e
          exact (padded_project_marginal T hT y (fun e => (terminal_gadget_trim_bounds T g hx e).1) l hDist hMarg e).trans
            ((Rat.cast_le (K := ℝ)).mpr (G.trimmedTerminal_bounds T g (fun e => (ordinary_guide_bounds g hx e).1) e).2)
        · dsimp only at hBudget
          change G.mass x T.labels - R - 5*P/2 + G.m ≤ _ at hBudget
          linarith only [hBudget,hCard,hProject]
      · have hRow := padded_cut_violation T hT g hx hDemand S hOdd hLow
        let b : RowWitnessInput := ⟨a,S⟩
        refine Or.inl ⟨true :: (G.terminalWord T ++ (familyWord b.U ++ setWord b.J)),?_,?_⟩
        · exact runs_terminalNonempty M ta _ (runs_terminalDemandGood M a _ hDemandRun (runs_terminalOddBad M ta S hCutRun))
        · exact Or.inr ⟨_,rfl,b.U,b.J,hRow.1,hRow.2,(List.append_assoc _ _ _).symm⟩
    · exact Or.inl ⟨false :: (G.terminalWord T ++ setWord v),runs_terminalNonempty M ta _
        (runs_terminalDemandBad M a v hRun),Or.inl ⟨v,hv,hBad,rfl⟩⟩
  · have hn0 : G.n = 0 := by omega
    have hFalseV (v : V G) : False := by have hv := v.isLt; omega
    have hFalseE (e : E G) : False := hFalseV (G.ends e).1
    have hm : G.m = 0 := by
      by_contra hh
      exact hFalseE ⟨0,Nat.pos_of_ne_zero hh⟩
    have hb (v : Shore G) (hv : v ∈ T.blocks) : False := by
      obtain ⟨z,_⟩ := (hT.1 v hv).1
      exact hFalseV z
    let l : Mix (Edges G) := [(∅,1)]
    have hEmpty : true :: mixWord setWord l = emptyTerminalMix := by
      simp only [l,emptyTerminalMix,mixWord,listWord,List.length_cons,List.length_nil,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,setWord,hm,List.ofFn_zero]
    obtain ⟨tail,ht⟩ : ∃ tail, input = false :: tail := by
      simp only [input,graphWord,hn0,List.replicate_zero,List.nil_append,List.cons_append]
      exact ⟨_,rfl⟩
    refine Or.inr ⟨l,?_,by norm_num [l,distribution],?_,fun e => (hFalseE e).elim,?_⟩
    · rw [hEmpty]
      exact Machine.runs_chooseQuery _ _ _ (ht.symm ▸ Machine.runs_firstBit false tail) (by simp)
        (fun _ => Machine.runs_constantWord input emptyTerminalMix)
    · intro a ha
      have he : a.1 = ∅ := by ext e; exact (hFalseE e).elim
      exact ⟨he ▸ empty_subset _,fun v hv => (hb v hv).elim⟩
    · have hMass : G.mass x T.labels = 0 := sum_eq_zero fun e _ => (hFalseE e).elim
      have hP : P = 0 := sum_eq_zero fun v hv => (hb v hv).elim
      have hR : R = 0 := sum_eq_zero fun v hv => (hb v hv).elim
      rw [hMass,hP,hR]
      norm_num [l,mean]

end WeightedECSS
