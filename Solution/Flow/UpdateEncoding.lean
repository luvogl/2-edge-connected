module

public import Solution.Flow.PathAmounts
import all Solution.Flow.ResidualSearch
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedBatches
import Solution.Machines.RationalSums
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Augment each flow value by the signed bottleneck of the selected path. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights.Flow

private def updateArgs (N : Network) (f : Label N → ℚ) (P : List (Label N × Bool)) (d : ℚ) : Word :=
  frameWord (List.replicate N.m true) (frameWord (N.flowWord f) (frameWord (ratWord d) (N.pathWord P)))

private noncomputable def updateFlowEntry : Machine :=
  let i := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let m := args.compose Machine.keepFrameContext
  let dataWord := args.compose Machine.takeFramePayload
  let flows := dataWord.compose Machine.keepFrameContext
  let pathArgs := dataWord.compose Machine.takeFramePayload
  let d := pathArgs.compose Machine.keepFrameContext
  let path := pathArgs.compose Machine.takeFramePayload
  let iForward := i.compose (Machine.reverseAppend [false])
  let iReverse := (i.concatOutput m).compose (Machine.reverseAppend [false])
  let inForward := (iForward.pairOutput path).compose Machine.pathContains
  let inReverse := (iReverse.pairOutput path).compose Machine.pathContains
  let cost := (i.pairOutput flows).compose Machine.batchAt
  let plus := (cost.pairOutput d).compose Machine.addNonnegativeRat
  let minus := (cost.pairOutput d).compose Machine.subtractNonnegativeRat
  (inForward.chooseQuery plus (inReverse.chooseQuery minus cost)).compose Machine.frameEntry

private lemma runs_updateFlowEntry (N : Network) (f : Label N → ℚ) (P : List (Label N × Bool)) (d : ℚ)
    (hd : 0 ≤ d) (hf : ∀ e, 0 ≤ f e) (hP : (P.map Prod.fst).Nodup)
    (hRoom : ∀ a ∈ P, d ≤ residualCapacity N.capacity f a) (e : Label N) :
    updateFlowEntry.runs (frameWord (List.replicate e.val true) (updateArgs N f P d))
      (batchEntryWord (ratWord (f e + residualWalkDelta d P e))) := by
  let i := List.replicate e.val true
  let m := List.replicate N.m true
  let flows := N.flowWord f
  let path := N.pathWord P
  let pathArgs := frameWord (ratWord d) path
  let dataWord := frameWord flows pathArgs
  let args := updateArgs N f P d
  let w := frameWord i args
  have hi := Machine.runs_keepFrameContext i args
  have ha := Machine.runs_takeFramePayload i args
  have hm := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext m dataWord)
  have hData := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload m dataWord)
  have hFlows := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_keepFrameContext flows pathArgs)
  have hPathArgs := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_takeFramePayload flows pathArgs)
  have hD := Machine.runs_compose _ _ _ _ _ hPathArgs (Machine.runs_keepFrameContext (ratWord d) path)
  have hPath := Machine.runs_compose _ _ _ _ _ hPathArgs (Machine.runs_takeFramePayload (ratWord d) path)
  have hAt := Machine.runs_batchAt (List.ofFn (ratWord ∘ f)) e.val (by simp)
  simp only [List.getElem_ofFn,Function.comp_def,Fin.eta] at hAt
  have hF := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi hFlows) hAt
  have hCost := Machine.runs_pairOutput _ _ w _ _ hF hD
  have hIndex (b : Bool) : (Machine.reverseAppend [false]).runs (List.replicate (e.val + if b then N.m else 0) true)
      (unaryIndexWord (N.arcIndex (e,b))) := by
    simpa only [Network.arcIndex_eq,unaryIndexWord,List.reverse_replicate] using
      Machine.runs_reverseAppend [false] (List.replicate (e.val + if b then N.m else 0) true)
  have hIForward := Machine.runs_compose _ _ _ _ _ hi (by simpa only [Bool.false_eq_true,ite_false,Nat.add_zero] using hIndex false)
  have hIReverse := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ w _ _ hi hm)
    (by simpa only [i,m,ite_true,List.replicate_append_replicate] using hIndex true)
  have hForward := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hIForward hPath)
    (Machine.runs_pathContains N P (e,false))
  have hReverse := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hIReverse hPath)
    (Machine.runs_pathContains N P (e,true))
  have hDelta := residual_walk_delta_on_label d P hP e
  unfold updateFlowEntry
  apply Machine.runs_compose _ _ _ _ _ _ (show Machine.frameEntry.runs (ratWord (f e + residualWalkDelta d P e)) _ from by
    simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry (ratWord (f e + residualWalkDelta d P e)))
  apply Machine.runs_chooseQuery _ _ _ hForward
  · intro h
    rw [hDelta,ite_eq_left (of_decide_eq_true h)]
    exact Machine.runs_compose _ _ _ _ _ hCost (Machine.runs_addNonnegativeRat (f e) d (hf e) hd)
  · intro h
    rw [hDelta,ite_eq_right (of_decide_eq_false h)]
    apply Machine.runs_chooseQuery _ _ _ hReverse
    · intro h
      have hRev : (e,true) ∈ P := of_decide_eq_true h
      rw [ite_eq_left hRev,← sub_eq_add_neg]
      exact Machine.runs_compose _ _ _ _ _ hCost (Machine.runs_subtractNonnegativeRat (f e) d hd (hRoom (e,true) hRev))
    · intro h
      rw [ite_eq_right (of_decide_eq_false h),add_zero]
      exact hF

noncomputable def _root_.BoundedWeights.Machine.augmentFlow : Machine :=
  (Machine.keepFrameContext.pairOutput Machine.identityWord).compose (Machine.indexedBatch updateFlowEntry)

theorem _root_.BoundedWeights.Machine.runs_augmentFlow (N : Network) (f : Label N → ℚ) (P : List (Label N × Bool))
    (d : ℚ) (hd : 0 ≤ d) (hf : ∀ e, 0 ≤ f e) (hP : (P.map Prod.fst).Nodup)
    (hRoom : ∀ a ∈ P, d ≤ residualCapacity N.capacity f a) :
    Machine.augmentFlow.runs (frameWord (List.replicate N.m true) (frameWord (N.flowWord f) (frameWord (ratWord d) (N.pathWord P))))
      (N.flowWord fun e => f e + residualWalkDelta d P e) := by
  let args := updateArgs N f P d
  have hn := Machine.runs_keepFrameContext (List.replicate N.m true) (frameWord (N.flowWord f) (frameWord (ratWord d) (N.pathWord P)))
  have hp := Machine.runs_pairOutput _ _ args _ _ hn (Machine.runs_identityWord args)
  have h := Machine.runs_indexedBatch updateFlowEntry N.m args _ (runs_updateFlowEntry N f P d hd hf hP hRoom)
  simpa only [Machine.augmentFlow,Network.flowWord,wordBatch,List.flatMap_def,List.map_ofFn,Function.comp_def,updateArgs,args] using
    Machine.runs_compose _ _ _ _ _ hp h

end BoundedWeights.Flow
