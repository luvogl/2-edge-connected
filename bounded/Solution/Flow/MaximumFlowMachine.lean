module

public import Solution.Flow.IterationEncoding
public import Solution.Flow.FlowEncodingBounds
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.UnaryArithmetic
import Solution.Machines.WordFolds
import Solution.Machines.WordTransforms
import Mathlib.Algebra.BigOperators.Fin

/-! Run a polynomial number of shortest augmentations with a polynomial state bound. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.Flow

private noncomputable def flowFuel : Machine :=
  let n := Machine.keepFrameContext
  let m := Machine.takeFramePayload
  let arcCount := m.compose (Machine.unaryLengthAffine 2 0)
  let phaseCount := arcCount.compose (Machine.unaryLengthAffine 1 1)
  let square := ((n.compose (Machine.unaryLengthAffine 1 1)).pairOutput n).compose Machine.repeatWord
  ((phaseCount.pairOutput square).compose Machine.repeatWord).concatOutput arcCount

private lemma runs_flowFuel (n m : ℕ) :
    flowFuel.runs (frameWord (List.replicate n true) (List.replicate m true)) (List.replicate (residualFlowFuel n m) true) := by
  let N := List.replicate n true
  let M := List.replicate m true
  let w := frameWord N M
  have hn := Machine.runs_keepFrameContext N M
  have hm := Machine.runs_takeFramePayload N M
  have hArc := Machine.runs_unaryLengthAffine 2 0 M
  simp only [M,List.length_replicate,Nat.add_zero,Nat.mul_comm m 2] at hArc
  have hCount := Machine.runs_compose _ _ _ _ _ hm hArc
  have hPhase := Machine.runs_unaryLengthAffine 1 1 (List.replicate (2*m) true)
  simp only [List.length_replicate,Nat.mul_one] at hPhase
  have hp := Machine.runs_compose _ _ _ _ _ hCount hPhase
  have hN := Machine.runs_unaryLengthAffine 1 1 N
  simp only [N,List.length_replicate,Nat.mul_one] at hN
  have hs := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ (Machine.runs_compose _ _ _ _ _ hn hN) hn)
    (Machine.runs_multiplyUnary (n+1) n)
  have hBudget := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hp hs)
    (Machine.runs_multiplyUnary (2*m+1) ((n+1)*n))
  simpa only [flowFuel,residualFlowFuel,List.replicate_append_replicate] using Machine.runs_concatOutput _ _ w _ _ hBudget hCount

private def flowLoopEntry (N : Network) (s t : Vertex N) : Word :=
  frameWord (N.input s t) (List.replicate (N.m*(N.table.length*12+15)) true)

private noncomputable def prepareFlowLoop : Machine :=
  let n := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let m := args.compose Machine.keepFrameContext
  let terminals := args.compose Machine.takeFramePayload
  let rows := (terminals.compose Machine.takeFramePayload).compose Machine.takeFramePayload
  let priceWidth := rows.compose (Machine.unaryLengthAffine 12 15)
  let padding := (m.pairOutput priceWidth).compose Machine.repeatWord
  let entry := Machine.identityWord.pairOutput padding
  let fuel := (n.pairOutput m).compose flowFuel
  let jobs := (fuel.pairOutput (entry.compose Machine.frameEntry)).compose Machine.repeatWord
  let zero := Machine.mapWord (fun _ => []) (batchEntryWord (ratWord 0))
  let initial := (m.pairOutput zero).compose Machine.repeatWord
  initial.pairOutput jobs

private lemma runs_prepareFlowLoop (N : Network) (s t : Vertex N) :
    prepareFlowLoop.runs (N.input s t) (frameWord (N.flowWord (fun _ => 0))
      (wordBatch (List.replicate (residualFlowFuel N.n N.m) (flowLoopEntry N s t)))) := by
  let n := List.replicate N.n true
  let m := List.replicate N.m true
  let S := List.replicate s.val true
  let T := List.replicate t.val true
  let terminals := frameWord S (frameWord T N.table)
  let w := N.input s t
  let entry := flowLoopEntry N s t
  let fuel := residualFlowFuel N.n N.m
  have hn := Machine.runs_keepFrameContext n (frameWord m terminals)
  have ha := Machine.runs_takeFramePayload n (frameWord m terminals)
  have hm := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext m terminals)
  have hst := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload m terminals)
  have ht := Machine.runs_compose _ _ _ _ _ hst (Machine.runs_takeFramePayload S (frameWord T N.table))
  have hrows := Machine.runs_compose _ _ _ _ _ ht (Machine.runs_takeFramePayload T N.table)
  have hWidth := Machine.runs_compose _ _ _ _ _ hrows (Machine.runs_unaryLengthAffine 12 15 N.table)
  have hPad := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hm hWidth)
    (Machine.runs_multiplyUnary N.m (N.table.length*12+15))
  have he := Machine.runs_pairOutput _ _ w _ _ (Machine.runs_identityWord w) hPad
  have hEntry : Machine.frameEntry.runs entry (batchEntryWord entry) := by
    simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry entry
  have hJob := Machine.runs_compose _ _ _ _ _ he hEntry
  have hFuel := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hn hm) (runs_flowFuel N.n N.m)
  have hJobs := Machine.runs_repeatWord fuel (batchEntryWord entry)
  have hRep (k : ℕ) (u : Word) : (List.replicate k (batchEntryWord u)).flatten = wordBatch (List.replicate k u) := by
    simp only [wordBatch,List.flatMap_replicate]
  rw [hRep] at hJobs
  have hJ := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hFuel hJob) hJobs
  have hz := Machine.runs_mapWord (fun _ => []) (batchEntryWord (ratWord 0)) w
  rw [List.flatMap_eq_nil_iff.mpr (by simp),List.nil_append] at hz
  have hInit := Machine.runs_repeatWord N.m (batchEntryWord (ratWord 0))
  rw [hRep] at hInit
  have hZero : List.replicate N.m (ratWord 0) = List.ofFn (ratWord ∘ (fun _ : Label N => 0)) := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp
  rw [hZero] at hInit
  have hi := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hm hz) hInit
  exact Machine.runs_pairOutput _ _ w _ _ hi hJ

@[expose] def Network.flowPrefix (N : Network) (s t : Vertex N) (k : ℕ) : Label N → ℚ :=
  runResidualFlows N.tail N.head N.capacity N.arcLabels s t k (fun _ => 0)

private lemma runResidualFlows_succ (N : Network) (s t : Vertex N) (f : Label N → ℚ) (k : ℕ) :
    runResidualFlows N.tail N.head N.capacity N.arcLabels s t (k+1) f =
      N.nextFlow s t (runResidualFlows N.tail N.head N.capacity N.arcLabels s t k f) := by
  induction k generalizing f with
  | zero =>
    unfold Network.nextFlow
    cases h : residualFlowStep N.tail N.head N.capacity f N.arcLabels s t <;> simp [runResidualFlows,h]
  | succ k ih =>
    cases h : residualFlowStep N.tail N.head N.capacity f N.arcLabels s t with
    | none => simp [runResidualFlows,h,Network.nextFlow]
    | some a =>
      obtain ⟨p,d,g⟩ := a
      simpa only [runResidualFlows,h] using ih g

private lemma nextFlow_feasible (N : Network) (s t : Vertex N) (hne : s ≠ t) (f : Label N → ℚ)
    (hf : FeasibleArcFlow N.tail N.head N.capacity f s t) :
    FeasibleArcFlow N.tail N.head N.capacity (N.nextFlow s t f) s t := by
  by_cases hs : s ∈ leastResidualShore N.tail N.head N.capacity f t
  · obtain ⟨p,d,g,hsome,_,_,_,_,_,_,hg,_⟩ := residual_flow_step_augments N.tail N.head N.capacity f N.arcLabels
      N.mem_arcLabels s t hne hf hs
    simpa only [Network.nextFlow,hsome] using hg
  · have hnone : residualFlowStep N.tail N.head N.capacity f N.arcLabels s t = none := by
      rw [residualFlowStep,ite_eq_right hs]
    simpa only [Network.nextFlow,hnone] using hf

private lemma flowPrefix_feasible (N : Network) (s t : Vertex N) (hne : s ≠ t) (k : ℕ) :
    FeasibleArcFlow N.tail N.head N.capacity (N.flowPrefix s t k) s t := by
  induction k with
  | zero => exact ⟨fun e => ⟨le_rfl,N.nonneg e⟩,fun v _ _ => by simp [flowDivergence,Network.flowPrefix,runResidualFlows]⟩
  | succ k ih =>
    simp only [Network.flowPrefix,runResidualFlows_succ]
    exact nextFlow_feasible N s t hne _ ih

private lemma flowWord_length (N : Network) (s t : Vertex N) (hne : s ≠ t) (k : ℕ) :
    (N.flowWord (N.flowPrefix s t k)).length ≤ N.m*(N.table.length*12+15) := by
  have hCap : (∑ e : Label N, (ratWord (N.capacity e)).length) ≤ N.table.length := by
    simp only [Network.table,wordBatch,List.length_flatMap,List.map_ofFn,Function.comp_def,List.sum_ofFn]
    exact sum_le_sum fun e _ => by simp only [batch_entry_word_length,Network.forwardRow,frameWord_length]; omega
  have hBound := (residual_flow_prefix_word_bound N.tail N.head N.capacity N.nonneg N.arcLabels N.mem_arcLabels s t hne k).1
  simp only [Network.flowWord,wordBatch,List.length_flatMap,List.map_ofFn,Function.comp_def,List.sum_ofFn,
    batch_entry_word_length]
  calc
    _ ≤ ∑ _ : Label N, (N.table.length*12+15) := sum_le_sum fun e _ => by
      have h := hBound e
      change (ratWord (N.flowPrefix s t k e)).length ≤ 6 * (∑ i : Label N, (ratWord (N.capacity i)).length) + 7 at h
      omega
    _ = _ := by simp

private noncomputable def flowLoopStep : Machine :=
  (Machine.keepFrameContext.pairOutput (Machine.takeFramePayload.compose Machine.keepFrameContext)).compose Machine.flowIteration

private lemma flowLoop_trace (N : Network) (s t : Vertex N) (hne : s ≠ t) (k j : ℕ) :
    InputBoundedWordFold flowLoopStep (N.flowWord (N.flowPrefix s t k))
      (List.replicate j (flowLoopEntry N s t)) (N.flowWord (N.flowPrefix s t (k+j))) := by
  induction j generalizing k with
  | zero => exact .nil _
  | succ j ih =>
    have hStep : flowLoopStep.runs (frameWord (N.flowWord (N.flowPrefix s t k)) (flowLoopEntry N s t))
        (N.flowWord (N.flowPrefix s t (k+1))) := by
      let entry := flowLoopEntry N s t
      let w := frameWord (N.flowWord (N.flowPrefix s t k)) entry
      have hf := Machine.runs_keepFrameContext (N.flowWord (N.flowPrefix s t k)) entry
      have he := Machine.runs_takeFramePayload (N.flowWord (N.flowPrefix s t k)) entry
      have hnet := Machine.runs_compose _ _ _ _ _ he
        (Machine.runs_keepFrameContext (N.input s t) (List.replicate (N.m*(N.table.length*12+15)) true))
      have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hf hnet)
        (Machine.runs_flowIteration N (N.flowPrefix s t k) s t hne (flowPrefix_feasible N s t hne k))
      simpa only [flowLoopStep,w,entry,Network.flowPrefix,runResidualFlows_succ] using h
    rw [List.replicate_succ,show k+(j+1) = (k+1)+j by omega]
    exact .cons hStep (by
      have h := flowWord_length N s t hne (k+1)
      simp only [flowLoopEntry,frameWord_length,List.length_replicate]
      omega) (ih (k+1))

noncomputable def _root_.BoundedWeights.Machine.maximumFlow : Machine :=
  prepareFlowLoop.compose (Machine.foldWords flowLoopStep)

theorem _root_.BoundedWeights.Machine.runs_maximumFlow (N : Network) (s t : Vertex N) (hne : s ≠ t) :
    Machine.maximumFlow.runs (N.input s t)
      (N.flowWord (shortestAugmentingFlow N.tail N.head N.capacity N.arcLabels s t)) := by
  have h := Machine.runs_foldWords_inputBounded _ _ _ _ (flowLoop_trace N s t hne 0 (residualFlowFuel N.n N.m))
  simpa only [Machine.maximumFlow,Network.flowPrefix,runResidualFlows,Nat.zero_add,shortestAugmentingFlow,Fintype.card_fin] using
    Machine.runs_compose _ _ _ _ _ (runs_prepareFlowLoop N s t) h

noncomputable def _root_.BoundedWeights.Machine.minimumSinkShore : Machine :=
  (Machine.maximumFlow.pairOutput Machine.identityWord).compose Machine.flowSinkShore

theorem _root_.BoundedWeights.Machine.runs_minimumSinkShore (N : Network) (s t : Vertex N) (hne : s ≠ t) :
    Machine.minimumSinkShore.runs (N.input s t) (setWord (leastResidualShore N.tail N.head N.capacity
      (shortestAugmentingFlow N.tail N.head N.capacity N.arcLabels s t) t)) := by
  have hf := (shortest_augmenting_flow_saturated N.tail N.head N.capacity N.nonneg N.arcLabels N.mem_arcLabels s t hne).1.1
  have h := Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ (N.input s t) _ _ (Machine.runs_maximumFlow N s t hne) (Machine.runs_identityWord _))
    (Machine.runs_flowSinkShore N _ s t hf)
  simpa only [Machine.minimumSinkShore,Network.layerWord,leastResidualShore,residualLayer,Fintype.card_fin] using h

end BoundedWeights.Flow
