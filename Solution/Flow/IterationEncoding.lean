module

public import Solution.Flow.UpdateEncoding
import all Solution.Flow.ResidualSearch
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.UnaryLookups

/-! Compute one iteration of the shortest augmenting flow algorithm. -/

public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.Flow

private noncomputable def flowResidualRecords : Machine :=
  let flows := Machine.keepFrameContext
  let args := Machine.takeFramePayload.compose Machine.takeFramePayload
  let m := args.compose Machine.keepFrameContext
  let terminals := args.compose Machine.takeFramePayload
  let table := (terminals.compose Machine.takeFramePayload).compose Machine.takeFramePayload
  (m.pairOutput (table.pairOutput flows)).compose Machine.flowResidualTable

private lemma runs_flowResidualRecords (N : Network) (f : Label N → ℚ) (s t : Vertex N)
    (hf : ∀ e, 0 ≤ f e ∧ f e ≤ N.capacity e) :
    flowResidualRecords.runs (frameWord (N.flowWord f) (N.input s t)) (N.residualTable f) := by
  let flow := N.flowWord f
  let n := List.replicate N.n true
  let m := List.replicate N.m true
  let sWord := List.replicate s.val true
  let tWord := List.replicate t.val true
  let net := N.input s t
  let terminals := frameWord sWord (frameWord tWord N.table)
  let w := frameWord flow net
  have hFlow := Machine.runs_keepFrameContext flow net
  have hNet := Machine.runs_takeFramePayload flow net
  have hArgs := Machine.runs_compose _ _ _ _ _ hNet (Machine.runs_takeFramePayload n (frameWord m terminals))
  have hm := Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_keepFrameContext m terminals)
  have hST := Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_takeFramePayload m terminals)
  have hT := Machine.runs_compose _ _ _ _ _ hST (Machine.runs_takeFramePayload sWord (frameWord tWord N.table))
  have hTable := Machine.runs_compose _ _ _ _ _ hT (Machine.runs_takeFramePayload tWord N.table)
  have hp := Machine.runs_pairOutput _ _ w _ _ hm (Machine.runs_pairOutput _ _ w _ _ hTable hFlow)
  exact Machine.runs_compose _ _ _ _ _ hp (Machine.runs_flowResidualTable N f hf)

private noncomputable def flowReachability : Machine :=
  let network := Machine.takeFramePayload
  let n := network.compose Machine.keepFrameContext
  let args := network.compose Machine.takeFramePayload
  let m := args.compose Machine.keepFrameContext
  let endpoints := args.compose Machine.takeFramePayload
  let t := (endpoints.compose Machine.takeFramePayload).compose Machine.keepFrameContext
  let residual := (m.concatOutput m).pairOutput flowResidualRecords
  let matrix := (n.pairOutput residual).compose Machine.residualMatrix
  (t.pairOutput (n.pairOutput matrix)).compose Machine.residualLayers

private lemma runs_flowReachability (N : Network) (f : Label N → ℚ) (s t : Vertex N)
    (hf : ∀ e, 0 ≤ f e ∧ f e ≤ N.capacity e) :
    flowReachability.runs (frameWord (N.flowWord f) (N.input s t)) (N.layerTable f t) := by
  let flow := N.flowWord f
  let n := List.replicate N.n true
  let m := List.replicate N.m true
  let sWord := List.replicate s.val true
  let tWord := List.replicate t.val true
  let net := N.input s t
  let endpoints := frameWord sWord (frameWord tWord N.table)
  let w := frameWord flow net
  have hNet := Machine.runs_takeFramePayload flow net
  have hn := Machine.runs_compose _ _ _ _ _ hNet (Machine.runs_keepFrameContext n (frameWord m endpoints))
  have hArgs := Machine.runs_compose _ _ _ _ _ hNet (Machine.runs_takeFramePayload n (frameWord m endpoints))
  have hm := Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_keepFrameContext m endpoints)
  have hST := Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_takeFramePayload m endpoints)
  have hT := Machine.runs_compose _ _ _ _ _ hST (Machine.runs_takeFramePayload sWord (frameWord tWord N.table))
  have ht := Machine.runs_compose _ _ _ _ _ hT (Machine.runs_keepFrameContext tWord N.table)
  have hCount := Machine.runs_concatOutput _ _ w _ _ hm hm
  have hCountEq : m ++ m = List.replicate N.arcLabels.length true := by simp [m,Network.arcLabels,List.replicate_append_replicate]
  rw [hCountEq] at hCount
  have hResidual := Machine.runs_pairOutput _ _ w _ _ hCount (runs_flowResidualRecords N f s t hf)
  have hMatrix := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hn hResidual) (Machine.runs_residualMatrix N f)
  have h := Machine.runs_pairOutput _ _ w _ _ ht (Machine.runs_pairOutput _ _ w _ _ hn hMatrix)
  exact Machine.runs_compose _ _ _ _ _ h (Machine.runs_residualLayers N f t)

noncomputable def _root_.BoundedWeights.Machine.flowSinkShore : Machine :=
  let n := (Machine.takeFramePayload.compose Machine.keepFrameContext)
  (n.pairOutput flowReachability).compose Machine.batchAt

theorem _root_.BoundedWeights.Machine.runs_flowSinkShore (N : Network) (f : Label N → ℚ) (s t : Vertex N)
    (hf : ∀ e, 0 ≤ f e ∧ f e ≤ N.capacity e) :
    Machine.flowSinkShore.runs (frameWord (N.flowWord f) (N.input s t)) (N.layerWord f t N.n) := by
  let w := frameWord (N.flowWord f) (N.input s t)
  let n := List.replicate N.n true
  let rest := frameWord (List.replicate N.m true) (frameWord (List.replicate s.val true) (frameWord (List.replicate t.val true) N.table))
  have hn := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (N.flowWord f) (N.input s t))
    (Machine.runs_keepFrameContext n rest)
  have hAt := Machine.runs_batchAt (List.ofFn (fun i : Fin (N.n+1) => N.layerWord f t i.val)) N.n (by simp)
  simp only [List.getElem_ofFn] at hAt
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hn (runs_flowReachability N f s t hf)) hAt

private noncomputable def flowPath : Machine :=
  let network := Machine.takeFramePayload
  let n := network.compose Machine.keepFrameContext
  let args := network.compose Machine.takeFramePayload
  let m := args.compose Machine.keepFrameContext
  let s := (args.compose Machine.takeFramePayload).compose Machine.keepFrameContext
  let residual := (m.concatOutput m).pairOutput flowResidualRecords
  (s.pairOutput (n.pairOutput (residual.pairOutput flowReachability))).compose Machine.residualPath

private lemma runs_flowPath (N : Network) (f : Label N → ℚ) (s t : Vertex N)
    (hf : ∀ e, 0 ≤ f e ∧ f e ≤ N.capacity e) :
    flowPath.runs (frameWord (N.flowWord f) (N.input s t)) (N.pathWord (N.residualPath f s t)) := by
  let flow := N.flowWord f
  let n := List.replicate N.n true
  let m := List.replicate N.m true
  let sWord := List.replicate s.val true
  let tWord := List.replicate t.val true
  let net := N.input s t
  let endpoints := frameWord sWord (frameWord tWord N.table)
  let w := frameWord flow net
  have hNet := Machine.runs_takeFramePayload flow net
  have hn := Machine.runs_compose _ _ _ _ _ hNet (Machine.runs_keepFrameContext n (frameWord m endpoints))
  have hArgs := Machine.runs_compose _ _ _ _ _ hNet (Machine.runs_takeFramePayload n (frameWord m endpoints))
  have hm := Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_keepFrameContext m endpoints)
  have hST := Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_takeFramePayload m endpoints)
  have hs := Machine.runs_compose _ _ _ _ _ hST (Machine.runs_keepFrameContext sWord (frameWord tWord N.table))
  have hCount := Machine.runs_concatOutput _ _ w _ _ hm hm
  have hCountEq : m ++ m = List.replicate N.arcLabels.length true := by simp [m,Network.arcLabels,List.replicate_append_replicate]
  rw [hCountEq] at hCount
  have hResidual := Machine.runs_pairOutput _ _ w _ _ hCount (runs_flowResidualRecords N f s t hf)
  have hp := Machine.runs_pairOutput _ _ w _ _ hResidual (runs_flowReachability N f s t hf)
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hs (Machine.runs_pairOutput _ _ w _ _ hn hp))
    (Machine.runs_residualPath N f s t)

noncomputable def _root_.BoundedWeights.Machine.flowIteration : Machine :=
  let m := (Machine.takeFramePayload.compose Machine.takeFramePayload).compose Machine.keepFrameContext
  let amount := (flowResidualRecords.pairOutput flowPath).compose Machine.pathBottleneck
  let flow := Machine.keepFrameContext
  (m.pairOutput (flow.pairOutput (amount.pairOutput flowPath))).compose Machine.augmentFlow

private lemma runs_flowIteration_aux (N : Network) (f : Label N → ℚ) (s t : Vertex N)
    (hf : ∀ e, 0 ≤ f e ∧ f e ≤ N.capacity e) (d : ℚ) (hd : 0 ≤ d)
    (hNodup : ((N.residualPath f s t).map Prod.fst).Nodup)
    (hRoom : ∀ a ∈ N.residualPath f s t, d ≤ residualCapacity N.capacity f a)
    (hAmount : Machine.pathBottleneck.runs (frameWord (N.residualTable f) (N.pathWord (N.residualPath f s t))) (ratWord d)) :
    Machine.flowIteration.runs (frameWord (N.flowWord f) (N.input s t))
      (N.flowWord fun e => f e + residualWalkDelta d (N.residualPath f s t) e) := by
  let flow := N.flowWord f
  let n := List.replicate N.n true
  let m := List.replicate N.m true
  let endpoints := frameWord (List.replicate s.val true) (frameWord (List.replicate t.val true) N.table)
  let net := N.input s t
  let w := frameWord flow net
  have hFlow := Machine.runs_keepFrameContext flow net
  have hNet := Machine.runs_takeFramePayload flow net
  have hArgs := Machine.runs_compose _ _ _ _ _ hNet (Machine.runs_takeFramePayload n (frameWord m endpoints))
  have hm := Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_keepFrameContext m endpoints)
  have hPath := runs_flowPath N f s t hf
  have hRes := runs_flowResidualRecords N f s t hf
  have hD := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hRes hPath) hAmount
  have h := Machine.runs_pairOutput _ _ w _ _ hm (Machine.runs_pairOutput _ _ w _ _ hFlow (Machine.runs_pairOutput _ _ w _ _ hD hPath))
  exact Machine.runs_compose _ _ _ _ _ h (Machine.runs_augmentFlow N f _ d hd (fun e => (hf e).1) hNodup hRoom)

@[expose] def Network.nextFlow (N : Network) (s t : Vertex N) (f : Label N → ℚ) : Label N → ℚ :=
  match residualFlowStep N.tail N.head N.capacity f N.arcLabels s t with
  | none => f
  | some (_,_,g) => g

theorem _root_.BoundedWeights.Machine.runs_flowIteration (N : Network) (f : Label N → ℚ) (s t : Vertex N)
    (hne : s ≠ t) (hf : FeasibleArcFlow N.tail N.head N.capacity f s t) :
    Machine.flowIteration.runs (frameWord (N.flowWord f) (N.input s t)) (N.flowWord (N.nextFlow s t f)) := by
  by_cases hs : s ∈ leastResidualShore N.tail N.head N.capacity f t
  · obtain ⟨P,d,g,hStep,hd,hNodup,hWalk,-⟩ := residual_flow_step_augments N.tail N.head N.capacity f N.arcLabels
      N.mem_arcLabels s t hne hf hs
    have hs' : s ∈ residualLayer N.tail N.head N.capacity f t N.n := by
      simpa only [leastResidualShore,residualLayer,Fintype.card_fin] using hs
    obtain ⟨Q,hQ,-⟩ := find_residual_walk_spec N.tail N.head N.capacity f N.arcLabels N.mem_arcLabels t N.n s hs'
    have hCalc := hStep
    rw [residualFlowStep,ite_eq_left hs,Fintype.card_fin,hQ] at hCalc
    cases hMin : (Q.map (residualCapacity N.capacity f)).min? with
    | none => simp [hMin] at hCalc
    | some d₀ =>
      simp only [Option.bind_some,hMin,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hCalc
      obtain ⟨rfl,rfl,rfl⟩ := hCalc
      have hPath : N.residualPath f s t = Q := by simp only [Network.residualPath,ite_eq_left hs',hQ,Option.getD_some]
      have hRoom := residual_walk_has_room N.tail N.head N.capacity f d₀ s t Q hWalk
      have hPositive (a : Label N × Bool) (ha : a ∈ Q) : 0 < residualCapacity N.capacity f a := hd.trans_le (hRoom a ha)
      have hB := Machine.runs_pathBottleneck N f Q d₀ hPositive hMin
      rw [← hPath] at hB hNodup hRoom
      have h := runs_flowIteration_aux N f s t hf.1 d₀ hd.le hNodup hRoom hB
      simpa only [Network.nextFlow,hStep,hPath] using h
  · have hStep : residualFlowStep N.tail N.head N.capacity f N.arcLabels s t = none := by
      rw [residualFlowStep,ite_eq_right hs]
    have hs' : s ∉ residualLayer N.tail N.head N.capacity f t N.n := by
      simpa only [leastResidualShore,residualLayer,Fintype.card_fin] using hs
    have hPath : N.residualPath f s t = [] := by simp only [Network.residualPath,ite_eq_right hs']
    have hNodup : ((N.residualPath f s t).map Prod.fst).Nodup := by simp [hPath]
    have hRoom : ∀ a ∈ N.residualPath f s t, (0 : ℚ) ≤ residualCapacity N.capacity f a := by simp [hPath]
    have hB := Machine.runs_pathBottleneck_nil N f
    rw [← hPath] at hB
    have h := runs_flowIteration_aux N f s t hf.1 0 le_rfl hNodup hRoom hB
    simpa only [Network.nextFlow,hStep,hPath,residualWalkDelta,add_zero] using h

end BoundedWeights.Flow
