module

public import Solution.Paths.LargeStateLaw
public import Solution.Paths.MomentEncoding
public import Solution.Paths.SmallStateTemplates
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FrameOperations
import Solution.Machines.NaturalComparison

/-! Choose the fixed template or growing-dimensional field evaluation by component count. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

def entryState (G : Graph) (K : ℚ) (hk : 1 ≤ K) (i : Fin (stateCount K G.k)) : G.levelState (layers K) :=
  if G.k ≤ smallStateBound K then fun C => stateTemplate K hk i (G.componentRanks C) else largeState G K i

theorem admissible_entry_states (G : Graph) (K : ℚ) (hk : 1 ≤ K) :
    let S := List.ofFn (entryState G K hk)
    G.admissible (S.map fun s => (s,1/(S.length : ℝ))) := by
  let S := List.ofFn (entryState G K hk)
  change G.admissible (S.map fun s => (s,1/(S.length : ℝ)))
  by_cases h : G.k ≤ smallStateBound K
  · have he : entryState G K hk = fun i C => stateTemplate K hk i (G.componentRanks C) := by
      funext i
      exact ite_eq_left h
    rw [show S = _ from congrArg List.ofFn he]
    exact admissible_small_states G K hk
  · have he : entryState G K hk = largeState G K := by
      funext i
      exact ite_eq_right h
    rw [show S = _ from congrArg List.ofFn he]
    exact admissible_large_states G K (lt_of_not_ge h)

private noncomputable def templateValue (K : ℚ) (hk : 1 ≤ K) : Machine :=
  let k := Machine.keepFrameContext
  let dataWord := Machine.takeFramePayload.compose Machine.takeFramePayload
  let rank := dataWord.compose Machine.keepFrameContext
  let seed := dataWord.compose Machine.takeFramePayload
  Machine.finiteDispatch k (fun n : Fin (smallStateBound K + 1) =>
    Machine.finiteDispatch seed (fun i : Fin (stateCount K n.val) =>
      Machine.finiteDispatch rank (fun j : Fin n.val =>
        let t := stateTemplate K hk i j
        Machine.constantWord (natWord t.1.val ++ [t.2]))))

private lemma runs_templateValue (G : Graph) (K : ℚ) (hk : 1 ≤ K) (hSmall : G.k ≤ smallStateBound K)
    (i : Fin (stateCount K G.k)) (C : FreeComponent G) :
    let t := stateTemplate K hk i (G.componentRanks C)
    (templateValue K hk).runs (frameWord (natWord G.k) (frameWord (List.replicate (siteDimension K G.k) true)
      (frameWord (natWord (G.componentRanks C).val) (natWord i.val)))) (natWord t.1.val ++ [t.2]) := by
  let N := natWord G.k
  let D := List.replicate (siteDimension K G.k) true
  let R := natWord (G.componentRanks C).val
  let I := natWord i.val
  let w := frameWord N (frameWord D (frameWord R I))
  let t := stateTemplate K hk i (G.componentRanks C)
  have hn := Machine.runs_keepFrameContext N (frameWord D (frameWord R I))
  have hd := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload N (frameWord D (frameWord R I)))
    (Machine.runs_takeFramePayload D (frameWord R I))
  have hr := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext R I)
  have hi := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload R I)
  exact Machine.runs_finiteDispatch _ _ ⟨G.k,by omega⟩ hn (Machine.runs_finiteDispatch _ _ i hi
    (Machine.runs_finiteDispatch _ _ (G.componentRanks C) hr (Machine.runs_constantWord w (natWord t.1.val ++ [t.2]))))

noncomputable def Machine.stateValue (K : ℚ) (hk : 1 ≤ K) : Machine :=
  let test := ((Machine.constantWord (natWord (smallStateBound K))).pairOutput Machine.keepFrameContext).compose Machine.lessNat
  let large := Machine.takeFramePayload.compose (Machine.momentVertex (stateFieldCode K) (stateFieldLabel K))
  test.chooseQuery large (templateValue K hk)

theorem Machine.runs_stateValue (G : Graph) (K : ℚ) (hk : 1 ≤ K)
    (i : Fin (stateCount K G.k)) (C : FreeComponent G) :
    let t := entryState G K hk i C
    (Machine.stateValue K hk).runs (frameWord (natWord G.k) (frameWord (List.replicate (siteDimension K G.k) true)
      (frameWord (natWord (G.componentRanks C).val) (natWord i.val)))) (natWord t.1.val ++ [t.2]) := by
  let N := natWord G.k
  let D := List.replicate (siteDimension K G.k) true
  let record := frameWord D (frameWord (natWord (G.componentRanks C).val) (natWord i.val))
  let input := frameWord N record
  have hTest := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _
    (Machine.runs_constantWord input (natWord (smallStateBound K))) (Machine.runs_keepFrameContext N record))
    (Machine.runs_lessNat (smallStateBound K) G.k)
  have hLarge := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload N record)
    (Machine.runs_momentVertex (stateFieldCode K) (stateFieldLabel K) (siteDimension K G.k) (G.componentRanks C).val i.val)
  change (Machine.stateValue K hk).runs input
    (natWord (entryState G K hk i C).1.val ++ [(entryState G K hk i C).2])
  refine Machine.runs_chooseQuery _ _ _ hTest (fun hh => ?_) (fun hh => ?_)
  · have h := not_le_of_gt (of_decide_eq_true hh)
    rw [show entryState G K hk i = largeState G K i from ite_eq_right h,largeState_apply]
    exact hLarge
  · have h := Nat.le_of_not_gt (of_decide_eq_false hh)
    rw [show entryState G K hk i = _ from ite_eq_left h]
    exact runs_templateValue G K hk h i C

end BoundedWeights
