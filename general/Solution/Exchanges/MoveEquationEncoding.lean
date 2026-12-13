module

public import Solution.Exchanges.MoveFaceLP
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.FiniteLookup
import Solution.Machines.WordTransforms
import Solution.Optimization.RationalArithmetic
import Mathlib.Tactic

/-! Encode a signed pair of LP rows from the indicator mask of its coordinates. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

noncomputable def Machine.moveEquation : Machine :=
  let pad := Machine.keepFrameContext
  let fields := Machine.takeFramePayload
  let rhs := fields.compose Machine.keepFrameContext
  let mask := fields.compose Machine.takeFramePayload
  let zero := pad.compose (Machine.mapWord (fun _ => ratWord 0) [])
  let negative := ((Machine.constantWord (ratWord 0)).pairOutput rhs).compose Machine.subtractRat
  let coeff (s : ℚ) := mask.compose (Machine.mapWord (fun b => ratWord (if b then s else 0)) [])
  let upper := rhs.concatOutput ((coeff 1).concatOutput zero)
  let lower := negative.concatOutput ((coeff (-1)).concatOutput zero)
  upper.concatOutput lower

theorem Machine.runs_moveEquation (G : Graph) (k : ℕ) (f : Fin (G.m+G.m) → Bool) (rhs : ℚ) :
    Machine.moveEquation.runs
      (frameWord (List.replicate (k-(G.m+G.m)) true) (frameWord (ratWord rhs) (List.ofFn f)))
      ((G.moveEquation k f rhs).flatMap RationalLP.rowWord) := by
  let pad := List.replicate (k-(G.m+G.m)) true
  let fields := frameWord (ratWord rhs) (List.ofFn f)
  let w := frameWord pad fields
  have hp := Machine.runs_keepFrameContext pad fields
  have hf := Machine.runs_takeFramePayload pad fields
  have hr := Machine.runs_compose _ _ _ _ _ hf (Machine.runs_keepFrameContext (ratWord rhs) (List.ofFn f))
  have hm := Machine.runs_compose _ _ _ _ _ hf (Machine.runs_takeFramePayload (ratWord rhs) (List.ofFn f))
  have hn := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ (Machine.runs_constantWord w (ratWord 0)) hr)
    (Machine.runs_subtractRat 0 rhs)
  rw [zero_sub] at hn
  have hz := Machine.runs_mapWord (fun _ => ratWord 0) [] pad
  rw [List.append_nil] at hz
  have hzEq : pad.flatMap (fun _ => ratWord 0) = (List.replicate (k-(G.m+G.m)) (0:ℚ)).flatMap ratWord := by
    simp only [pad,List.flatMap_replicate]
  rw [hzEq] at hz
  have hz' := Machine.runs_compose _ _ _ _ _ hp hz
  have hc (s : ℚ) : ((Machine.takeFramePayload.compose Machine.takeFramePayload).compose
      (Machine.mapWord (fun b => ratWord (if b then s else 0)) [])).runs w
      ((List.ofFn fun e => if f e then s else 0).flatMap ratWord) := by
    have hc := Machine.runs_mapWord (fun b => ratWord (if b then s else 0)) [] (List.ofFn f)
    have hE : (List.ofFn f).flatMap (fun b => ratWord (if b then s else 0)) =
        (List.ofFn fun e => if f e then s else 0).flatMap ratWord := by
      simp only [List.flatMap_def,List.map_ofFn,Function.comp_def]
    rw [List.append_nil,hE] at hc
    exact Machine.runs_compose _ _ _ _ _ hm hc
  simpa only [Machine.moveEquation,Graph.moveEquation,RationalLP.rowWord,List.flatMap_cons,List.flatMap_nil,
    List.flatMap_append,List.append_nil,List.append_assoc,pad] using
    Machine.runs_concatOutput _ _ w _ _ (Machine.runs_concatOutput _ _ w _ _ hr
      (Machine.runs_concatOutput _ _ w _ _ (hc 1) hz'))
      (Machine.runs_concatOutput _ _ w _ _ hn (Machine.runs_concatOutput _ _ w _ _ (hc (-1)) hz'))

end WeightedECSS
