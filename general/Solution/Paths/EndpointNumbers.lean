module

public import Solution.Paths.ChainEncoding
public import Solution.Paths.LongIntervals
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FrameOperations
import Solution.Machines.RationalComparison
import Solution.Machines.WordTransforms
import Solution.Optimization.RationalArithmetic

/-! Read the two endpoint coordinates and order them. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

open Graph

noncomputable def Machine.constantOutput (out : Word) : Machine := Machine.mapWord (fun _ => []) out

theorem Machine.runs_constantOutput (out input : Word) : (Machine.constantOutput out).runs input out := by
  have h := Machine.runs_mapWord (fun _ => []) out input
  rw [show input.flatMap (fun _ => ([] : Word)) = [] by simp,List.nil_append] at h
  exact h

@[expose] def endpointNumbersInput (G : Graph) (F J : Edges G) (r u v : V G) : Word :=
  frameFields [List.replicate u.val true,List.replicate v.val true] (chainContextWord G F J r)

private noncomputable def coordinateInput (i : ℕ) : Machine := (Machine.frameField i).pairOutput (Machine.dropFrameFields 2)

private theorem runs_coordinateInput (G : Graph) (F J : Edges G) (r u v : V G) (i : Fin 2) :
    (coordinateInput i.val).runs (endpointNumbersInput G F J r u v)
      (chainCoordinateWord G F J r (if i.val = 0 then u else v)) := by
  let fields := [List.replicate u.val true,List.replicate v.val true]
  let w := endpointNumbersInput G F J r u v
  have hi := Machine.runs_frameField fields (chainContextWord G F J r) i.val (by simp [fields])
  have hc := Machine.runs_dropFrameFields fields (chainContextWord G F J r) 2 (by simp [fields])
  change (Machine.dropFrameFields 2).runs w (chainContextWord G F J r) at hc
  have heq : fields[i.val]'(by simp [fields]) = List.replicate (if i.val = 0 then u else v).val true := by
    have hb : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
    rcases hb with h | h <;> simp [fields,h]
  rw [heq] at hi
  exact Machine.runs_pairOutput _ _ w _ _ hi hc

private noncomputable def bitRational : Machine :=
  Machine.firstBit.chooseQuery (Machine.constantOutput (ratWord 1)) (Machine.constantOutput (ratWord 0))

private theorem runs_bitRational (b : Bool) : bitRational.runs [b] (ratWord (if b then 1 else 0)) := by
  apply Machine.runs_chooseQuery _ _ _ (Machine.runs_firstBit b [])
  · intro h; rw [ite_eq_left h]; exact Machine.runs_constantOutput _ _
  · intro h; rw [h]; exact Machine.runs_constantOutput _ _

private noncomputable def expandedNumber (other : Bool) : Machine :=
  let u := coordinateInput (if other then 1 else 0)
  let v := coordinateInput (if other then 0 else 1)
  let a := u.compose (Machine.countPathMask (some 4))
  let b := v.compose (Machine.countPathMask (some 4))
  let toward := (a.concatOutput b).compose Machine.lessRat
  let side := (u.compose Machine.chainIsolated).chooseQuery toward (u.compose Machine.chainTerminalRight)
  let bit := side.compose bitRational
  let double := ((Machine.constantOutput (ratWord 2)).pairOutput a).compose Machine.multiplyRat
  (double.pairOutput bit).compose Machine.addRat

private theorem runs_expandedNumber (G : Graph) {F J : Edges G} {r : V G} (u v : V G) (other : Bool)
    (hT : G.tree (F ∪ J)) (hO : G.ChainOrder (F ∪ J) r) :
    (expandedNumber other).runs (endpointNumbersInput G F J r u v)
      (ratWord (if other then G.expandedEndpoint F J r v u else G.expandedEndpoint F J r u v)) := by
  let w := endpointNumbersInput G F J r u v
  let l := if other then v else u
  let s := if other then u else v
  let a := G.chainChildRank (F ∪ J) r J l
  let b := G.chainChildRank (F ∪ J) r J s
  let side := if G.degree F l = 0 then a < b else G.terminalRight F J r l
  have hU : (coordinateInput (if other then 1 else 0)).runs w (chainCoordinateWord G F J r l) := by
    cases other
    · simpa only [w,l,Bool.false_eq_true,ite_false,ite_true,Fin.val_zero] using runs_coordinateInput G F J r u v 0
    · simpa only [w,l,ite_true,Fin.val_one,one_ne_zero,ite_false] using runs_coordinateInput G F J r u v 1
  have hV : (coordinateInput (if other then 0 else 1)).runs w (chainCoordinateWord G F J r s) := by
    cases other
    · simpa only [w,s,Bool.false_eq_true,ite_false,Fin.val_one,one_ne_zero] using runs_coordinateInput G F J r u v 1
    · simpa only [w,s,ite_true,Fin.val_zero] using runs_coordinateInput G F J r u v 0
  have ha := Machine.runs_compose _ _ _ _ _ hU (Machine.runs_chainChildRank G F J r l)
  have hb := Machine.runs_compose _ _ _ _ _ hV (Machine.runs_chainChildRank G F J r s)
  have hlt : decide ((a : ℚ) < b) = decide (a < b) := decide_eq_decide.mpr (by exact_mod_cast (Iff.rfl : a < b ↔ a < b))
  have hcomp := Machine.runs_lessRat (a : ℚ) b
  rw [hlt] at hcomp
  have htoward := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ w _ _ ha hb) hcomp
  have hiso := Machine.runs_compose _ _ _ _ _ hU (Machine.runs_chainIsolated G F J r l)
  have hside := Machine.runs_chooseQuery _ _ _ (out := [decide side]) hiso
    (fun h => by simpa only [side,ite_eq_left (of_decide_eq_true h)] using htoward)
    (fun h => by simpa only [side,ite_eq_right (of_decide_eq_false h)] using
      Machine.runs_compose _ _ _ _ _ hU (Machine.runs_chainTerminalRight G l hT hO))
  have hbit := Machine.runs_compose _ _ _ _ _ hside (runs_bitRational (decide side))
  have hdouble := Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ w _ _ (Machine.runs_constantOutput (ratWord 2) w) ha)
    (Machine.runs_multiplyRat 2 (a : ℚ))
  have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hdouble hbit)
    (Machine.runs_addRat (2*(a : ℚ)) (if decide side then 1 else 0))
  have heq : (2*(a : ℚ) + if decide side then 1 else 0) = (G.expandedEndpoint F J r l s : ℚ) := by
    by_cases h : side <;> simp [expandedEndpoint,a,side] at h ⊢ <;>
      simp [b,h]
  rw [heq] at h
  cases other <;> exact h

noncomputable def Machine.orderNatRatPair : Machine :=
  let first := Machine.keepFrameContext
  let second := Machine.takeFramePayload
  let ordered := (first.concatOutput second).compose Machine.lessRat
  ordered.chooseQuery Machine.identityWord Machine.swapFrame

theorem Machine.runs_orderNatRatPair (a b : ℕ) :
    Machine.orderNatRatPair.runs (frameWord (ratWord a) (ratWord b))
      (frameWord (ratWord ((min a b : ℕ) : ℚ)) (ratWord ((max a b : ℕ) : ℚ))) := by
  let w := frameWord (ratWord a) (ratWord b)
  have hl := Machine.runs_keepFrameContext (ratWord a) (ratWord b)
  have hr := Machine.runs_takeFramePayload (ratWord a) (ratWord b)
  have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ w _ _ hl hr) (Machine.runs_lessRat a b)
  apply Machine.runs_chooseQuery _ _ _ h
  · intro h
    have hx : a ≤ b := by exact_mod_cast (of_decide_eq_true h).le
    rw [min_eq_left hx,max_eq_right hx]
    exact Machine.runs_identityWord w
  · intro h
    have hx : b ≤ a := by exact_mod_cast le_of_not_gt (of_decide_eq_false h)
    rw [min_eq_right hx,max_eq_left hx]
    exact Machine.runs_swapFrame (ratWord a) (ratWord b)

noncomputable def Machine.endpointNumbers (expanded : Bool) : Machine :=
  let endpoints := if expanded then (expandedNumber false).pairOutput (expandedNumber true)
    else ((coordinateInput 0).compose (Machine.countPathMask none)).pairOutput
      ((coordinateInput 1).compose (Machine.countPathMask none))
  endpoints.compose Machine.orderNatRatPair

set_option maxHeartbeats 600000 in
theorem Machine.runs_endpointNumbers (G : Graph) {F J : Edges G} {r : V G}
    (hT : G.tree (F ∪ J)) (hO : G.ChainOrder (F ∪ J) r) (expanded : Bool) (e : E G) :
    (Machine.endpointNumbers expanded).runs (endpointNumbersInput G F J r (G.ends e).1 (G.ends e).2)
      (frameWord (ratWord (G.longLeft F J r expanded e)) (ratWord (G.longRight F J r expanded e))) := by
  let u := (G.ends e).1
  let v := (G.ends e).2
  let w := endpointNumbersInput G F J r u v
  cases expanded
  · have hu := Machine.runs_compose _ _ _ _ _ (runs_coordinateInput G F J r u v 0)
      (Machine.runs_chainRank G F J r u)
    have hv := Machine.runs_compose _ _ _ _ _ (runs_coordinateInput G F J r u v 1)
      (Machine.runs_chainRank G F J r v)
    exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hu hv) (Machine.runs_orderNatRatPair _ _)
  · exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _
      (runs_expandedNumber G u v false hT hO) (runs_expandedNumber G u v true hT hO)) (Machine.runs_orderNatRatPair _ _)

noncomputable def Machine.connectorNumber : Machine :=
  let a := (coordinateInput 0).compose (Machine.countPathMask (some 4))
  let b := (coordinateInput 1).compose (Machine.countPathMask (some 4))
  (a.pairOutput b).compose (Machine.orderNatRatPair.compose Machine.takeFramePayload)

theorem Machine.runs_connectorNumber (G : Graph) {F J : Edges G} {r : V G}
    (hO : G.ChainOrder (F ∪ J) r) (f : E G) :
    Machine.connectorNumber.runs (endpointNumbersInput G F J r (G.ends f).1 (G.ends f).2)
      (ratWord (G.connectorIndex (F ∪ J) r J f)) := by
  let u := (G.ends f).1
  let v := (G.ends f).2
  let w := endpointNumbersInput G F J r u v
  let a := G.chainChildRank (F ∪ J) r J u
  let b := G.chainChildRank (F ∪ J) r J v
  have hl := Machine.runs_compose _ _ _ _ _ (runs_coordinateInput G F J r u v 0)
    (Machine.runs_chainChildRank G F J r u)
  have hr := Machine.runs_compose _ _ _ _ _ (runs_coordinateInput G F J r u v 1)
    (Machine.runs_chainChildRank G F J r v)
  have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hl hr)
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_orderNatRatPair a b)
      (Machine.runs_takeFramePayload (ratWord ((min a b : ℕ) : ℚ)) (ratWord ((max a b : ℕ) : ℚ))))
  simpa only [Machine.connectorNumber,G.connectorIndex_eq_max hO subset_union_right f,a,b,Fin.val_zero,Fin.val_one] using h

end WeightedECSS
