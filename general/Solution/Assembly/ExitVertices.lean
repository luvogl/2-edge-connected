module

public import Solution.Assembly.StateVerifier
import Solution.Machines.MaskExtremes
import Solution.Machines.BitFolds
import Solution.Machines.Conditional
import Solution.Ascending.EligibilityEncoding
import Mathlib.Tactic

/-! Recover the virtual edge's inside endpoints from the exit mask. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Assembly.StateCheck
open Graph Frontier

private abbrev Active := {x : StateCheck // x.a.X.Nonempty}

private def extreme (last : Bool) (x : Active) : E x.val.a.G :=
  if last then x.val.a.X.max' x.property else x.val.a.X.min' x.property

private def extremeQuery (last : Bool) : WordQuery (input ∘ (Subtype.val : Active → StateCheck))
    (fun x => List.replicate (extreme last x).val true) :=
  let raw := WordQuery.id (input ∘ (Subtype.val : Active → StateCheck))
  let X : WordQuery _ (fun x : Active => setWord x.val.a.X) := raw.left.right.right.right.right.left
  X.mapOutput (Machine.maskExtremum last) fun x => by
    obtain ⟨i,hi,hM,hRun⟩ := Machine.runs_maskExtremum last x.val.a.X x.property
    have h : i = extreme last x := by
      cases last
      · change i = x.val.a.X.min' x.property
        exact le_antisymm (hM _ (min'_mem _ x.property)) (min'_le _ _ hi)
      · change i = x.val.a.X.max' x.property
        exact le_antisymm (le_max' _ _ hi) (hM _ (max'_mem _ x.property))
    simpa only [h] using hRun

private def insideQuery (last : Bool) : WordQuery (input ∘ (Subtype.val : Active → StateCheck))
    (fun x => List.replicate (insideEnd x.val.a.G x.val.a.C (extreme last x)).val true) :=
  let raw := WordQuery.id (input ∘ (Subtype.val : Active → StateCheck))
  let graph : WordQuery _ (fun x : Active => graphWord x.val.a.G) := raw.left.left
  let C : WordQuery _ (fun x : Active => setWord x.val.a.C) := raw.left.right.right.right.left
  let ends := (extremeQuery last).endTicks (G := fun x : Active => x.val.a.G) (e := extreme last) graph
  let h := ends.left.maskBit (mask := fun x : Active => x.val.a.C) (i := fun x => (x.val.a.G.ends (extreme last x)).1) C
  (h.choose ends.left ends.right).castOutput fun x => by
    unfold insideEnd
    split <;> simp_all

def virtualEndsQuery : WordQuery input (fun x =>
    frameWord (List.replicate x.virtualEnds.1.val true) (List.replicate x.virtualEnds.2.val true)) := by
  let raw := WordQuery.id input
  let X : WordQuery input (fun x => setWord x.a.X) := raw.left.right.right.right.right.left
  let active := (WordQuery.const input (natWord 0)).compareNat X.maskTicks.natValue
  let yes := (insideQuery false).pair (insideQuery true)
  let no := WordQuery.const input (frameWord [] [])
  refine ⟨active.machine.chooseQuery yes.machine no.machine,fun x => ?_⟩
  apply Machine.runs_chooseQuery _ _ _ (active.runs x)
  · intro hm
    have hX : x.a.X.Nonempty := card_pos.mp (of_decide_eq_true hm)
    have h := yes.runs ⟨x,hX⟩
    simpa only [virtualEnds,FrontierInput.canonicalExits,dite_eq_left hX,extreme,
      Bool.false_eq_true,ite_true,ite_false,Function.comp_apply] using h
  · intro hm
    have hX : ¬ x.a.X.Nonempty := fun h => of_decide_eq_false hm h.card_pos
    simpa only [virtualEnds,FrontierInput.canonicalExits,dite_eq_right hX,Fin.val_mk,List.replicate_zero]
      using no.runs x

end WeightedECSS.Assembly.StateCheck
