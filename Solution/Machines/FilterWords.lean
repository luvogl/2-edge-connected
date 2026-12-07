module

public import Model
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.WordTransforms

/-! Keep or discard a complete payload according to a Boolean query. -/

public section
set_option autoImplicit false

namespace BoundedWeights

open Function Turing

private abbrev Stmt := TM2.Stmt (fun _ : Unit => Bool) Bool (Option Bool)
private abbrev Cfg := TM2.Cfg (fun _ : Unit => Bool) Bool (Option Bool)

private def program : Bool → Stmt
  | false => .pop () (fun _ b => b)
      (.branch (fun b => b.getD false) (.load (fun _ => none) .halt) (.goto fun _ => true))
  | true => .pop () (fun _ b => b) (.branch Option.isSome (.goto fun _ => true) .halt)

private abbrev filterTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Bool
  main := false
  σ := Option Bool
  initialState := none
  m := program

private lemma setStack (w v : Word) : update (fun _ : Unit => w) () v = fun _ => v := by
  funext u
  cases u
  rfl

private abbrev atPhase (p : Option Bool) (b : Option Bool) (w : Word) : Cfg :=
  ⟨p,b,fun _ => w⟩

private abbrev run : Option Cfg → Option Cfg := fun c => c.bind filterTM.step

private lemma discard (w : Word) (b : Option Bool) :
    run^[w.length+1] (some (atPhase (some true) b w)) = some (atPhase none none []) := by
  induction w generalizing b with
  | nil =>
    change some (TM2.stepAux (program true) _ _) = _
    simp [program,TM2.stepAux]
  | cons d w ih =>
    have h : run (some (atPhase (some true) b (d :: w))) = some (atPhase (some true) (some d) w) := by
      change some (TM2.stepAux (program true) _ _) = _
      simp [program,TM2.stepAux,setStack]
    rw [List.length_cons,iterate_succ_apply,h,ih]

noncomputable def Machine.keepWhenBit : Machine where
  tm := filterTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  bound := Polynomial.X + 1

theorem Machine.runs_keepWhenBit (b : Bool) (w : Word) :
    Machine.keepWhenBit.runs (b :: w) (if b then w else []) := by
  let steps := if b then 1 else w.length+1+1
  let out := if b then w else []
  have hi : initList filterTM (b :: w) = atPhase (some false) none (b :: w) := by
    have hs : (initList filterTM (b :: w)).stk = fun _ => b :: w := by funext u; cases u; rfl
    exact congrArg (fun S => (⟨some false,none,S⟩ : Cfg)) hs
  have ho : haltList filterTM out = atPhase none none out := by
    have hs : (haltList filterTM out).stk = fun _ => out := by funext u; cases u; rfl
    exact congrArg (fun S => (⟨none,none,S⟩ : Cfg)) hs
  refine ⟨⟨⟨steps,?_⟩,?_⟩⟩
  · change run^[steps] (some (initList filterTM ((b :: w).map (Equiv.refl Bool).symm))) =
      some (haltList filterTM (out.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm,Equiv.coe_refl,List.map_id,hi,ho,steps,out]
    cases b
    · change run^[w.length+1+1] (some (atPhase (some false) none (false :: w))) = some (atPhase none none [])
      have h : run (some (atPhase (some false) none (false :: w))) = some (atPhase (some true) (some false) w) := by
        change some (TM2.stepAux (program false) _ _) = _
        simp [program,TM2.stepAux,setStack]
      rw [iterate_succ_apply,h]
      exact discard w (some false)
    · change some (TM2.stepAux (program false) _ _) = _
      simp [program,TM2.stepAux,setStack]
      rfl
  · cases b <;> simp [Machine.keepWhenBit,steps]

/-- Keep a mask exactly when it contains a true bit. -/
noncomputable def Machine.keepNonemptyMask : Machine :=
  (Machine.anyBit.concatOutput Machine.identityWord).compose Machine.keepWhenBit

theorem Machine.runs_keepNonemptyMask (mask : Word) :
    Machine.keepNonemptyMask.runs mask (if mask.any id then mask else []) :=
  Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ _ _ _ (Machine.runs_anyBit mask)
    (Machine.runs_identityWord mask)) (Machine.runs_keepWhenBit (mask.any id) mask)

end BoundedWeights
