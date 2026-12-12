module

public import Model
public import Solution.Machines.Framing
import Solution.Machines.Composition

/-! Reverse a word, writing a fixed word for each symbol. -/

public section
set_option autoImplicit false

namespace BoundedWeights

open Function Turing

private abbrev Stmt := TM2.Stmt (fun _ : Bool => Bool) Bool (Option Bool)
private abbrev Cfg := TM2.Cfg (fun _ : Bool => Bool) Bool (Option Bool)

private def pushWord (w : Word) (q : Stmt) : Stmt :=
  w.foldl (fun next b => .push true (fun _ => b) next) q

private def registers (wire out : Word) : Bool → Word
  | false => wire
  | true => out

private lemma setWire (w o v : Word) : update (registers w o) false v = registers v o := by
  funext k; cases k <;> rfl

private lemma setOut (w o v : Word) : update (registers w o) true v = registers w v := by
  funext k; cases k <;> rfl

private lemma pushWord_runs (p w o : Word) (q : Stmt) (cache : Option Bool) :
    TM2.stepAux (pushWord p q) cache (registers w o) = TM2.stepAux q cache (registers w (p ++ o)) := by
  induction p using List.reverseRecOn generalizing o with
  | nil => rfl
  | append_singleton p b ih =>
    simp only [pushWord,List.foldl_append,List.foldl_cons,List.foldl_nil,TM2.stepAux,setOut]
    simpa only [pushWord,List.append_assoc,List.singleton_append,registers] using ih (b :: o)

private def program (f : Bool → Word) (tail : Word) : Bool → Stmt
  | false => pushWord tail (.goto fun _ => true)
  | true => .pop false (fun _ b => b) (.branch Option.isSome
      (.branch (fun b => b.getD false)
        (pushWord (f true) (.goto fun _ => true)) (pushWord (f false) (.goto fun _ => true))) .halt)

private abbrev reverseTM (f : Bool → Word) (tail : Word) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Bool
  Λ := Bool
  main := false
  σ := Option Bool
  initialState := none
  m := program f tail

private abbrev atPhase (p : Option Bool) (cache : Option Bool) (w o : Word) : Cfg :=
  ⟨p,cache,registers w o⟩

private abbrev run (f : Bool → Word) (tail : Word) : Option Cfg → Option Cfg :=
  fun c => c.bind (reverseTM f tail).step

private lemma scan (f : Bool → Word) (tail input out : Word) (cache : Option Bool) :
    (run f tail)^[input.length+1] (some (atPhase (some true) cache input out)) =
      some (atPhase none none [] (input.reverse.flatMap f ++ out)) := by
  induction input generalizing out cache with
  | nil =>
    change some (TM2.stepAux (program f tail true) _ _) = _
    simp [program,TM2.stepAux,registers,setWire]
  | cons b input ih =>
    have hs : run f tail (some (atPhase (some true) cache (b :: input) out)) =
        some (atPhase (some true) (some b) input (f b ++ out)) := by
      change some (TM2.stepAux (program f tail true) _ _) = _
      cases b <;> simp [program,TM2.stepAux,registers,setWire,pushWord_runs]
    rw [List.length_cons,iterate_succ_apply,hs,ih]
    simp [List.reverse_cons,List.flatMap_append,List.append_assoc]

/-- The emitted word for a bit is fixed in the finite transition program. -/
noncomputable def Machine.reverseMapped (f : Bool → Word) (tail : Word) : Machine where
  tm := reverseTM f tail
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  bound := Polynomial.X + Polynomial.C 2

theorem Machine.runs_reverseMapped (f : Bool → Word) (tail input : Word) :
    (Machine.reverseMapped f tail).runs input (input.reverse.flatMap f ++ tail) := by
  let output := input.reverse.flatMap f ++ tail
  have hi : initList (reverseTM f tail) input = atPhase (some false) none input [] := by
    have hs : (initList (reverseTM f tail) input).stk = registers input [] := by funext k; cases k <;> rfl
    exact congrArg (fun S => (⟨some false,none,S⟩ : Cfg)) hs
  have ho : haltList (reverseTM f tail) output = atPhase none none [] output := by
    have hs : (haltList (reverseTM f tail) output).stk = registers [] output := by funext k; cases k <;> rfl
    exact congrArg (fun S => (⟨none,none,S⟩ : Cfg)) hs
  have hs : run f tail (some (atPhase (some false) none input [])) =
      some (atPhase (some true) none input tail) := by
    change some (TM2.stepAux (program f tail false) _ _) = _
    simp [program,pushWord_runs,TM2.stepAux]
  refine ⟨⟨⟨input.length+1+1,?_⟩,?_⟩⟩
  · change (run f tail)^[input.length+1+1] (some (initList (reverseTM f tail) (input.map (Equiv.refl Bool).symm))) =
      some (haltList (reverseTM f tail) (output.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm,Equiv.coe_refl,List.map_id,hi,ho,iterate_succ_apply,hs]
    exact scan f tail input tail none
  · simp [Machine.reverseMapped]

/-- Reverse the input and append a fixed suffix. -/
noncomputable def Machine.reverseAppend (tail : Word) : Machine := Machine.reverseMapped (fun b => [b]) tail

theorem Machine.runs_reverseAppend (tail input : Word) :
    (Machine.reverseAppend tail).runs input (input.reverse ++ tail) := by
  simpa [Machine.reverseAppend,List.flatMap_singleton] using Machine.runs_reverseMapped (fun b => [b]) tail input

/-- Apply a fixed substitution in input order. -/
noncomputable def Machine.mapWord (f : Bool → Word) (tail : Word) : Machine :=
  (Machine.reverseAppend []).compose (Machine.reverseMapped f tail)

theorem Machine.runs_mapWord (f : Bool → Word) (tail input : Word) :
    (Machine.mapWord f tail).runs input (input.flatMap f ++ tail) := by
  have h := Machine.runs_reverseAppend [] input
  rw [List.append_nil] at h
  have h' := Machine.runs_reverseMapped f tail input.reverse
  rw [List.reverse_reverse] at h'
  exact Machine.runs_compose _ _ _ _ _ h h'

noncomputable def Machine.identityWord : Machine := Machine.mapWord (fun b => [b]) []

theorem Machine.runs_identityWord (input : Word) : Machine.identityWord.runs input input := by
  simpa only [Machine.identityWord,List.flatMap_singleton',List.append_nil] using
    Machine.runs_mapWord (fun b => [b]) [] input

/-- Return a framed copy of the word with an empty payload. -/
noncomputable def Machine.frameEntry : Machine := (Machine.reverseMapped (fun _ => []) []).retainInput

theorem Machine.runs_frameEntry (input : Word) : Machine.frameEntry.runs input (frameWord input []) := by
  have h := Machine.runs_reverseMapped (fun _ => []) [] input
  have hnil : input.reverse.flatMap (fun _ => ([] : Word)) = [] := List.flatMap_eq_nil_iff.mpr (by simp)
  rw [hnil,List.nil_append] at h
  exact Machine.runs_retainInput _ h

end BoundedWeights
