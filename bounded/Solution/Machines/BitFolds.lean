module

public import Model

/-! Fold a word into a finite state and return one bit. -/

public section
set_option autoImplicit false

namespace BoundedWeights

open Function Turing

private abbrev Stmt (S : Type) := TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool × S)
private abbrev Cfg (S : Type) := TM2.Cfg (fun _ : Unit => Bool) Unit (Option Bool × S)

private def program {S : Type} (step : S → Bool → S) (answer : S → Bool) (initial : S) : Stmt S :=
  .pop () (fun v b => (b,v.2)) (.branch (fun v => v.1.isSome)
    (.load (fun v => (none,step v.2 (v.1.getD false))) (.goto fun _ => ()))
    (.push () (fun v => answer v.2) (.load (fun _ => (none,initial)) .halt)))

private abbrev foldTM {S : Type} [Fintype S] (step : S → Bool → S) (answer : S → Bool) (initial : S) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Option Bool × S
  initialState := (none,initial)
  m := fun _ => program step answer initial

private lemma setRegister (w v : Word) : update (fun _ : Unit => w) () v = fun _ => v := by
  funext u
  cases u
  rfl

private abbrev atPhase {S : Type} (p : Option Unit) (s : S) (w : Word) : Cfg S :=
  ⟨p,(none,s),fun _ => w⟩

private abbrev run {S : Type} [Fintype S] (step : S → Bool → S) (answer : S → Bool) (initial : S)
    (c : Option (Cfg S)) : Option (Cfg S) := c.bind (foldTM step answer initial).step

private lemma scan {S : Type} [Fintype S] (step : S → Bool → S) (answer : S → Bool) (initial : S)
    (input : Word) (s : S) :
    (run step answer initial)^[input.length+1] (some (atPhase (some ()) s input)) =
      some (atPhase none initial [answer (input.foldl step s)]) := by
  induction input generalizing s with
  | nil =>
    change some (TM2.stepAux (program step answer initial) _ _) = _
    simp [program,TM2.stepAux,setRegister]
  | cons b input ih =>
    have h : run step answer initial (some (atPhase (some ()) s (b :: input))) =
        some (atPhase (some ()) (step s b) input) := by
      change some (TM2.stepAux (program step answer initial) _ _) = _
      simp [program,TM2.stepAux,setRegister]
    rw [List.length_cons,iterate_succ_apply,h,ih]
    rfl

noncomputable def Machine.foldBits {S : Type} [Fintype S] (step : S → Bool → S) (answer : S → Bool)
    (initial : S) : Machine where
  tm := foldTM step answer initial
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  bound := Polynomial.X + 1

theorem Machine.runs_foldBits {S : Type} [Fintype S] (step : S → Bool → S) (answer : S → Bool)
    (initial : S) (input : Word) :
    (Machine.foldBits step answer initial).runs input [answer (input.foldl step initial)] := by
  let m := foldTM step answer initial
  let output := [answer (input.foldl step initial)]
  have hi : initList m input = atPhase (some ()) initial input := by
    have hs : (initList m input).stk = fun _ => input := by funext k; cases k; rfl
    exact congrArg (fun T => (⟨some (), (none,initial), T⟩ : Cfg S)) hs
  have ho : haltList m output = atPhase none initial output := by
    have hs : (haltList m output).stk = fun _ => output := by funext k; cases k; rfl
    exact congrArg (fun T => (⟨none,(none,initial),T⟩ : Cfg S)) hs
  refine ⟨⟨⟨input.length+1,?_⟩,?_⟩⟩
  · change (run step answer initial)^[input.length+1]
      (some (initList m (input.map (Equiv.refl Bool).symm))) =
      some (haltList m (output.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm,Equiv.coe_refl,List.map_id,hi,ho]
    exact scan step answer initial input initial
  · simp [Machine.foldBits]

noncomputable def Machine.anyBit : Machine := Machine.foldBits (· || ·) id false

theorem Machine.runs_anyBit (input : Word) : Machine.anyBit.runs input [input.any id] := by
  have h (b : Bool) : input.foldl (· || ·) b = (b || input.any id) := by
    induction input generalizing b with
    | nil => simp
    | cons a input ih => simp [List.foldl_cons,ih,Bool.or_assoc]
  simpa only [Machine.anyBit,h,Bool.false_or,id_eq] using Machine.runs_foldBits (· || ·) id false input

noncomputable def Machine.allBits : Machine := Machine.foldBits (· && ·) id true

theorem Machine.runs_allBits (input : Word) : Machine.allBits.runs input [input.all id] := by
  have h (b : Bool) : input.foldl (· && ·) b = (b && input.all id) := by
    induction input generalizing b with
    | nil => simp
    | cons a input ih => simp [List.foldl_cons,ih,Bool.and_assoc]
  simpa only [Machine.allBits,h,Bool.true_and,id_eq] using Machine.runs_foldBits (· && ·) id true input

noncomputable def Machine.firstBit : Machine := Machine.foldBits (fun a : Option Bool => fun b => a.or (some b))
  (fun a => a.getD false) none

theorem Machine.runs_firstBit (b : Bool) (rest : Word) : Machine.firstBit.runs (b :: rest) [b] := by
  have h : rest.foldl (fun a : Option Bool => fun c => a.or (some c)) (some b) = some b := by
    induction rest with
    | nil => rfl
    | cons c rest ih => exact ih
  unfold Machine.firstBit
  have hb := Machine.runs_foldBits (fun a : Option Bool => fun c => a.or (some c)) (fun a => a.getD false) none (b :: rest)
  change (Machine.foldBits (fun a : Option Bool => fun c => a.or (some c)) (fun a => a.getD false) none).runs
    (b :: rest) [(rest.foldl (fun a : Option Bool => fun c => a.or (some c)) (some b)).getD false] at hb
  simpa only [h,Option.getD_some] using hb

end BoundedWeights
