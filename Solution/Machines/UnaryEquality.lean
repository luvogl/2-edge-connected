module

public import Model
public import Solution.Machines.BoundedIndices

/-! Compare two unary fields and emit a single equality bit. -/

public section
set_option autoImplicit false

namespace BoundedWeights

open Function Turing

private inductive Phase
  | read | compare | clearCount | clearTail
  deriving DecidableEq

private instance : Fintype Phase where
  elems := {.read,.compare,.clearCount,.clearTail}
  complete p := by cases p <;> simp

private abbrev Cache := Option Bool × Bool
private abbrev Stmt := TM2.Stmt (fun _ : Bool => Bool) Phase Cache
private abbrev Cfg := TM2.Cfg (fun _ : Bool => Bool) Phase Cache

private def jump (p : Phase) : Stmt := .goto fun _ => p
private def pop (k : Bool) (q : Stmt) : Stmt := .pop k (fun s b => (b,s.2)) q
private def bit (v : Cache) := v.1.getD false
private def present (v : Cache) := v.1.isSome

private def program : Phase → Stmt
  | .read => pop false (.branch bit (.push true (fun _ => true) (jump .read)) (jump .compare))
  | .compare => pop false (.branch bit (pop true (.branch present (jump .compare) (jump .clearTail)))
      (.peek true (fun _ b => (b,b.isNone)) (jump .clearCount)))
  | .clearCount => pop true (.branch present (jump .clearCount) (jump .clearTail))
  | .clearTail => pop false (.branch present (jump .clearTail)
      (.push false Prod.snd (.load (fun _ => (none,false)) .halt)))

private abbrev equalTM : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ := fun _ => Bool
  Λ := Phase
  main := .read
  σ := Cache
  initialState := (none,false)
  m := program

private def registers (wire count : Word) : Bool → Word
  | false => wire
  | true => count

private lemma setWire (w c v : Word) : update (registers w c) false v = registers v c := by
  funext b; cases b <;> rfl
private lemma setCount (w c v : Word) : update (registers w c) true v = registers w v := by
  funext b; cases b <;> rfl

private abbrev atPhase (p : Option Phase) (v : Cache) (w c : Word) : Cfg :=
  ⟨p,v,registers w c⟩
private abbrev run : Option Cfg → Option Cfg := fun c => c.bind equalTM.step

private lemma readRuns (i : ℕ) (w c : Word) (b : Option Bool) :
    run^[i+1] (some (atPhase (some .read) (b,false) (List.replicate i true ++ false :: w) c)) =
      some (atPhase (some .compare) (some false,false) w (List.replicate i true ++ c)) := by
  induction i generalizing c b with
  | zero =>
    change some (TM2.stepAux (program .read) _ _) = _
    simp [program,pop,bit,jump,TM2.stepAux,registers,setWire]
  | succ i ih =>
    let tail := List.replicate i true ++ false :: w
    have h : run (some (atPhase (some .read) (b,false) (true :: tail) c)) =
        some (atPhase (some .read) (some true,false) tail (true :: c)) := by
      change some (TM2.stepAux (program .read) _ _) = _
      simp [program,pop,bit,jump,TM2.stepAux,registers,setWire,setCount]
    rw [iterate_succ_apply]
    change run^[i+1] (run (some (atPhase (some .read) (b,false) (true :: tail) c))) = _
    rw [h,ih,List.replicate_succ',List.append_assoc,List.singleton_append]

private lemma clearTail (w : Word) (v : Cache) :
    run^[w.length+1] (some (atPhase (some .clearTail) v w [])) =
      some (atPhase none (none,false) [v.2] []) := by
  induction w generalizing v with
  | nil =>
    change some (TM2.stepAux (program .clearTail) _ _) = _
    simp [program,pop,present,jump,TM2.stepAux,registers,setWire]
  | cons d w ih =>
    have h : run (some (atPhase (some .clearTail) v (d :: w) [])) =
        some (atPhase (some .clearTail) (some d,v.2) w []) := by
      change some (TM2.stepAux (program .clearTail) _ _) = _
      simp [program,pop,present,jump,TM2.stepAux,registers,setWire]
    rw [List.length_cons,iterate_succ_apply,h,ih]

private lemma clearCount (c w : Word) (v : Cache) :
    run^[c.length+1] (some (atPhase (some .clearCount) v w c)) =
      some (atPhase (some .clearTail) (none,v.2) w []) := by
  induction c generalizing v with
  | nil =>
    change some (TM2.stepAux (program .clearCount) _ _) = _
    simp [program,pop,present,jump,TM2.stepAux,registers,setCount]
  | cons d c ih =>
    have h : run (some (atPhase (some .clearCount) v w (d :: c))) =
        some (atPhase (some .clearCount) (some d,v.2) w c) := by
      change some (TM2.stepAux (program .clearCount) _ _) = _
      simp [program,pop,present,jump,TM2.stepAux,registers,setCount]
    rw [List.length_cons,iterate_succ_apply,h,ih]

private lemma compareRuns (i j : ℕ) (w : Word) (b : Option Bool) :
    ∃ steps ≤ i+j+w.length+3,
      run^[steps] (some (atPhase (some .compare) (b,false) (List.replicate j true ++ false :: w) (List.replicate i true))) =
        some (atPhase none (none,false) [decide (i = j)] []) := by
  induction j generalizing i b with
  | zero =>
    let c := List.replicate i true
    have h : run (some (atPhase (some .compare) (b,false) (false :: w) c)) =
        some (atPhase (some .clearCount) (c.head?,decide (i = 0)) w c) := by
      change some (TM2.stepAux (program .compare) _ _) = _
      have hc : c.head?.isNone = decide (i = 0) := by cases i <;> rfl
      simp [program,pop,bit,jump,TM2.stepAux,setWire,registers,hc]
    refine ⟨(w.length+1)+(i+1)+1,by omega,?_⟩
    rw [iterate_succ_apply]
    change run^[w.length+1+(i+1)] (run (some (atPhase (some .compare) (b,false) (false :: w) c))) = _
    rw [h,iterate_add_apply]
    have ht := clearCount c w (c.head?,decide (i = 0))
    rw [List.length_replicate] at ht
    rw [ht,clearTail]
  | succ j ih =>
    let tail := List.replicate j true ++ false :: w
    cases i with
    | zero =>
      have h : run (some (atPhase (some .compare) (b,false) (true :: tail) [])) =
          some (atPhase (some .clearTail) (none,false) tail []) := by
        change some (TM2.stepAux (program .compare) _ _) = _
        simp [program,pop,bit,present,jump,TM2.stepAux,setWire,setCount,registers]
      refine ⟨tail.length+1+1,by simp [tail]; omega,?_⟩
      rw [iterate_succ_apply]
      change run^[tail.length+1] (run (some (atPhase (some .compare) (b,false) (true :: tail) []))) = _
      rw [h,clearTail]
      rfl
    | succ i =>
      have h : run (some (atPhase (some .compare) (b,false) (true :: tail) (true :: List.replicate i true))) =
          some (atPhase (some .compare) (some true,false) tail (List.replicate i true)) := by
        change some (TM2.stepAux (program .compare) _ _) = _
        simp [program,pop,bit,present,jump,TM2.stepAux,setWire,setCount,registers]
      obtain ⟨k,hk,hr⟩ := ih i (some true)
      refine ⟨k+1,by omega,?_⟩
      rw [iterate_succ_apply]
      change run^[k] (run (some (atPhase (some .compare) (b,false) (true :: tail) (true :: List.replicate i true)))) = _
      rw [h,hr]
      simp

noncomputable def Machine.equalUnaryFields : Machine where
  tm := equalTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  bound := Polynomial.C 2 * Polynomial.X + Polynomial.C 2

theorem Machine.runs_equalUnaryFields (i j : ℕ) (w : Word) :
    Machine.equalUnaryFields.runs (unaryIndexWord i ++ (unaryIndexWord j ++ w)) [decide (i = j)] := by
  let input := unaryIndexWord i ++ (unaryIndexWord j ++ w)
  let out := [decide (i = j)]
  have hi : initList equalTM input = atPhase (some .read) (none,false) input [] := by
    have hs : (initList equalTM input).stk = registers input [] := by funext r; cases r <;> rfl
    exact congrArg (fun S => (⟨some .read,(none,false),S⟩ : Cfg)) hs
  have ho : haltList equalTM out = atPhase none (none,false) out [] := by
    have hs : (haltList equalTM out).stk = registers out [] := by funext r; cases r <;> rfl
    exact congrArg (fun S => (⟨none,(none,false),S⟩ : Cfg)) hs
  obtain ⟨k,hk,h⟩ := compareRuns i j w (some false)
  refine ⟨⟨⟨k+(i+1),?_⟩,?_⟩⟩
  · change run^[k+(i+1)] (some (initList equalTM (input.map (Equiv.refl Bool).symm))) =
      some (haltList equalTM (out.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm,Equiv.coe_refl,List.map_id,hi,ho]
    rw [iterate_add_apply run k (i+1)]
    have hin : input = List.replicate i true ++ false :: (List.replicate j true ++ false :: w) := by
      simp only [input,unaryIndexWord,List.append_assoc,List.singleton_append]
    rw [hin,readRuns,List.append_nil,h]
    rfl
  · change k+(i+1) ≤ (Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval input.length
    simp only [input,unaryIndexWord,List.length_append,List.length_replicate,List.length_singleton,
      Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    omega

end BoundedWeights
