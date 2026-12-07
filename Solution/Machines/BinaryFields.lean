module

public import Model
import Solution.Machines.Composition
import Solution.Machines.GraphHeader

/-! Consume a length-prefixed binary field in linear time. -/

public section
set_option autoImplicit false

namespace BoundedWeights

open Function Turing

private abbrev FieldStmt := TM2.Stmt (fun _ : Bool => Bool) Bool (Option Bool)
private abbrev FieldCfg := TM2.Cfg (fun _ : Bool => Bool) Bool (Option Bool)

private def readLength : FieldStmt :=
  .pop false (fun _ b => b)
    (.branch (fun b => b.getD false)
      (.push true (fun _ => true) (.goto fun _ => false))
      (.goto fun _ => true))

private def skipPayload : FieldStmt :=
  .pop true (fun _ b => b)
    (.branch Option.isSome (.pop false (fun _ b => b) (.goto fun _ => true)) .halt)

private abbrev fieldTM : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ := fun _ => Bool
  Λ := Bool
  main := false
  σ := Option Bool
  initialState := none
  m := fun phase => if phase then skipPayload else readLength

private def fieldRegisters (wire count : Word) (k : Bool) : Word := if k then count else wire

private lemma set_wire (w c s : Word) : update (fieldRegisters w c) false s = fieldRegisters s c := by
  funext b
  cases b <;> simp [fieldRegisters]

private lemma set_count (w c s : Word) : update (fieldRegisters w c) true s = fieldRegisters w s := by
  funext b
  cases b <;> simp [fieldRegisters]

private abbrev atPhase (phase : Option Bool) (cache : Option Bool) (w c : Word) : FieldCfg :=
  ⟨phase,cache,fieldRegisters w c⟩

private abbrev step : Option FieldCfg → Option FieldCfg := fun c => c.bind fieldTM.step

private lemma count_true (w c : Word) (cache : Option Bool) :
    step (some (atPhase (some false) cache (true :: w) c)) =
      some (atPhase (some false) (some true) w (true :: c)) := by
  change some (TM2.stepAux readLength cache (fieldRegisters (true :: w) c)) = _
  simp [readLength, TM2.stepAux, fieldRegisters, set_wire, set_count]

private lemma count_stop (w c : Word) (cache : Option Bool) :
    step (some (atPhase (some false) cache (false :: w) c)) =
      some (atPhase (some true) (some false) w c) := by
  change some (TM2.stepAux readLength cache (fieldRegisters (false :: w) c)) = _
  simp [readLength, TM2.stepAux, fieldRegisters, set_wire]

private lemma count_runs (n : ℕ) (w c : Word) (cache : Option Bool) :
    step^[n+1] (some (atPhase (some false) cache (List.replicate n true ++ false :: w) c)) =
      some (atPhase (some true) (some false) w (List.replicate n true ++ c)) := by
  induction n generalizing c cache with
  | zero => exact count_stop w c cache
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change step^[n+1] (step (some (atPhase (some false) cache
      (true :: (List.replicate n true ++ false :: w)) c))) = _
    rw [count_true,ih]
    simp only [List.replicate_succ', List.append_assoc, List.singleton_append]

private lemma skip_head (b : Bool) (w c : Word) (cache : Option Bool) :
    step (some (atPhase (some true) cache (b :: w) (true :: c))) =
      some (atPhase (some true) (some b) w c) := by
  change some (TM2.stepAux skipPayload cache (fieldRegisters (b :: w) (true :: c))) = _
  simp [skipPayload, TM2.stepAux, fieldRegisters, set_wire, set_count]

private lemma skip_end (w : Word) (cache : Option Bool) :
    step (some (atPhase (some true) cache w [])) = some (atPhase none none w []) := by
  change some (TM2.stepAux skipPayload cache (fieldRegisters w [])) = _
  simp [skipPayload, TM2.stepAux, fieldRegisters, set_count]

private lemma skip_runs (bits w : Word) (cache : Option Bool) :
    step^[bits.length+1]
      (some (atPhase (some true) cache (bits ++ w) (List.replicate bits.length true))) =
      some (atPhase none none w []) := by
  induction bits generalizing cache with
  | nil => exact skip_end w cache
  | cons b bits ih =>
    simp only [List.length_cons,List.cons_append,List.replicate_succ]
    rw [Function.iterate_succ_apply,skip_head,ih]

private lemma initial_stacks (w : Word) : initList fieldTM w = atPhase (some false) none w [] := by
  have h : (initList fieldTM w).stk = fieldRegisters w [] := by
    funext b
    cases b <;> rfl
  exact congrArg (fun s : Bool → Word => (⟨some false,none,s⟩ : FieldCfg)) h

private lemma final_stacks (w : Word) : haltList fieldTM w = atPhase none none w [] := by
  have h : (haltList fieldTM w).stk = fieldRegisters w [] := by
    funext b
    cases b <;> rfl
  exact congrArg (fun s : Bool → Word => (⟨none,none,s⟩ : FieldCfg)) h

noncomputable def Machine.dropNatWord : Machine where
  tm := fieldTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  bound := Polynomial.X + 1

/-- The machine consumes both the length header and the binary payload. -/
theorem Machine.runs_dropNatWord (n : ℕ) (tail : Word) :
    Machine.dropNatWord.runs (natWord n ++ tail) tail := by
  let bits := Computability.encodeNat n
  let input := natWord n ++ tail
  refine ⟨⟨⟨(bits.length+1)+(bits.length+1),?_⟩,?_⟩⟩
  · change step^[(bits.length+1)+(bits.length+1)]
      (some (initList fieldTM (input.map (Equiv.refl Bool).symm))) =
      some (haltList fieldTM (tail.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm,Equiv.coe_refl,List.map_id,initial_stacks,final_stacks]
    rw [Function.iterate_add_apply]
    have hread := count_runs bits.length (bits ++ tail) [] none
    rw [List.append_nil] at hread
    have hinput : input = List.replicate bits.length true ++ false :: (bits ++ tail) := by
      simp [input,natWord,bits,List.append_assoc]
    rw [hinput,hread]
    exact skip_runs bits tail (some false)
  · simp only [Machine.dropNatWord,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    simp [natWord,bits]
    omega

/-- Consume the vertex and edge counts, leaving the encoded edge rows. -/
noncomputable def Machine.dropGraphHeader : Machine := Machine.dropUnaryPrefix.compose Machine.dropNatWord

theorem Machine.runs_dropGraphHeader (G : Graph) (suffix : Word) :
    Machine.dropGraphHeader.runs (graphWord G ++ suffix)
      ((List.ofFn fun e => natWord (G.ends e).1.val ++ natWord (G.ends e).2.val ++ ratWord (G.c e)).flatten ++ suffix) := by
  refine Machine.runs_compose _ _ _ _ _ (Machine.runs_dropVertexHeader G suffix) ?_
  simpa only [List.append_assoc] using Machine.runs_dropNatWord G.m _

private abbrev dropFlagTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m := fun _ => .pop () (fun _ _ => ()) .halt

noncomputable def Machine.dropBit : Machine where
  tm := dropFlagTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  bound := 1

theorem Machine.runs_dropBit (b : Bool) (tail : Word) : Machine.dropBit.runs (b :: tail) tail := by
  refine ⟨⟨⟨1,?_⟩,?_⟩⟩
  · have h : (initList dropFlagTM (b :: tail)).stk = fun _ => b :: tail := by
      funext u
      cases u
      rfl
    have h' : (haltList dropFlagTM tail).stk = fun _ => tail := by
      funext u
      cases u
      rfl
    change (fun x => x.bind dropFlagTM.step)^[1]
      (some (initList dropFlagTM ((b :: tail).map (Equiv.refl Bool).symm))) =
      some (haltList dropFlagTM (tail.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm,Equiv.coe_refl,List.map_id,Function.iterate_one,Option.bind_some]
    change some (TM2.stepAux (.pop () (fun _ _ => ()) .halt) () (initList dropFlagTM (b :: tail)).stk) = _
    rw [h]
    have hu : update (fun _ : Unit => b :: tail) () tail = fun _ => tail := by
      funext u
      cases u
      simp
    simp only [TM2.stepAux,List.tail_cons,hu]
    exact congrArg some (congrArg (fun s : Unit → Word => (⟨none,(),s⟩ : dropFlagTM.Cfg)) h'.symm)
  · simp [Machine.dropBit]

/-- Consume the sign, numerator, and denominator of a rational field. -/
noncomputable def Machine.dropRatWord : Machine :=
  Machine.dropBit.compose (Machine.dropNatWord.compose Machine.dropNatWord)

theorem Machine.runs_dropRatWord (q : ℚ) (tail : Word) :
    Machine.dropRatWord.runs (ratWord q ++ tail) tail := by
  have hn := Machine.runs_dropNatWord q.num.natAbs (natWord q.den ++ tail)
  have hd := Machine.runs_dropNatWord q.den tail
  have hp := Machine.runs_compose _ _ _ _ _ hn hd
  simpa only [Machine.dropRatWord,ratWord,List.singleton_append,List.cons_append,List.append_assoc,List.nil_append] using
    Machine.runs_compose _ _ _ _ _ (Machine.runs_dropBit (decide (q < 0)) _) hp

/-- Consume the two endpoint fields and the price in one graph row. -/
noncomputable def Machine.dropEdgeRow : Machine :=
  Machine.dropNatWord.compose (Machine.dropNatWord.compose Machine.dropRatWord)

theorem Machine.runs_dropEdgeRow (G : Graph) (e : E G) (tail : Word) :
    Machine.dropEdgeRow.runs (natWord (G.ends e).1.val ++ natWord (G.ends e).2.val ++ ratWord (G.c e) ++ tail) tail := by
  have hc := Machine.runs_dropRatWord (G.c e) tail
  have hw := Machine.runs_dropNatWord (G.ends e).2.val (ratWord (G.c e) ++ tail)
  have hv := Machine.runs_dropNatWord (G.ends e).1.val
    (natWord (G.ends e).2.val ++ (ratWord (G.c e) ++ tail))
  simpa only [Machine.dropEdgeRow,List.append_assoc] using
    Machine.runs_compose _ _ _ _ _ hv (Machine.runs_compose _ _ _ _ _ hw hc)

end BoundedWeights
