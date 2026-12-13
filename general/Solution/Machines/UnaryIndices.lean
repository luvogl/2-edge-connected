module

public import Solution.Machines.Batch
public import Solution.Machines.BoundedIndices
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! Produce the sequence of unary indices below a unary count. -/

public section
set_option autoImplicit false

namespace WeightedECSS

open Function Turing

private inductive Register
  | wire | index | saved | out
  deriving DecidableEq

private instance : Fintype Register where
  elems := {.wire,.index,.saved,.out}
  complete k := by cases k <;> simp

private inductive Phase
  | next | length | write | clear | finish
  deriving DecidableEq

private instance : Fintype Phase where
  elems := {.next,.length,.write,.clear,.finish}
  complete p := by cases p <;> simp

private abbrev Stmt := TM2.Stmt (fun _ : Register => Bool) Phase (Option Bool)
private abbrev Cfg := TM2.Cfg (fun _ : Register => Bool) Phase (Option Bool)

private def jump (p : Phase) : Stmt := .goto fun _ => p
private def pop (k : Register) (q : Stmt) : Stmt := .pop k (fun _ b => b) q

private def program : Phase → Stmt
  | .next => pop .wire (.branch Option.isSome
      (.push .out (fun _ => true) (jump .length))
      (jump .clear))
  | .length => pop .index (.branch Option.isSome
      (.push .saved (fun _ => true) (.push .out (fun _ => true) (jump .length)))
      (.push .out (fun _ => false) (jump .write)))
  | .write => pop .saved (.branch Option.isSome
      (.push .index (fun _ => true) (.push .out (fun _ => true) (jump .write)))
      (.push .index (fun _ => true) (.push .out (fun _ => false) (jump .next))))
  | .clear => pop .index (.branch Option.isSome (jump .clear) (jump .finish))
  | .finish => pop .out (.branch Option.isSome (.push .wire (fun b => b.getD false) (jump .finish)) .halt)

private abbrev indexTM : FinTM2 where
  K := Register
  k₀ := .wire
  k₁ := .wire
  Γ := fun _ => Bool
  Λ := Phase
  main := .next
  σ := Option Bool
  initialState := none
  m := program

private def registers (wire index saved out : Word) : Register → Word
  | .wire => wire
  | .index => index
  | .saved => saved
  | .out => out

private lemma setWire (w i s o v : Word) : update (registers w i s o) .wire v = registers v i s o := by
  funext r; cases r <;> rfl
private lemma setIndex (w i s o v : Word) : update (registers w i s o) .index v = registers w v s o := by
  funext r; cases r <;> rfl
private lemma setSaved (w i s o v : Word) : update (registers w i s o) .saved v = registers w i v o := by
  funext r; cases r <;> rfl
private lemma setOut (w i s o v : Word) : update (registers w i s o) .out v = registers w i s v := by
  funext r; cases r <;> rfl

private abbrev atPhase (p : Option Phase) (b : Option Bool) (w i s o : Word) : Cfg :=
  ⟨p,b,registers w i s o⟩
private abbrev run : Option Cfg → Option Cfg := fun c => c.bind indexTM.step

private lemma writeLength (i : ℕ) (w s o : Word) (b : Option Bool) :
    run^[i+1] (some (atPhase (some .length) b w (List.replicate i true) s o)) =
      some (atPhase (some .write) none w [] (List.replicate i true ++ s) (false :: (List.replicate i true ++ o))) := by
  induction i generalizing s o b with
  | zero =>
    change some (TM2.stepAux (program .length) _ _) = _
    simp [program,pop,jump,TM2.stepAux,registers,setIndex,setOut]
  | succ i ih =>
    have h : run (some (atPhase (some .length) b w (true :: List.replicate i true) s o)) =
        some (atPhase (some .length) (some true) w (List.replicate i true) (true :: s) (true :: o)) := by
      change some (TM2.stepAux (program .length) _ _) = _
      simp [program,pop,jump,TM2.stepAux,registers,setIndex,setOut,setSaved]
    rw [iterate_succ_apply]
    change run^[i+1] (run (some (atPhase (some .length) b w (true :: List.replicate i true) s o))) = _
    rw [h,ih,List.replicate_succ',List.append_assoc,List.singleton_append,List.append_assoc,List.singleton_append]

private lemma writeIndex (i : ℕ) (w j o : Word) (b : Option Bool) :
    run^[i+1] (some (atPhase (some .write) b w j (List.replicate i true) o)) =
      some (atPhase (some .next) none w (true :: (List.replicate i true ++ j)) [] (false :: (List.replicate i true ++ o))) := by
  induction i generalizing j o b with
  | zero =>
    change some (TM2.stepAux (program .write) _ _) = _
    simp [program,pop,jump,TM2.stepAux,registers,setSaved,setIndex,setOut]
  | succ i ih =>
    have h : run (some (atPhase (some .write) b w j (true :: List.replicate i true) o)) =
        some (atPhase (some .write) (some true) w (true :: j) (List.replicate i true) (true :: o)) := by
      change some (TM2.stepAux (program .write) _ _) = _
      simp [program,pop,jump,TM2.stepAux,registers,setSaved,setIndex,setOut]
    rw [iterate_succ_apply]
    change run^[i+1] (run (some (atPhase (some .write) b w j (true :: List.replicate i true) o))) = _
    rw [h,ih,List.replicate_succ',List.append_assoc,List.singleton_append,List.append_assoc,List.singleton_append]

private lemma emitIndex (i : ℕ) (w o : Word) (b : Option Bool) :
    run^[2*i+3] (some (atPhase (some .next) b (true :: w) (List.replicate i true) [] o)) =
      some (atPhase (some .next) none w (List.replicate (i+1) true) []
        ((batchEntryWord (unaryIndexWord i)).reverse ++ o)) := by
  have h : run (some (atPhase (some .next) b (true :: w) (List.replicate i true) [] o)) =
      some (atPhase (some .length) (some true) w (List.replicate i true) [] (true :: o)) := by
    change some (TM2.stepAux (program .next) _ _) = _
    simp [program,pop,jump,TM2.stepAux,registers,setWire,setOut]
  rw [show 2*i+3 = (i+1+(i+1))+1 by omega,iterate_succ_apply,h,iterate_add_apply,writeLength,
    List.append_nil,writeIndex,List.append_nil]
  simp only [batchEntryWord,unaryIndexWord,List.length_append,List.length_replicate,List.length_singleton,
    List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.reverse_replicate,List.replicate_succ',
    List.append_assoc,List.cons_append]
  have hr : List.replicate i true ++ [true] = true :: List.replicate i true := by
    rw [← List.replicate_succ',List.replicate_succ]
  have ho : List.replicate i true ++ true :: o = true :: (List.replicate i true ++ o) := by
    rw [← List.singleton_append,← List.append_assoc,hr,List.cons_append]
  rw [hr,ho]

private def emitSteps (i j : ℕ) : ℕ :=
  ((List.range' i j).map fun k => 2*k+3).sum

private lemma emitAll (i j : ℕ) (out : Word) (b : Option Bool) :
    run^[emitSteps i j+1] (some (atPhase (some .next) b (List.replicate j true) (List.replicate i true) [] out)) =
      some (atPhase (some .clear) none [] (List.replicate (i+j) true) []
        ((wordBatch ((List.range' i j).map unaryIndexWord)).reverse ++ out)) := by
  induction j generalizing i out b with
  | zero =>
    change some (TM2.stepAux (program .next) _ _) = _
    simp [program,pop,jump,TM2.stepAux,registers,setWire,wordBatch]
  | succ j ih =>
    have ht : emitSteps i (j+1)+1 = (emitSteps (i+1) j+1)+(2*i+3) := by
      simp only [emitSteps,List.range'_succ,List.map_cons,List.sum_cons]
      omega
    rw [ht,iterate_add_apply,List.replicate_succ,emitIndex,ih]
    simp [wordBatch,List.range'_succ,List.reverse_append,List.append_assoc,Nat.add_comm i 1,Nat.add_assoc]
    rw [show 1+(i+j) = i+(j+1) by omega]

private lemma clearIndex (i : ℕ) (o : Word) (b : Option Bool) :
    run^[i+1] (some (atPhase (some .clear) b [] (List.replicate i true) [] o)) =
      some (atPhase (some .finish) none [] [] [] o) := by
  induction i generalizing b with
  | zero =>
    change some (TM2.stepAux (program .clear) _ _) = _
    simp [program,pop,jump,TM2.stepAux,registers,setIndex]
  | succ i ih =>
    have h : run (some (atPhase (some .clear) b [] (true :: List.replicate i true) [] o)) =
        some (atPhase (some .clear) (some true) [] (List.replicate i true) [] o) := by
      change some (TM2.stepAux (program .clear) _ _) = _
      simp [program,pop,jump,TM2.stepAux,registers,setIndex]
    rw [iterate_succ_apply]
    change run^[i+1] (run (some (atPhase (some .clear) b [] (true :: List.replicate i true) [] o))) = _
    rw [h,ih]

private lemma finish (o w : Word) (b : Option Bool) :
    run^[o.length+1] (some (atPhase (some .finish) b w [] [] o)) =
      some (atPhase none none (o.reverse ++ w) [] [] []) := by
  induction o generalizing w b with
  | nil =>
    change some (TM2.stepAux (program .finish) _ _) = _
    simp [program,pop,jump,TM2.stepAux,registers,setOut]
  | cons d o ih =>
    have h : run (some (atPhase (some .finish) b w [] [] (d :: o))) =
        some (atPhase (some .finish) (some d) (d :: w) [] [] o) := by
      change some (TM2.stepAux (program .finish) _ _) = _
      simp [program,pop,jump,TM2.stepAux,registers,setWire,setOut]
    rw [List.length_cons,iterate_succ_apply,h,ih]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

private lemma emitSteps_le (i j : ℕ) : emitSteps i j ≤ j*(2*(i+j)+3) := by
  unfold emitSteps
  calc
    _ ≤ ((List.range' i j).map fun _ => 2*(i+j)+3).sum := List.sum_le_sum fun k hk => by
      have h := List.mem_range'_1.mp hk
      omega
    _ = _ := by simp

private lemma output_length (i j : ℕ) : (wordBatch ((List.range' i j).map unaryIndexWord)).length = emitSteps i j := by
  unfold emitSteps wordBatch
  rw [List.length_flatMap,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_def,batch_entry_word_length,unaryIndexWord,List.length_append,List.length_replicate,List.length_singleton]
  omega

/-- Turn a unary count into one length-prefixed record per index. -/
noncomputable def Machine.listUnaryIndices : Machine where
  tm := indexTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  bound := Polynomial.C 4 * Polynomial.X^2 + Polynomial.C 7 * Polynomial.X + Polynomial.C 3

theorem Machine.runs_listUnaryIndices (n : ℕ) :
    Machine.listUnaryIndices.runs (List.replicate n true) (wordBatch ((List.range n).map unaryIndexWord)) := by
  rw [List.range_eq_range']
  let input := List.replicate n true
  let output := wordBatch ((List.range' 0 n).map unaryIndexWord)
  let steps := (output.length+1)+((n+1)+(emitSteps 0 n+1))
  have hi : initList indexTM input = atPhase (some .next) none input [] [] [] := by
    have hs : (initList indexTM input).stk = registers input [] [] [] := by funext k; cases k <;> rfl
    exact congrArg (fun S => (⟨some .next,none,S⟩ : Cfg)) hs
  have ho : haltList indexTM output = atPhase none none output [] [] [] := by
    have hs : (haltList indexTM output).stk = registers output [] [] [] := by funext k; cases k <;> rfl
    exact congrArg (fun S => (⟨none,none,S⟩ : Cfg)) hs
  refine ⟨⟨⟨steps,?_⟩,?_⟩⟩
  · change run^[steps] (some (initList indexTM (input.map (Equiv.refl Bool).symm))) =
      some (haltList indexTM (output.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm,Equiv.coe_refl,List.map_id,hi,ho,steps]
    have hp := emitAll 0 n [] none
    simp only [List.replicate_zero,Nat.zero_add,List.append_nil] at hp
    rw [iterate_add_apply run (output.length+1),iterate_add_apply run (n+1),hp,clearIndex]
    have h := finish output.reverse [] none
    simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h
    exact h
  · have h := emitSteps_le 0 n
    simp only [Nat.zero_add,Nat.mul_add, ← Nat.mul_assoc] at h
    simp only [Machine.listUnaryIndices,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      Polynomial.eval_pow,List.length_replicate]
    change steps ≤ 4*n^2+7*n+3
    dsimp only [steps,output]
    rw [output_length]
    nlinarith

end WeightedECSS
