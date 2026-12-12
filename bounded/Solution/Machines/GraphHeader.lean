module

public import Model

/-! Read past the unary vertex header of an input word.

The stack scanner is adapted from `forest-augmentation/Solution/Machines/WordOperations.lean`
at revision `ff10561`.
-/

public section
set_option autoImplicit false

namespace BoundedWeights

open Function Turing

private theorem unit_stack_update (xs ys : Word) : update (fun _ : Unit => xs) () ys = fun _ => ys := by
  funext u
  cases u
  rfl

private abbrev StripPrefixStmt := TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool)
private abbrev StripPrefixCfg := TM2.Cfg (fun _ : Unit => Bool) Unit (Option Bool)

private def stripPrefixStmt : StripPrefixStmt :=
  .pop () (fun _ b => b)
    (.branch (fun b => b.getD false) (.goto fun _ => ()) (.load (fun _ => none) .halt))

private abbrev stripPrefixTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m := fun _ => stripPrefixStmt

private abbrev stripPrefixAt (label : Option Unit) (cache : Option Bool) (w : Word) : StripPrefixCfg :=
  ⟨label, cache, fun _ => w⟩

private abbrev stripPrefixRun : Option StripPrefixCfg → Option StripPrefixCfg :=
  fun c => c.bind stripPrefixTM.step

private theorem strip_prefix_true (w : Word) (cache : Option Bool) :
    stripPrefixTM.step (stripPrefixAt (some ()) cache (true :: w)) =
      some (stripPrefixAt (some ()) (some true) w) := by
  change some (TM2.stepAux stripPrefixStmt cache (fun _ => true :: w)) = _
  simp only [stripPrefixStmt, TM2.stepAux, List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true,
    unit_stack_update]

private theorem strip_prefix_false (w : Word) (cache : Option Bool) :
    stripPrefixTM.step (stripPrefixAt (some ()) cache (false :: w)) =
      some (stripPrefixAt none none w) := by
  change some (TM2.stepAux stripPrefixStmt cache (fun _ => false :: w)) = _
  simp only [stripPrefixStmt, TM2.stepAux, List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false,
    unit_stack_update]

private theorem strip_prefix_runs (n : ℕ) (w : Word) (cache : Option Bool) :
    stripPrefixRun^[n + 1] (some (stripPrefixAt (some ()) cache (List.replicate n true ++ false :: w))) =
      some (stripPrefixAt none none w) := by
  induction n generalizing cache with
  | zero => exact strip_prefix_false w cache
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change stripPrefixRun^[n + 1]
      (stripPrefixTM.step (stripPrefixAt (some ()) cache (true :: (List.replicate n true ++ false :: w)))) = _
    rw [strip_prefix_true]
    exact ih (some true)

noncomputable def Machine.dropUnaryPrefix : Machine where
  tm := stripPrefixTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  bound := Polynomial.X

/-- The scanner consumes all leading `true` symbols and the `false` delimiter. -/
theorem Machine.runs_dropUnaryPrefix (n : ℕ) (tail : Word) :
    Machine.dropUnaryPrefix.runs (List.replicate n true ++ false :: tail) tail := by
  let input := List.replicate n true ++ false :: tail
  refine ⟨⟨⟨n + 1, ?_⟩, ?_⟩⟩
  · have hi : initList stripPrefixTM input = stripPrefixAt (some ()) none input := by
      have hs : (initList stripPrefixTM input).stk = fun _ => input := by funext u; cases u; rfl
      exact congrArg (fun S => (⟨some (), none, S⟩ : StripPrefixCfg)) hs
    have ho : haltList stripPrefixTM tail = stripPrefixAt none none tail := by
      have hs : (haltList stripPrefixTM tail).stk = fun _ => tail := by funext u; cases u; rfl
      exact congrArg (fun S => (⟨none, none, S⟩ : StripPrefixCfg)) hs
    change stripPrefixRun^[n+1] (some (initList stripPrefixTM (input.map (Equiv.refl Bool).symm))) =
      some (haltList stripPrefixTM (tail.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, hi, ho]
    exact strip_prefix_runs n tail none
  · simp only [Machine.dropUnaryPrefix, Polynomial.eval_X, List.length_append, List.length_replicate,
      List.length_cons]
    omega

/-- In a concatenated graph input, the edge count is the first field after the vertex header. -/
theorem Machine.runs_dropVertexHeader (G : Graph) (suffix : Word) :
    Machine.dropUnaryPrefix.runs (graphWord G ++ suffix)
      (natWord G.m ++ (List.ofFn fun e =>
        natWord (G.ends e).1.val ++ natWord (G.ends e).2.val ++ ratWord (G.c e)).flatten ++ suffix) := by
  simpa only [graphWord, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
    Machine.runs_dropUnaryPrefix G.n (natWord G.m ++ (List.ofFn fun e =>
      natWord (G.ends e).1.val ++ natWord (G.ends e).2.val ++ ratWord (G.c e)).flatten ++ suffix)

private abbrev TakePrefixStmt := TM2.Stmt (fun _ : Bool => Bool) Bool (Option Bool)
private abbrev TakePrefixCfg := TM2.Cfg (fun _ : Bool => Bool) Bool (Option Bool)

private def takePrefixStmt : Bool → TakePrefixStmt
  | false => .pop false (fun _ b => b)
      (.branch (fun b => b.getD false) (.push true (fun _ => true) (.goto fun _ => false))
        (.goto fun _ => true))
  | true => .pop false (fun _ b => b) (.branch Option.isSome (.goto fun _ => true) .halt)

private abbrev takePrefixTM : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Bool
  Λ := Bool
  main := false
  σ := Option Bool
  initialState := none
  m := takePrefixStmt

private def prefixStacks (input output : Word) : Bool → Word
  | false => input
  | true => output

private lemma prefix_set_input (input output w : Word) :
    update (prefixStacks input output) false w = prefixStacks w output := by
  funext k
  cases k <;> rfl

private lemma prefix_set_output (input output w : Word) :
    update (prefixStacks input output) true w = prefixStacks input w := by
  funext k
  cases k <;> rfl

private abbrev prefixAt (p : Option Bool) (cache : Option Bool) (input output : Word) : TakePrefixCfg :=
  ⟨p,cache,prefixStacks input output⟩

private abbrev takePrefixRun : Option TakePrefixCfg → Option TakePrefixCfg :=
  fun c => c.bind takePrefixTM.step

private lemma take_prefix_read (n : ℕ) (tail output : Word) (cache : Option Bool) :
    takePrefixRun^[n+1] (some (prefixAt (some false) cache (List.replicate n true ++ false :: tail) output)) =
      some (prefixAt (some true) (some false) tail (List.replicate n true ++ output)) := by
  induction n generalizing output cache with
  | zero =>
    change some (TM2.stepAux (takePrefixStmt false) cache (prefixStacks (false :: tail) output)) = _
    simp [takePrefixStmt,TM2.stepAux,prefixStacks,prefix_set_input]
  | succ n ih =>
    let tail' := List.replicate n true ++ false :: tail
    have hs : takePrefixRun (some (prefixAt (some false) cache (true :: tail') output)) =
        some (prefixAt (some false) (some true) tail' (true :: output)) := by
      change some (TM2.stepAux (takePrefixStmt false) cache (prefixStacks (true :: tail') output)) = _
      simp [takePrefixStmt,TM2.stepAux,prefixStacks,prefix_set_input,prefix_set_output]
    change takePrefixRun^[n+1] (takePrefixRun (some (prefixAt (some false) cache (true :: tail') output))) = _
    rw [hs,List.replicate_succ',List.append_assoc,List.singleton_append]
    exact ih (true :: output) (some true)

private lemma take_prefix_clear (tail output : Word) (cache : Option Bool) :
    takePrefixRun^[tail.length+1] (some (prefixAt (some true) cache tail output)) =
      some (prefixAt none none [] output) := by
  induction tail generalizing cache with
  | nil =>
    change some (TM2.stepAux (takePrefixStmt true) cache (prefixStacks [] output)) = _
    simp [takePrefixStmt,TM2.stepAux,prefixStacks,prefix_set_input]
  | cons b tail ih =>
    have hs : takePrefixRun (some (prefixAt (some true) cache (b :: tail) output)) =
        some (prefixAt (some true) (some b) tail output) := by
      change some (TM2.stepAux (takePrefixStmt true) cache (prefixStacks (b :: tail) output)) = _
      simp [takePrefixStmt,TM2.stepAux,prefixStacks,prefix_set_input]
    rw [List.length_cons,Function.iterate_succ_apply,hs,ih]

/-- Read the unary count, dropping the delimiter and any remaining input. -/
noncomputable def Machine.takeUnaryPrefix : Machine where
  tm := takePrefixTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  bound := Polynomial.X + 1

theorem Machine.runs_takeUnaryPrefix (n : ℕ) (tail : Word) :
    Machine.takeUnaryPrefix.runs (List.replicate n true ++ false :: tail) (List.replicate n true) := by
  let input := List.replicate n true ++ false :: tail
  let output := List.replicate n true
  refine ⟨⟨⟨tail.length+1+(n+1),?_⟩,?_⟩⟩
  · have hi : initList takePrefixTM input = prefixAt (some false) none input [] := by
      have hs : (initList takePrefixTM input).stk = prefixStacks input [] := by funext k; cases k <;> rfl
      exact congrArg (fun S => (⟨some false,none,S⟩ : TakePrefixCfg)) hs
    have ho : haltList takePrefixTM output = prefixAt none none [] output := by
      have hs : (haltList takePrefixTM output).stk = prefixStacks [] output := by funext k; cases k <;> rfl
      exact congrArg (fun S => (⟨none,none,S⟩ : TakePrefixCfg)) hs
    change takePrefixRun^[tail.length+1+(n+1)] (some (initList takePrefixTM (input.map (Equiv.refl Bool).symm))) =
      some (haltList takePrefixTM (output.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm,Equiv.coe_refl,List.map_id,hi,ho,Function.iterate_add_apply]
    have hread := take_prefix_read n tail [] none
    rw [List.append_nil] at hread
    change takePrefixRun^[tail.length+1] (takePrefixRun^[n+1]
      (some (prefixAt (some false) none (List.replicate n true ++ false :: tail) []))) = _
    rw [hread]
    exact take_prefix_clear tail output (some false)
  · simp only [Machine.takeUnaryPrefix,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
      List.length_append,List.length_replicate,List.length_cons]
    omega

end BoundedWeights
