module

public import Model
import Solution.Machines.BoundedIndices
import Solution.Machines.Composition
import Solution.Machines.GraphHeader

/-! Scan the edge table and preserve the word following a graph encoding. -/

public section
set_option autoImplicit false

namespace BoundedWeights

open Function Turing

private abbrev EdgeRow := ℕ × ℕ × ℚ

private def edgeRowWord (r : EdgeRow) : Word :=
  natWord r.1 ++ natWord r.2.1 ++ ratWord r.2.2

private inductive Register
  | wire | width | left
  deriving DecidableEq

private instance : Fintype Register where
  elems := {.wire,.width,.left}
  complete r := by cases r <;> simp

private inductive Phase
  | header | nextRow | sign
  | read (i : Fin 4)
  | discard (i : Fin 4)
  deriving DecidableEq

private instance : Fintype Phase where
  elems := {.header,.nextRow,.sign} ∪ (Finset.univ.image Phase.read) ∪ (Finset.univ.image Phase.discard)
  complete p := by cases p <;> simp

private abbrev Stmt := TM2.Stmt (fun _ : Register => Bool) Phase (Option Bool)
private abbrev Cfg := TM2.Cfg (fun _ : Register => Bool) Phase (Option Bool)

private def jump (p : Phase) : Stmt := .goto fun _ => p
private def pop (r : Register) (s : Stmt) : Stmt := .pop r (fun _ v => v) s

private def afterField (i : Fin 4) : Phase :=
  match i.val with
  | 0 => .read 1
  | 1 => .sign
  | 2 => .read 3
  | _ => .nextRow

private def program : Phase → Stmt
  | .header =>
      pop .wire (.branch (fun b => b.getD false)
        (.push .left (fun _ => true) (jump .header)) (jump .nextRow))
  | .nextRow =>
      pop .left (.branch Option.isSome (jump (.read 0)) .halt)
  | .sign => pop .wire (jump (.read 2))
  | .read i =>
      pop .wire (.branch (fun b => b.getD false)
        (.push .width (fun _ => true) (jump (.read i))) (jump (.discard i)))
  | .discard i =>
      pop .width (.branch Option.isSome (pop .wire (jump (.discard i))) (jump (afterField i)))

private abbrev scanTM : FinTM2 where
  K := Register
  k₀ := .wire
  k₁ := .wire
  Γ := fun _ => Bool
  Λ := Phase
  main := .header
  σ := Option Bool
  initialState := none
  m := program

private def registers (wire width left : Word) : Register → Word
  | .wire => wire
  | .width => width
  | .left => left

private lemma setWire (w b l s : Word) :
    update (registers w b l) .wire s = registers s b l := by
  funext r
  cases r <;> simp [registers]

private lemma setWidth (w b l s : Word) :
    update (registers w b l) .width s = registers w s l := by
  funext r
  cases r <;> simp [registers]

private lemma setLeft (w b l s : Word) :
    update (registers w b l) .left s = registers w b s := by
  funext r
  cases r <;> simp [registers]

private abbrev state (phase : Option Phase) (cache : Option Bool) (w b l : Word) : Cfg :=
  ⟨phase,cache,registers w b l⟩

private abbrev step : Option Cfg → Option Cfg := fun c => c.bind scanTM.step

private lemma scanHeader (n : ℕ) (w b l : Word) (cache : Option Bool) :
    step^[n+1] (some (state (some .header) cache (List.replicate n true ++ false :: w) b l)) =
      some (state (some .nextRow) (some false) w b (List.replicate n true ++ l)) := by
  induction n generalizing l cache with
  | zero =>
    change some (TM2.stepAux (program .header) cache (registers (false :: w) b l)) = _
    simp [program,pop,jump,TM2.stepAux,registers,setWire]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hw : List.replicate (n+1) true ++ false :: w = true :: (List.replicate n true ++ false :: w) := by
      rw [List.replicate_succ,List.cons_append]
    have h :
        step (some (state (some .header) cache (true :: (List.replicate n true ++ false :: w)) b l)) =
          some (state (some .header) (some true) (List.replicate n true ++ false :: w) b (true :: l)) := by
      change some (TM2.stepAux (program .header) cache
        (registers (true :: (List.replicate n true ++ false :: w)) b l)) = _
      simp [program,pop,jump,TM2.stepAux,registers,setWire,setLeft]
    rw [hw,h,ih]
    simp only [List.replicate_succ',List.append_assoc,List.singleton_append]

private lemma scanWidth (i : Fin 4) (n : ℕ) (w b l : Word) (cache : Option Bool) :
    step^[n+1] (some (state (some (.read i)) cache (List.replicate n true ++ false :: w) b l)) =
      some (state (some (.discard i)) (some false) w (List.replicate n true ++ b) l) := by
  induction n generalizing b cache with
  | zero =>
    change some (TM2.stepAux (program (.read i)) cache (registers (false :: w) b l)) = _
    simp [program,pop,jump,TM2.stepAux,registers,setWire]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hw : List.replicate (n+1) true ++ false :: w = true :: (List.replicate n true ++ false :: w) := by
      rw [List.replicate_succ,List.cons_append]
    have h :
        step (some (state (some (.read i)) cache (true :: (List.replicate n true ++ false :: w)) b l)) =
          some (state (some (.read i)) (some true) (List.replicate n true ++ false :: w) (true :: b) l) := by
      change some (TM2.stepAux (program (.read i)) cache
        (registers (true :: (List.replicate n true ++ false :: w)) b l)) = _
      simp [program,pop,jump,TM2.stepAux,registers,setWire,setWidth]
    rw [hw,h,ih]
    simp only [List.replicate_succ',List.append_assoc,List.singleton_append]

private lemma discardBits (i : Fin 4) (bits w l : Word) (cache : Option Bool) :
    step^[bits.length+1] (some (state (some (.discard i)) cache (bits ++ w) (List.replicate bits.length true) l)) =
      some (state (some (afterField i)) none w [] l) := by
  induction bits generalizing cache with
  | nil =>
    change some (TM2.stepAux (program (.discard i)) cache (registers w [] l)) = _
    simp [program,pop,jump,TM2.stepAux,registers,setWidth]
  | cons d ds ih =>
    simp only [List.length_cons,List.replicate_succ,List.cons_append]
    rw [Function.iterate_succ_apply]
    have h :
        step (some (state (some (.discard i)) cache (d :: (ds ++ w)) (true :: List.replicate ds.length true) l)) =
          some (state (some (.discard i)) (some d) (ds ++ w) (List.replicate ds.length true) l) := by
      change some (TM2.stepAux (program (.discard i)) cache
        (registers (d :: (ds ++ w)) (true :: List.replicate ds.length true) l)) = _
      simp [program,pop,jump,TM2.stepAux,registers,setWidth,setWire]
    rw [h,ih]

private lemma scanField (i : Fin 4) (n : ℕ) (w l : Word) (cache : Option Bool) :
    step^[(natWord n).length+1] (some (state (some (.read i)) cache (natWord n ++ w) [] l)) =
      some (state (some (afterField i)) none w [] l) := by
  let bits := Computability.encodeNat n
  have hLen : (natWord n).length+1 = (bits.length+1)+(bits.length+1) := by
    simp only [natWord,bits,List.length_append,List.length_replicate,List.length_singleton]
    omega
  rw [hLen,Function.iterate_add_apply]
  have hInput : natWord n ++ w = List.replicate bits.length true ++ false :: (bits ++ w) := by
    simp [natWord,bits,List.append_assoc]
  rw [hInput,scanWidth]
  simpa only [List.append_nil] using discardBits i bits w l (some false)

private lemma scanSign (b : Bool) (w l : Word) :
    step (some (state (some .sign) none (b :: w) [] l)) =
      some (state (some (.read 2)) (some b) w [] l) := by
  change some (TM2.stepAux (program .sign) none (registers (b :: w) [] l)) = _
  simp [program,pop,jump,TM2.stepAux,registers,setWire]

private lemma scanRow (r : EdgeRow) (w l : Word) (cache : Option Bool) :
    step^[(edgeRowWord r).length+4]
      (some (state (some (.read 0)) cache (edgeRowWord r ++ w) [] l)) =
      some (state (some .nextRow) none w [] l) := by
  obtain ⟨a,b,q⟩ := r
  let s := decide (q < 0)
  let num := natWord q.num.natAbs
  let den := natWord q.den
  have hLen : (edgeRowWord (a,b,q)).length+4 =
      (den.length+1) + ((num.length+1) + (1 + (((natWord b).length+1) + ((natWord a).length+1)))) := by
    simp only [edgeRowWord,ratWord,num,den,List.length_append,List.length_singleton]
    omega
  have hInput : edgeRowWord (a,b,q) ++ w = natWord a ++ (natWord b ++ (s :: (num ++ (den ++ w)))) := by
    simp [edgeRowWord,ratWord,s,num,den,List.append_assoc]
  rw [hLen,hInput,Function.iterate_add_apply step (den.length+1),
    Function.iterate_add_apply step (num.length+1),Function.iterate_add_apply step 1,
    Function.iterate_add_apply step ((natWord b).length+1)]
  simp only [num,den,Function.iterate_one]
  rw [scanField 0 a]
  change step^[_] (step^[_] (step (step^[_] (some (state (some (.read 1)) none _ [] l))))) = _
  rw [scanField 1 b]
  change step^[_] (step^[_] (step (some (state (some .sign) none _ [] l)))) = _
  rw [scanSign,scanField 2 q.num.natAbs]
  exact scanField 3 q.den w l none

private lemma scanNext (w l : Word) (cache : Option Bool) :
    step (some (state (some .nextRow) cache w [] (true :: l))) =
      some (state (some (.read 0)) (some true) w [] l) := by
  change some (TM2.stepAux (program .nextRow) cache (registers w [] (true :: l))) = _
  simp [program,pop,jump,TM2.stepAux,registers,setLeft]

private lemma scanRows (rows : List EdgeRow) (w : Word) (cache : Option Bool) :
    step^[(rows.flatMap edgeRowWord).length + 5*rows.length + 1]
      (some (state (some .nextRow) cache (rows.flatMap edgeRowWord ++ w) [] (List.replicate rows.length true))) =
      some (state none none w [] []) := by
  induction rows generalizing cache with
  | nil =>
    change some (TM2.stepAux (program .nextRow) cache (registers w [] [])) = _
    simp [program,pop,TM2.stepAux,registers,setLeft]
  | cons r rows ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.replicate_succ,List.append_assoc]
    have hLen : (edgeRowWord r).length + (rows.flatMap edgeRowWord).length + 5*(rows.length+1)+1 =
        ((rows.flatMap edgeRowWord).length+5*rows.length+1)+((edgeRowWord r).length+4+1) := by omega
    rw [hLen,Function.iterate_add_apply,Function.iterate_succ_apply step ((edgeRowWord r).length+4),
      scanNext,scanRow,ih]

private noncomputable def dropRows : Machine where
  tm := scanTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  bound := Polynomial.C 6 * Polynomial.X + Polynomial.C 2

private lemma runs_dropRows (rows : List EdgeRow) (w : Word) :
    dropRows.runs (unaryIndexWord rows.length ++ rows.flatMap edgeRowWord ++ w) w := by
  let body := rows.flatMap edgeRowWord
  let input := unaryIndexWord rows.length ++ body ++ w
  let count := body.length + 5*rows.length + 1 + (rows.length+1)
  have hInit : initList scanTM input = state (some .header) none input [] [] := by
    have hs : (initList scanTM input).stk = registers input [] [] := by funext r; cases r <;> rfl
    exact congrArg (fun S => (⟨some .header,none,S⟩ : Cfg)) hs
  have hHalt : haltList scanTM w = state none none w [] [] := by
    have hs : (haltList scanTM w).stk = registers w [] [] := by funext r; cases r <;> rfl
    exact congrArg (fun S => (⟨none,none,S⟩ : Cfg)) hs
  refine ⟨⟨⟨count,?_⟩,?_⟩⟩
  · change step^[count] (some (initList scanTM (input.map (Equiv.refl Bool).symm))) =
      some (haltList scanTM (w.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm,Equiv.coe_refl,List.map_id,hInit,hHalt,count]
    have hinput : input = List.replicate rows.length true ++ false :: (body ++ w) := by
      simp [input,unaryIndexWord,List.append_assoc]
    rw [hinput,Function.iterate_add_apply,scanHeader,List.append_nil]
    exact scanRows rows w (some false)
  · simp only [dropRows, Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    change count ≤ 6 * input.length + 2
    simp only [count,input,unaryIndexWord,List.length_append,List.length_replicate,List.length_singleton]
    omega

/-- Read a whole graph encoding and expose the following input word. -/
noncomputable def Machine.dropGraph : Machine :=
  Machine.dropUnaryPrefix.compose (boundedBinaryIndexMachine.compose dropRows)

private lemma rowWords_length (rows : List EdgeRow) : rows.length ≤ (rows.flatMap edgeRowWord).length := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons] at *
    have h : 0 < (edgeRowWord r).length := by simp [edgeRowWord,natWord]
    omega

theorem Machine.runs_dropGraph (G : Graph) (suffix : Word) :
    Machine.dropGraph.runs (graphWord G ++ suffix) suffix := by
  let rows := List.ofFn fun e : E G => ((G.ends e).1.val,(G.ends e).2.val,G.c e)
  let body := rows.flatMap edgeRowWord
  have hn : rows.length = G.m := List.length_ofFn
  have hbody : body = (List.ofFn fun e : E G =>
      natWord (G.ends e).1.val ++ natWord (G.ends e).2.val ++ ratWord (G.c e)).flatten := by
    simp [body,rows,edgeRowWord,List.flatMap_def,List.map_ofFn,Function.comp_def,List.append_assoc]
  have hlen : G.m ≤ (body ++ suffix).length := by
    rw [← hn]
    exact (rowWords_length rows).trans (by simp [body])
  have h₀ := Machine.runs_dropVertexHeader G suffix
  rw [← hbody,List.append_assoc] at h₀
  have h₁ := Machine.runs_boundedBinaryIndex G.m (body ++ suffix) hlen
  have h₂ := runs_dropRows rows suffix
  rw [hn,List.append_assoc] at h₂
  exact Machine.runs_compose _ _ _ _ _ h₀ (Machine.runs_compose _ _ _ _ _ h₁ h₂)

/-- Read the number of graph edges as a unary count. -/
noncomputable def Machine.edgeCount : Machine :=
  Machine.dropUnaryPrefix.compose (boundedBinaryIndexMachine.compose Machine.takeUnaryPrefix)

theorem Machine.runs_edgeCount (G : Graph) (suffix : Word) :
    Machine.edgeCount.runs (graphWord G ++ suffix) (List.replicate G.m true) := by
  let rows := List.ofFn fun e : E G => ((G.ends e).1.val,(G.ends e).2.val,G.c e)
  let body := rows.flatMap edgeRowWord
  have hn : rows.length = G.m := List.length_ofFn
  have hbody : body = (List.ofFn fun e : E G =>
      natWord (G.ends e).1.val ++ natWord (G.ends e).2.val ++ ratWord (G.c e)).flatten := by
    simp [body,rows,edgeRowWord,List.flatMap_def,List.map_ofFn,Function.comp_def]
  have hlen : G.m ≤ (body ++ suffix).length := by
    rw [← hn]
    exact (rowWords_length rows).trans (by simp [body])
  have h₀ := Machine.runs_dropVertexHeader G suffix
  rw [← hbody,List.append_assoc] at h₀
  have h₁ := Machine.runs_boundedBinaryIndex G.m (body ++ suffix) hlen
  have h₂ := Machine.runs_takeUnaryPrefix G.m (body ++ suffix)
  have hinput : unaryIndexWord G.m ++ (body ++ suffix) = List.replicate G.m true ++ false :: (body ++ suffix) := by
    simp only [unaryIndexWord,List.append_assoc,List.singleton_append]
  rw [← hinput] at h₂
  exact Machine.runs_compose _ _ _ _ _ h₀ (Machine.runs_compose _ _ _ _ _ h₁ h₂)

end BoundedWeights
