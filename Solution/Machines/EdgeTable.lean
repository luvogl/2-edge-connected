module

public import Model
public import Solution.Machines.Batch
public import Solution.Machines.Framing
import Solution.Machines.BoundedIndices
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader

/-! Extract the endpoints and free flag of each edge into a batch, retaining the vertex count. -/

public section
set_option autoImplicit false

namespace BoundedWeights

open Function Turing

private abbrev EdgeRow := ℕ × ℕ × ℚ

private def rawRow (r : EdgeRow) : Word := natWord r.1 ++ natWord r.2.1 ++ ratWord r.2.2

private def trimRow (r : EdgeRow) : Word := natWord r.1 ++ natWord r.2.1 ++ [decide (r.2.2 = 0)]

@[expose] def edgeTable (G : Graph) : Word :=
  wordBatch (List.ofFn fun e : E G => natWord (G.ends e).1.val ++ natWord (G.ends e).2.val ++
    [decide (G.c e = 0)])

private inductive Register
  | wire | count | width | row | scratch | out
  deriving DecidableEq

private instance : Fintype Register where
  elems := {.wire,.count,.width,.row,.scratch,.out}
  complete r := by cases r <;> simp

private inductive Phase
  | header | next | sign | flag | mark | reverse | length | print | clear | finish
  | read (i : Fin 4) | data (i : Fin 4)
  deriving DecidableEq

private instance : Fintype Phase where
  elems := {.header,.next,.sign,.flag,.mark,.reverse,.length,.print,.clear,.finish} ∪
    (Finset.univ.image Phase.read) ∪ (Finset.univ.image Phase.data)
  complete p := by cases p <;> simp

private abbrev Stmt := TM2.Stmt (fun _ : Register => Bool) Phase (Option Bool × Bool)
private abbrev Cfg := TM2.Cfg (fun _ : Register => Bool) Phase (Option Bool × Bool)

private def jump (p : Phase) : Stmt := .goto fun _ => p
private def pop (r : Register) (s : Stmt) : Stmt := .pop r (fun v b => (b,v.2)) s
private def bit (v : Option Bool × Bool) := v.1.getD false
private def present (v : Option Bool × Bool) := v.1.isSome
private def save (i : Fin 4) (s : Stmt) : Stmt := if i.val < 2 then .push .row bit s else s
private def afterField (i : Fin 4) : Phase :=
  match i.val with
  | 0 => .read 1
  | 1 => .sign
  | 2 => .read 3
  | _ => .mark

private def program : Phase → Stmt
  | .header => pop .wire (.branch bit (.push .count (fun _ => true) (jump .header)) (jump .next))
  | .next => pop .count (.branch present (jump (.read 0)) (jump .clear))
  | .sign => pop .wire (jump .flag)
  | .flag => .peek .wire (fun v b => (v.1,!b.getD true)) (jump (.read 2))
  | .read i => pop .wire (save i
      (.branch bit (.push .width (fun _ => true) (jump (.read i))) (jump (.data i))))
  | .data i => pop .width (.branch present (pop .wire (save i (jump (.data i)))) (jump (afterField i)))
  | .mark => .push .row Prod.snd (jump .reverse)
  | .reverse => pop .row (.branch present
      (.push .scratch bit (.push .width (fun _ => true) (jump .reverse))) (jump .length))
  | .length => pop .width (.branch present (.push .out (fun _ => true) (jump .length))
      (.push .out (fun _ => false) (jump .print)))
  | .print => pop .scratch (.branch present (.push .out bit (jump .print)) (jump .next))
  | .clear => pop .wire (.branch present (jump .clear) (jump .finish))
  | .finish => pop .out (.branch present (.push .wire bit (jump .finish)) (.load (fun _ => (none,false)) .halt))

private abbrev scanTM : FinTM2 where
  K := Register
  k₀ := .wire
  k₁ := .wire
  Γ := fun _ => Bool
  Λ := Phase
  main := .header
  σ := Option Bool × Bool
  initialState := (none,false)
  m := program

private def registers (wire count width row scratch out : Word) : Register → Word
  | .wire => wire
  | .count => count
  | .width => width
  | .row => row
  | .scratch => scratch
  | .out => out

private lemma setWire (w n k r s o v : Word) : update (registers w n k r s o) .wire v = registers v n k r s o := by
  funext i; cases i <;> rfl
private lemma setCount (w n k r s o v : Word) : update (registers w n k r s o) .count v = registers w v k r s o := by
  funext i; cases i <;> rfl
private lemma setWidth (w n k r s o v : Word) : update (registers w n k r s o) .width v = registers w n v r s o := by
  funext i; cases i <;> rfl
private lemma setRow (w n k r s o v : Word) : update (registers w n k r s o) .row v = registers w n k v s o := by
  funext i; cases i <;> rfl
private lemma setScratch (w n k r s o v : Word) : update (registers w n k r s o) .scratch v = registers w n k r v o := by
  funext i; cases i <;> rfl
private lemma setOut (w n k r s o v : Word) : update (registers w n k r s o) .out v = registers w n k r s v := by
  funext i; cases i <;> rfl

private abbrev atPhase (p : Option Phase) (b : Option Bool) (flag : Bool) (w n k r s o : Word) : Cfg :=
  ⟨p,(b,flag),registers w n k r s o⟩

private abbrev run : Option Cfg → Option Cfg := fun c => c.bind scanTM.step

private lemma scanHeader (j : ℕ) (w n : Word) (b : Option Bool) :
    run^[j+1] (some (atPhase (some .header) b false (List.replicate j true ++ false :: w) n [] [] [] [])) =
      some (atPhase (some .next) (some false) false w (List.replicate j true ++ n) [] [] [] []) := by
  induction j generalizing b n with
  | zero =>
    change some (TM2.stepAux (program .header) _ _) = _
    simp [program,pop,bit,jump,TM2.stepAux,registers,setWire]
  | succ j ih =>
    let tail := List.replicate j true ++ false :: w
    have hs : run (some (atPhase (some .header) b false (true :: tail) n [] [] [] [])) =
        some (atPhase (some .header) (some true) false tail (true :: n) [] [] [] []) := by
      change some (TM2.stepAux (program .header) _ _) = _
      simp [program,pop,bit,jump,TM2.stepAux,registers,setWire,setCount]
    rw [iterate_succ_apply]
    change run^[j+1] (run (some (atPhase (some .header) b false (true :: tail) n [] [] [] []))) = _
    rw [hs,ih,List.replicate_succ',List.append_assoc,List.singleton_append]

private def keepBits (i : Fin 4) (bits r : Word) := if i.val < 2 then bits.reverse ++ r else r

private lemma keepBits_append (i : Fin 4) (a b r : Word) :
    keepBits i (a ++ b) r = keepBits i b (keepBits i a r) := by
  by_cases hi : i.val < 2 <;> simp [keepBits,hi,List.reverse_append,List.append_assoc]

private lemma scanWidth (i : Fin 4) (j : ℕ) (w n k r o : Word) (b : Option Bool) (f : Bool) :
    run^[j+1] (some (atPhase (some (.read i)) b f (List.replicate j true ++ false :: w) n k r [] o)) =
      some (atPhase (some (.data i)) (some false) f w n (List.replicate j true ++ k)
        (keepBits i (List.replicate j true ++ [false]) r) [] o) := by
  induction j generalizing b k r with
  | zero =>
    change some (TM2.stepAux (program (.read i)) _ _) = _
    by_cases hi : i.val < 2 <;> simp [program,pop,bit,save,hi,keepBits,jump,TM2.stepAux,registers,setWire,setRow]
  | succ j ih =>
    let tail := List.replicate j true ++ false :: w
    have hs : run (some (atPhase (some (.read i)) b f (true :: tail) n k r [] o)) =
        some (atPhase (some (.read i)) (some true) f tail n (true :: k) (keepBits i [true] r) [] o) := by
      change some (TM2.stepAux (program (.read i)) _ _) = _
      by_cases hi : i.val < 2 <;> simp [program,pop,bit,save,hi,keepBits,jump,TM2.stepAux,
        registers,setWire,setWidth,setRow]
    rw [iterate_succ_apply]
    change run^[j+1] (run (some (atPhase (some (.read i)) b f (true :: tail) n k r [] o))) = _
    rw [hs,ih,List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [← keepBits_append]
    simp only [List.singleton_append]
    have hrep : true :: List.replicate j true = List.replicate j true ++ [true] := by
      rw [← List.replicate_succ,List.replicate_succ']
    rw [← List.cons_append,hrep]

private lemma scanData (i : Fin 4) (bits w n r o : Word) (b : Option Bool) (f : Bool) :
    run^[bits.length+1] (some (atPhase (some (.data i)) b f (bits ++ w) n
      (List.replicate bits.length true) r [] o)) =
      some (atPhase (some (afterField i)) none f w n [] (keepBits i bits r) [] o) := by
  induction bits generalizing r b with
  | nil =>
    change some (TM2.stepAux (program (.data i)) _ _) = _
    simp [program,pop,present,keepBits,jump,TM2.stepAux,registers,setWidth]
  | cons d bits ih =>
    have hs : run (some (atPhase (some (.data i)) b f (d :: (bits ++ w)) n
        (true :: List.replicate bits.length true) r [] o)) =
        some (atPhase (some (.data i)) (some d) f (bits ++ w) n
          (List.replicate bits.length true) (keepBits i [d] r) [] o) := by
      change some (TM2.stepAux (program (.data i)) _ _) = _
      by_cases hi : i.val < 2 <;> simp [program,pop,present,bit,save,hi,keepBits,jump,TM2.stepAux,
        registers,setWire,setWidth,setRow]
    rw [List.length_cons,iterate_succ_apply]
    change run^[bits.length+1] (run (some (atPhase (some (.data i)) b f (d :: (bits ++ w)) n
      (true :: List.replicate bits.length true) r [] o))) = _
    rw [hs,ih,← keepBits_append]
    rfl

private lemma scanField (i : Fin 4) (v : ℕ) (w n r o : Word) (b : Option Bool) (f : Bool) :
    run^[(natWord v).length+1] (some (atPhase (some (.read i)) b f (natWord v ++ w) n [] r [] o)) =
      some (atPhase (some (afterField i)) none f w n [] (keepBits i (natWord v) r) [] o) := by
  let bits := Computability.encodeNat v
  have ht : (natWord v).length+1 = bits.length+1+(bits.length+1) := by
    simp only [natWord,bits,List.length_append,List.length_replicate,List.length_singleton]
    omega
  have hin : natWord v ++ w = List.replicate bits.length true ++ false :: (bits ++ w) := by
    simp [natWord,bits,List.append_assoc]
  rw [ht,hin,iterate_add_apply,scanWidth,List.append_nil,scanData,← keepBits_append]
  rfl

private lemma scanReverse (row w n k s o : Word) (b : Option Bool) (f : Bool) :
    run^[row.length+1] (some (atPhase (some .reverse) b f w n k row s o)) =
      some (atPhase (some .length) none f w n (List.replicate row.length true ++ k) [] (row.reverse ++ s) o) := by
  induction row generalizing k s b with
  | nil =>
    change some (TM2.stepAux (program .reverse) _ _) = _
    simp [program,pop,present,jump,TM2.stepAux,registers,setRow]
  | cons d row ih =>
    have hs : run (some (atPhase (some .reverse) b f w n k (d :: row) s o)) =
        some (atPhase (some .reverse) (some d) f w n (true :: k) row (d :: s) o) := by
      change some (TM2.stepAux (program .reverse) _ _) = _
      simp [program,pop,present,bit,jump,TM2.stepAux,registers,setRow,setScratch,setWidth]
    rw [List.length_cons,iterate_succ_apply,hs,ih]
    simp only [List.replicate_succ',List.reverse_cons,List.append_assoc,List.singleton_append]

private lemma printLength (j : ℕ) (w n s o : Word) (b : Option Bool) (f : Bool) :
    run^[j+1] (some (atPhase (some .length) b f w n (List.replicate j true) [] s o)) =
      some (atPhase (some .print) none f w n [] [] s (false :: (List.replicate j true ++ o))) := by
  induction j generalizing o b with
  | zero =>
    change some (TM2.stepAux (program .length) _ _) = _
    simp [program,pop,present,jump,TM2.stepAux,registers,setWidth,setOut]
  | succ j ih =>
    have hs : run (some (atPhase (some .length) b f w n (true :: List.replicate j true) [] s o)) =
        some (atPhase (some .length) (some true) f w n (List.replicate j true) [] s (true :: o)) := by
      change some (TM2.stepAux (program .length) _ _) = _
      simp [program,pop,present,jump,TM2.stepAux,registers,setWidth,setOut]
    rw [iterate_succ_apply]
    change run^[j+1] (run (some (atPhase (some .length) b f w n (true :: List.replicate j true) [] s o))) = _
    rw [hs,ih,List.replicate_succ',List.append_assoc,List.singleton_append]

private lemma printData (s w n o : Word) (b : Option Bool) (f : Bool) :
    run^[s.length+1] (some (atPhase (some .print) b f w n [] [] s o)) =
      some (atPhase (some .next) none f w n [] [] [] (s.reverse ++ o)) := by
  induction s generalizing o b with
  | nil =>
    change some (TM2.stepAux (program .print) _ _) = _
    simp [program,pop,present,jump,TM2.stepAux,registers,setScratch]
  | cons d s ih =>
    have hs : run (some (atPhase (some .print) b f w n [] [] (d :: s) o)) =
        some (atPhase (some .print) (some d) f w n [] [] s (d :: o)) := by
      change some (TM2.stepAux (program .print) _ _) = _
      simp [program,pop,present,bit,jump,TM2.stepAux,registers,setScratch,setOut]
    rw [List.length_cons,iterate_succ_apply,hs,ih]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

private lemma scanPrefixFlag (q : ℚ) (w n r o : Word) (f : Bool) :
    run^[2] (some (atPhase (some .sign) none f (decide (q < 0) :: (natWord q.num.natAbs ++ w))
      n [] r [] o)) =
      some (atPhase (some (.read 2)) (some (decide (q < 0))) (decide (q = 0))
        (natWord q.num.natAbs ++ w) n [] r [] o) := by
  have hs : run (some (atPhase (some .sign) none f (decide (q < 0) :: (natWord q.num.natAbs ++ w))
        n [] r [] o)) =
      some (atPhase (some .flag) (some (decide (q < 0))) f (natWord q.num.natAbs ++ w) n [] r [] o) := by
    change some (TM2.stepAux (program .sign) _ _) = _
    simp [program,pop,jump,TM2.stepAux,registers,setWire]
  rw [iterate_succ_apply,hs,iterate_one]
  change some (TM2.stepAux (program .flag) _ _) = _
  by_cases h : q = 0
  · subst q
    rfl
  · have hn : q.num.natAbs ≠ 0 := by
      exact fun he => h (Rat.num_eq_zero.mp (Int.natAbs_eq_zero.mp he))
    have hb : Computability.encodeNat q.num.natAbs ≠ [] := by
      intro he
      have hn' := Computability.decode_encodeNat q.num.natAbs
      rw [he] at hn'
      exact hn hn'.symm
    cases he : Computability.encodeNat q.num.natAbs with
    | nil => exact (hb he).elim
    | cons b bs => simp [program,jump,TM2.stepAux,registers,natWord,he,h,List.replicate_succ]

private lemma scanRowPrefix (r : EdgeRow) (w n o : Word) (b : Option Bool) (f : Bool) :
    run^[(rawRow r).length+5] (some (atPhase (some (.read 0)) b f (rawRow r ++ w) n [] [] [] o)) =
      some (atPhase (some .mark) none (decide (r.2.2 = 0)) w n []
        ((natWord r.1 ++ natWord r.2.1).reverse) [] o) := by
  obtain ⟨a,c,q⟩ := r
  let num := natWord q.num.natAbs
  let den := natWord q.den
  have hLen : (rawRow (a,c,q)).length+5 =
      (den.length+1) + ((num.length+1) + (2 + (((natWord c).length+1) + ((natWord a).length+1)))) := by
    simp only [rawRow,ratWord,num,den,List.length_append,List.length_singleton]
    omega
  have hInput : rawRow (a,c,q) ++ w = natWord a ++
      (natWord c ++ (decide (q < 0) :: (num ++ (den ++ w)))) := by
    simp [rawRow,ratWord,num,den,List.append_assoc]
  rw [hLen,hInput,iterate_add_apply run (den.length+1),iterate_add_apply run (num.length+1),
    iterate_add_apply run 2,iterate_add_apply run ((natWord c).length+1)]
  rw [scanField 0 a]
  change run^[_] (run^[_] (run^[2] (run^[_] (some (atPhase (some (.read 1)) none _ _ _ [] _ [] _))))) = _
  rw [scanField 1 c]
  change run^[_] (run^[_] (run^[2] (some (atPhase (some .sign) none _ _ _ [] _ [] _)))) = _
  rw [scanPrefixFlag]
  dsimp only [num,den]
  rw [scanField 2 q.num.natAbs]
  change run^[_] (some (atPhase (some (.read 3)) none _ _ _ [] _ [] _)) = _
  rw [scanField 3 q.den]
  simp [afterField,keepBits,List.reverse_append]

private lemma printRow (r w n o : Word) (f : Bool) :
    run^[3*((r ++ [f]).length+1)+1] (some (atPhase (some .mark) none f w n [] r.reverse [] o)) =
      some (atPhase (some .next) none f w n [] [] [] ((batchEntryWord (r ++ [f])).reverse ++ o)) := by
  let payload := r ++ [f]
  let t := payload.length + 1
  have hMark : run (some (atPhase (some .mark) none f w n [] r.reverse [] o)) =
      some (atPhase (some .reverse) none f w n [] payload.reverse [] o) := by
    change some (TM2.stepAux (program .mark) _ _) = _
    simp [program,jump,TM2.stepAux,setRow,payload,registers]
  change run^[3*t+1] _ = _
  have ht : 3*t = t+(t+t) := by omega
  rw [iterate_succ_apply,hMark,ht,iterate_add_apply run t,iterate_add_apply run t]
  have hReverse := scanReverse payload.reverse w n [] [] o none f
  simp only [List.length_reverse,List.append_nil,List.reverse_reverse] at hReverse
  rw [show t = payload.length+1 from rfl,hReverse,printLength,printData]
  simp [batchEntryWord,payload,List.reverse_append,List.append_assoc]

private def rowSteps (r : EdgeRow) := (rawRow r).length + 5 + (3*((trimRow r).length+1)+1) + 1

private lemma scanRow (r : EdgeRow) (w n o : Word) (b : Option Bool) (f : Bool) :
    run^[rowSteps r] (some (atPhase (some .next) b f (rawRow r ++ w) (true :: n) [] [] [] o)) =
      some (atPhase (some .next) none (decide (r.2.2 = 0)) w n [] [] [] ((batchEntryWord (trimRow r)).reverse ++ o)) := by
  have hn : run (some (atPhase (some .next) b f (rawRow r ++ w) (true :: n) [] [] [] o)) =
      some (atPhase (some (.read 0)) (some true) f (rawRow r ++ w) n [] [] [] o) := by
    change some (TM2.stepAux (program .next) _ _) = _
    simp [program,pop,present,jump,TM2.stepAux,registers,setCount]
  rw [rowSteps,iterate_succ_apply,hn,add_comm ((rawRow r).length+5),iterate_add_apply,scanRowPrefix]
  exact printRow (natWord r.1 ++ natWord r.2.1) w n o (decide (r.2.2 = 0))

private lemma scanRows (rows : List EdgeRow) (w o : Word) (b : Option Bool) (f : Bool) :
    run^[((rows.map rowSteps).sum)] (some (atPhase (some .next) b f (rows.flatMap rawRow ++ w)
        (List.replicate rows.length true) [] [] [] o)) =
      some (atPhase (some .next) (if rows.isEmpty then b else none)
        (rows.getLast?.elim f (fun r => decide (r.2.2 = 0))) w [] [] [] []
        ((wordBatch (rows.map trimRow)).reverse ++ o)) := by
  induction rows generalizing o b f with
  | nil => rfl
  | cons r rows ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.append_assoc,List.length_cons,List.replicate_succ]
    rw [add_comm (rowSteps r),iterate_add_apply,scanRow,ih]
    cases rows with
    | nil => simp [wordBatch]
    | cons a rows =>
      simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false,List.getLast?_cons_cons,
        wordBatch,List.map_cons,List.flatMap_cons,List.reverse_append,List.append_assoc]
      rw [List.getLast?_eq_some_getLast (by simp)]
      rfl

private lemma clearSuffix (w o : Word) (b : Option Bool) (f : Bool) :
    run^[w.length+1] (some (atPhase (some .clear) b f w [] [] [] [] o)) =
      some (atPhase (some .finish) none f [] [] [] [] [] o) := by
  induction w generalizing b with
  | nil =>
    change some (TM2.stepAux (program .clear) _ _) = _
    simp [program,pop,present,jump,TM2.stepAux,registers,setWire]
  | cons d w ih =>
    have hs : run (some (atPhase (some .clear) b f (d :: w) [] [] [] [] o)) =
        some (atPhase (some .clear) (some d) f w [] [] [] [] o) := by
      change some (TM2.stepAux (program .clear) _ _) = _
      simp [program,pop,present,jump,TM2.stepAux,registers,setWire]
    rw [List.length_cons,iterate_succ_apply,hs,ih]

private lemma finishOutput (o w : Word) (b : Option Bool) (f : Bool) :
    run^[o.length+1] (some (atPhase (some .finish) b f w [] [] [] [] o)) =
      some (atPhase none none false (o.reverse ++ w) [] [] [] [] []) := by
  induction o generalizing w b with
  | nil =>
    change some (TM2.stepAux (program .finish) _ _) = _
    simp [program,pop,present,jump,TM2.stepAux,registers,setOut]
  | cons d o ih =>
    have hs : run (some (atPhase (some .finish) b f w [] [] [] [] (d :: o))) =
        some (atPhase (some .finish) (some d) f (d :: w) [] [] [] [] o) := by
      change some (TM2.stepAux (program .finish) _ _) = _
      simp [program,pop,present,bit,jump,TM2.stepAux,registers,setOut,setWire]
    rw [List.length_cons,iterate_succ_apply,hs,ih]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

private lemma nextToClear (w o : Word) (b : Option Bool) (f : Bool) :
    run (some (atPhase (some .next) b f w [] [] [] [] o)) =
      some (atPhase (some .clear) none f w [] [] [] [] o) := by
  change some (TM2.stepAux (program .next) _ _) = _
  simp [program,pop,present,jump,TM2.stepAux,registers,setCount]

private noncomputable def batchRows : Machine where
  tm := scanTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  bound := Polynomial.C 20 * Polynomial.X + Polynomial.C 4

private lemma row_size (r : EdgeRow) : (trimRow r).length ≤ (rawRow r).length := by
  simp [trimRow,rawRow,ratWord]

private lemma batch_size (rows : List EdgeRow) :
    (wordBatch (rows.map trimRow)).length ≤ 2*(rows.flatMap rawRow).length + rows.length := by
  induction rows with
  | nil => simp [wordBatch]
  | cons r rows ih =>
    simp only [wordBatch,List.map_cons,List.flatMap_cons,List.length_append,List.length_cons,batch_entry_word_length] at *
    have h := row_size r
    omega

private lemma scan_cost (rows : List EdgeRow) : (rows.map rowSteps).sum ≤ 4*(rows.flatMap rawRow).length + 10*rows.length := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,List.length_cons,rowSteps] at *
    have h := row_size r
    omega

private lemma rows_size (rows : List EdgeRow) : rows.length ≤ (rows.flatMap rawRow).length := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    have h : 0 < (rawRow r).length := by simp [rawRow,natWord]
    omega

private lemma runs_batchRows (rows : List EdgeRow) (suffix : Word) :
    batchRows.runs (unaryIndexWord rows.length ++ rows.flatMap rawRow ++ suffix) (wordBatch (rows.map trimRow)) := by
  let body := rows.flatMap rawRow
  let input := unaryIndexWord rows.length ++ body ++ suffix
  let output := wordBatch (rows.map trimRow)
  let steps := (output.length+1) + ((suffix.length+1) + (1 + ((rows.map rowSteps).sum + (rows.length+1))))
  have hi : initList scanTM input = atPhase (some .header) none false input [] [] [] [] [] := by
    have hs : (initList scanTM input).stk = registers input [] [] [] [] [] := by funext k; cases k <;> rfl
    exact congrArg (fun S => (⟨some .header,(none,false),S⟩ : Cfg)) hs
  have ho : haltList scanTM output = atPhase none none false output [] [] [] [] [] := by
    have hs : (haltList scanTM output).stk = registers output [] [] [] [] [] := by funext k; cases k <;> rfl
    exact congrArg (fun S => (⟨none,(none,false),S⟩ : Cfg)) hs
  refine ⟨⟨⟨steps,?_⟩,?_⟩⟩
  · change run^[steps] (some (initList scanTM (input.map (Equiv.refl Bool).symm))) =
      some (haltList scanTM (output.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm,Equiv.coe_refl,List.map_id,hi,ho,steps]
    have hin : input = List.replicate rows.length true ++ false :: (body ++ suffix) := by
      simp [input,unaryIndexWord,List.append_assoc]
    rw [hin,iterate_add_apply run (output.length+1),iterate_add_apply run (suffix.length+1),
      iterate_add_apply run 1,iterate_add_apply run ((rows.map rowSteps).sum),
      scanHeader,List.append_nil,scanRows,List.append_nil,iterate_one,nextToClear,clearSuffix]
    have ht := finishOutput output.reverse [] none (rows.getLast?.elim false (fun r => decide (r.2.2 = 0)))
    simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at ht
    exact ht
  · change steps ≤ (Polynomial.C 20 * Polynomial.X + Polynomial.C 4).eval input.length
    have hsize := batch_size rows
    have hcost := scan_cost rows
    have hrows := rows_size rows
    simp only [steps,input,output,body,unaryIndexWord,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_X,List.length_append,List.length_replicate,List.length_singleton]
    omega

/-- Extract a frame containing a unary vertex count and the batch of trimmed edge rows. -/
noncomputable def Machine.readEdgeTable : Machine :=
  Machine.takeUnaryPrefix.pairOutput
    (Machine.dropUnaryPrefix.compose (boundedBinaryIndexMachine.compose batchRows))

theorem Machine.runs_readEdgeTable (G : Graph) (suffix : Word) :
    Machine.readEdgeTable.runs (graphWord G ++ suffix)
      (frameWord (List.replicate G.n true) (edgeTable G)) := by
  let rows := List.ofFn fun e : E G => ((G.ends e).1.val,(G.ends e).2.val,G.c e)
  let body := rows.flatMap rawRow
  have hn : rows.length = G.m := List.length_ofFn
  have hbody : body = (List.ofFn fun e : E G =>
      natWord (G.ends e).1.val ++ natWord (G.ends e).2.val ++ ratWord (G.c e)).flatten := by
    simp [body,rows,rawRow,List.flatMap_def,List.map_ofFn,Function.comp_def]
  have hout : wordBatch (rows.map trimRow) = edgeTable G := by
    simp [rows,trimRow,edgeTable,List.map_ofFn,Function.comp_def]
  have hlen : G.m ≤ (body ++ suffix).length := by
    rw [← hn]
    exact (rows_size rows).trans (by simp [body])
  have hp := Machine.runs_takeUnaryPrefix G.n (natWord G.m ++ (body ++ suffix))
  have hin : graphWord G ++ suffix = List.replicate G.n true ++ false :: (natWord G.m ++ (body ++ suffix)) := by
    simp [graphWord,hbody,List.append_assoc]
  rw [← hin] at hp
  have h₀ := Machine.runs_dropVertexHeader G suffix
  rw [← hbody,List.append_assoc] at h₀
  have h₁ := Machine.runs_boundedBinaryIndex G.m (body ++ suffix) hlen
  have h₂ := runs_batchRows rows suffix
  rw [hn,hout,List.append_assoc] at h₂
  exact Machine.runs_pairOutput _ _ _ _ _ hp
    (Machine.runs_compose _ _ _ _ _ h₀ (Machine.runs_compose _ _ _ _ _ h₁ h₂))

end BoundedWeights
