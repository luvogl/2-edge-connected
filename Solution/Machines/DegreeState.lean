module

public import Model
public import Solution.Machines.Framing

/-! Update two degree counters and record whether the edge was rejected. -/

public section
set_option autoImplicit false

namespace BoundedWeights

open Function Turing

abbrev DegreeCell := Bool × Bool

@[expose] def degreeCells (cells : List DegreeCell) : Word :=
  cells.flatMap fun c => [c.1,c.2]

@[expose] def degreeCellNext (c : DegreeCell) : DegreeCell := (c.1 || c.2,true)

@[expose] def degreeStateWord (cells : List DegreeCell) (mask : Word) : Word :=
  frameWord mask (degreeCells cells)

lemma degreeCells_length (cells : List DegreeCell) : (degreeCells cells).length = 2 * cells.length := by
  induction cells with
  | nil => simp [degreeCells]
  | cons c cs ih =>
    simp only [degreeCells,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at *
    omega

private inductive Register
  | wire | left | right | width | mask | saved
  deriving DecidableEq

private instance : Fintype Register where
  elems := {.wire,.left,.right,.width,.mask,.saved}
  complete k := by cases k <;> simp

private inductive Phase
  | index (right : Bool) | flag | width | mask
  | seek (updateCell right : Bool) | restore (updateCell right : Bool)
  | writeMask | writeWidth
  deriving DecidableEq

private instance : Fintype Phase where
  elems :=
    {.flag,.width,.mask,.writeMask,.writeWidth} ∪
      (Finset.univ.image Phase.index) ∪
      (Finset.univ.image fun p : Bool × Bool => Phase.seek p.1 p.2) ∪
      (Finset.univ.image fun p : Bool × Bool => Phase.restore p.1 p.2)
  complete p := by cases p <;> simp

private abbrev Cache := Option Bool × Bool × Bool × Bool
private abbrev Stmt := TM2.Stmt (fun _ : Register => Bool) Phase Cache
private abbrev Cfg := TM2.Cfg (fun _ : Register => Bool) Phase Cache

private def jump (p : Phase) : Stmt := .goto fun _ => p
private def pop (k : Register) (q : Stmt) : Stmt := .pop k (fun v b => (b,v.2)) q
private def bit (v : Cache) := v.1.getD false
private def present (v : Cache) := v.1.isSome
private abbrev free (v : Cache) := v.2.1
private abbrev allowed (v : Cache) := v.2.2.1
private def high (v : Cache) := v.2.2.2
private def position (right : Bool) := if right then Register.right else Register.left
private def afterRestore (edit right : Bool) : Phase :=
  if right then (if edit then .writeMask else .seek true false) else .seek edit true

private def program : Phase → Stmt
  | .index right => pop .wire (.branch bit (.push (position right) (fun _ => true) (jump (.index right)))
      (jump (if right then .flag else .index true)))
  | .flag => pop .wire (.load (fun v => (v.1,bit v,bit v,false)) (jump .width))
  | .width => pop .wire (.branch bit (.push .width (fun _ => true) (jump .width)) (jump .mask))
  | .mask => pop .width (.branch present (pop .wire (.push .mask bit (jump .mask))) (jump (.seek false false)))
  | .seek edit right => pop (position right) (.branch present
      (pop .wire (.push .saved bit (pop .wire (.push .saved bit (jump (.seek edit right))))))
      (.pop .wire (fun v b => (b,free v,(if edit then allowed v else allowed v && ! b.getD false),b.getD false))
        (pop .wire
          (.branch (fun v => edit && allowed v)
            (.push .wire (fun _ => true) (.push .wire (fun v => high v || bit v) (jump (.restore edit right))))
            (.push .wire bit (.push .wire high (jump (.restore edit right))))))))
  | .restore edit right => pop .saved (.branch present
      (.push .wire bit (pop .saved (.push .wire bit
        (if edit then jump (.restore edit right)
        else .push (position right) (fun _ => true) (jump (.restore edit right))))))
      (jump (afterRestore edit right)))
  | .writeMask => pop .mask (.branch present
      (.push .wire bit (.push .width (fun _ => true) (jump .writeMask)))
      (.push .wire (fun v => free v && !allowed v) (.push .wire (fun _ => false)
        (.push .width (fun _ => true) (jump .writeWidth)))))
  | .writeWidth => pop .width (.branch present (.push .wire (fun _ => true) (jump .writeWidth))
      (.load (fun _ => (none,false,false,false)) .halt))

private abbrev trimTM : FinTM2 where
  K := Register
  k₀ := .wire
  k₁ := .wire
  Γ := fun _ => Bool
  Λ := Phase
  main := .index false
  σ := Cache
  initialState := (none,false,false,false)
  m := program

private def registers (wire left right width mask saved : Word) : Register → Word
  | .wire => wire
  | .left => left
  | .right => right
  | .width => width
  | .mask => mask
  | .saved => saved

private lemma setWire (w l r n m s v : Word) : update (registers w l r n m s) .wire v = registers v l r n m s := by
  funext k; cases k <;> rfl
private lemma setLeft (w l r n m s v : Word) : update (registers w l r n m s) .left v = registers w v r n m s := by
  funext k; cases k <;> rfl
private lemma setRight (w l r n m s v : Word) : update (registers w l r n m s) .right v = registers w l v n m s := by
  funext k; cases k <;> rfl
private lemma setWidth (w l r n m s v : Word) : update (registers w l r n m s) .width v = registers w l r v m s := by
  funext k; cases k <;> rfl
private lemma setMask (w l r n m s v : Word) : update (registers w l r n m s) .mask v = registers w l r n v s := by
  funext k; cases k <;> rfl
private lemma setSaved (w l r n m s v : Word) : update (registers w l r n m s) .saved v = registers w l r n m v := by
  funext k; cases k <;> rfl

private def orientedStacks (right : Bool) (w a b n m s : Word) : Register → Word :=
  if right then registers w b a n m s else registers w a b n m s

private lemma setOrient (right : Bool) (w a b n m s v : Word) :
    update (orientedStacks right w a b n m s) (position right) v = orientedStacks right w v b n m s := by
  cases right <;> simp [orientedStacks,position,setLeft,setRight]

private lemma orientWire (right : Bool) (w a b n m s v : Word) :
    update (orientedStacks right w a b n m s) .wire v = orientedStacks right v a b n m s := by
  cases right <;> simp [orientedStacks,setWire]

private lemma orientSaved (right : Bool) (w a b n m s v : Word) :
    update (orientedStacks right w a b n m s) .saved v = orientedStacks right w a b n m v := by
  cases right <;> simp [orientedStacks,setSaved]

private abbrev atPhase (p : Option Phase) (v : Cache) (w l r n m s : Word) : Cfg :=
  ⟨p,v,registers w l r n m s⟩

private abbrev oriented (right : Bool) (p : Phase) (v : Cache) (w a b m s : Word) : Cfg :=
  ⟨some p,v,orientedStacks right w a b [] m s⟩

private abbrev run : Option Cfg → Option Cfg := fun c => c.bind trimTM.step

private lemma readIndex (right : Bool) (i : ℕ) (w a b : Word) (v : Cache) :
    run^[i+1] (some (oriented right (.index right) v (List.replicate i true ++ false :: w) a b [] [])) =
      some (oriented right (if right then .flag else .index true) (some false,v.2) w
        (List.replicate i true ++ a) b [] []) := by
  induction i generalizing a v with
  | zero =>
    change some (TM2.stepAux (program (.index right)) _ _) = _
    cases right <;> simp [program,pop,bit,jump,TM2.stepAux,orientedStacks,registers,setWire]
  | succ i ih =>
    let tail := List.replicate i true ++ false :: w
    have h : run (some (oriented right (.index right) v (true :: tail) a b [] [])) =
        some (oriented right (.index right) (some true,v.2) tail (true :: a) b [] []) := by
      change some (TM2.stepAux (program (.index right)) _ _) = _
      cases right <;> simp [program,pop,bit,jump,TM2.stepAux,orientedStacks,registers,position,setWire,setLeft,setRight]
    rw [iterate_succ_apply]
    change run^[i+1] (run (some (oriented right (.index right) v (true :: tail) a b [] []))) = _
    rw [h,ih,List.replicate_succ',List.append_assoc,List.singleton_append]

private lemma readFlag (f : Bool) (w l r : Word) (v : Cache) :
    run (some (atPhase (some .flag) v (f :: w) l r [] [] [])) =
      some (atPhase (some .width) (some f,f,f,false) w l r [] [] []) := by
  change some (TM2.stepAux (program .flag) _ _) = _
  simp [program,pop,bit,jump,TM2.stepAux,registers,setWire]

private lemma readWidth (i : ℕ) (w l r n : Word) (v : Cache) :
    run^[i+1] (some (atPhase (some .width) v (List.replicate i true ++ false :: w) l r n [] [])) =
      some (atPhase (some .mask) (some false,v.2) w l r (List.replicate i true ++ n) [] []) := by
  induction i generalizing v n with
  | zero =>
    change some (TM2.stepAux (program .width) _ _) = _
    simp [program,pop,bit,jump,TM2.stepAux,registers,setWire]
  | succ i ih =>
    let tail := List.replicate i true ++ false :: w
    have h : run (some (atPhase (some .width) v (true :: tail) l r n [] [])) =
        some (atPhase (some .width) (some true,v.2) tail l r (true :: n) [] []) := by
      change some (TM2.stepAux (program .width) _ _) = _
      simp [program,pop,bit,jump,TM2.stepAux,registers,setWire,setWidth]
    rw [iterate_succ_apply]
    change run^[i+1] (run (some (atPhase (some .width) v (true :: tail) l r n [] []))) = _
    rw [h,ih,List.replicate_succ',List.append_assoc,List.singleton_append]

private lemma readMask (m w l r a : Word) (v : Cache) :
    run^[m.length+1] (some (atPhase (some .mask) v (m ++ w) l r (List.replicate m.length true) a [])) =
      some (oriented false (.seek false false) (none,v.2) w l r (m.reverse ++ a) []) := by
  induction m generalizing v a with
  | nil =>
    change some (TM2.stepAux (program .mask) _ _) = _
    simp [program,pop,present,jump,TM2.stepAux,orientedStacks,registers,setWidth]
  | cons d m ih =>
    have h : run (some (atPhase (some .mask) v (d :: (m ++ w)) l r
        (true :: List.replicate m.length true) a [])) =
        some (atPhase (some .mask) (some d,v.2) (m ++ w) l r (List.replicate m.length true) (d :: a) []) := by
      change some (TM2.stepAux (program .mask) _ _) = _
      simp [program,pop,present,bit,jump,TM2.stepAux,registers,setWidth,setWire,setMask]
    rw [List.length_cons,iterate_succ_apply]
    change run^[m.length+1] (run (some (atPhase (some .mask) v (d :: (m ++ w)) l r
      (true :: List.replicate m.length true) a []))) = _
    rw [h,ih]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

private lemma cells_append (a b : List DegreeCell) :
    degreeCells (a ++ b) = degreeCells a ++ degreeCells b := List.flatMap_append

private lemma seekPrefix (edit right : Bool) (skipped : List DegreeCell) (w other m saved : Word) (v : Cache) :
    ∃ b : Option Bool,
      run^[skipped.length] (some (oriented right (.seek edit right) v (degreeCells skipped ++ w)
        (List.replicate skipped.length true) other m saved)) =
        some (oriented right (.seek edit right) (b,v.2) w [] other m ((degreeCells skipped).reverse ++ saved)) := by
  induction skipped generalizing v saved with
  | nil => exact ⟨v.1,rfl⟩
  | cons c skipped ih =>
    let tail := degreeCells skipped ++ w
    let count := List.replicate skipped.length true
    have hs : run (some (oriented right (.seek edit right) v (c.1 :: c.2 :: tail) (true :: count) other m saved)) =
        some (oriented right (.seek edit right) (some c.2,v.2) tail count other m (c.2 :: c.1 :: saved)) := by
      change some (TM2.stepAux (program (.seek edit right)) _ _) = _
      cases right <;> simp [program,pop,present,bit,jump,TM2.stepAux,orientedStacks,position,registers,
        setWire,setLeft,setRight,setSaved]
    obtain ⟨b,hb⟩ := ih (c.2 :: c.1 :: saved) (some c.2,v.2)
    refine ⟨b,?_⟩
    rw [List.length_cons,iterate_succ_apply]
    change run^[skipped.length] (run (some (oriented right (.seek edit right) v (c.1 :: c.2 :: tail)
      (true :: count) other m saved))) = _
    rw [hs,hb]
    simp [degreeCells,List.append_assoc]

private def editedCell (edit accept : Bool) (c : DegreeCell) : DegreeCell :=
  if edit && accept then degreeCellNext c else c

private def allowedAfter (edit accept : Bool) (c : DegreeCell) : Bool :=
  if edit then accept else accept && !c.1

private lemma accessCell (edit right : Bool) (c : DegreeCell) (w other m s : Word) (v : Cache) :
    run (some (oriented right (.seek edit right) v (c.1 :: c.2 :: w) [] other m s)) =
      some (oriented right (.restore edit right)
        (some c.2,free v,allowedAfter edit (allowed v) c,c.1)
        ((editedCell edit (allowed v) c).1 :: (editedCell edit (allowed v) c).2 :: w) [] other m s) := by
  change some (TM2.stepAux (program (.seek edit right)) _ _) = _
  obtain ⟨b,f,g,h⟩ := v
  cases right <;> cases edit <;> cases g <;>
    simp [program,pop,present,bit,free,allowed,high,jump,TM2.stepAux,orientedStacks,position,registers,
      setWire,setLeft,setRight,editedCell,degreeCellNext,allowedAfter]

private lemma restorePrefix (edit right : Bool) (skipped : List DegreeCell) (w a other m : Word) (v : Cache) :
    run^[skipped.length+1] (some (oriented right (.restore edit right) v w a other m (degreeCells skipped).reverse)) =
      some (oriented right (afterRestore edit right) (none,v.2) (degreeCells skipped ++ w)
        (if edit then a else List.replicate skipped.length true ++ a) other m []) := by
  induction skipped using List.reverseRecOn generalizing w a v with
  | nil =>
    change some (TM2.stepAux (program (.restore edit right)) _ _) = _
    cases right <;> cases edit <;> simp [program,pop,present,jump,TM2.stepAux,orientedStacks,registers,setSaved,degreeCells]
  | append_singleton skipped c ih =>
    have hs : run (some (oriented right (.restore edit right) v w a other m (c.2 :: c.1 :: (degreeCells skipped).reverse))) =
        some (oriented right (.restore edit right) (some c.1,v.2) (c.1 :: c.2 :: w)
          (if edit then a else true :: a) other m (degreeCells skipped).reverse) := by
      change some (TM2.stepAux (program (.restore edit right)) _ _) = _
      cases edit <;> cases right <;> simp [program,pop,present,bit,jump,TM2.stepAux,position,
        orientedStacks,registers,setSaved,setWire,setLeft,setRight]
    rw [List.length_append,List.length_singleton,iterate_succ_apply,cells_append,List.reverse_append]
    change run^[skipped.length+1]
      (run (some (oriented right (.restore edit right) v w a other m (c.2 :: c.1 :: (degreeCells skipped).reverse)))) = _
    rw [hs,ih]
    cases edit <;> simp [degreeCells,List.replicate_succ',List.append_assoc]

set_option backward.isDefEq.respectTransparency false in
private lemma runAccess (edit right : Bool) (cells : List DegreeCell) (i : ℕ) (hi : i < cells.length)
    (other m : Word) (v : Cache) :
    run^[2*i+2] (some (oriented right (.seek edit right) v (degreeCells cells) (List.replicate i true) other m [])) =
      some (oriented right (afterRestore edit right)
        (none,free v,allowedAfter edit (allowed v) cells[i],cells[i].1)
        (degreeCells (if edit && allowed v then cells.modify i degreeCellNext else cells))
        (if edit then [] else List.replicate i true) other m []) := by
  let pre := cells.take i
  let c := cells[i]
  let suf := cells.drop (i+1)
  have hPre : pre.length = i := List.length_take_of_le hi.le
  have hCells : pre ++ c :: suf = cells := by
    dsimp only [pre,c,suf]
    rw [← List.drop_eq_getElem_cons hi,List.take_append_drop]
  obtain ⟨b,hb⟩ := seekPrefix edit right pre (degreeCells (c :: suf)) other m [] v
  rw [hPre,List.append_nil,← cells_append,hCells] at hb
  have h₁ := accessCell edit right c (degreeCells suf) other m (degreeCells pre).reverse (b,v.2)
  have h₂ := restorePrefix edit right pre
    ((editedCell edit (allowed v) c).1 :: (editedCell edit (allowed v) c).2 :: degreeCells suf)
    [] other m (some c.2,free v,allowedAfter edit (allowed v) c,c.1)
  rw [hPre,List.append_nil] at h₂
  have ht : 2*i+2 = (i+1)+(1+i) := by omega
  rw [ht,iterate_add_apply run (i+1),iterate_add_apply run 1,hb,iterate_one]
  change run^[i+1] (run (some (oriented right (.seek edit right) (b,v.2)
    (c.1 :: c.2 :: degreeCells suf) [] other m (degreeCells pre).reverse))) = _
  rw [h₁,h₂]
  have hEq : pre ++ editedCell edit (allowed v) c :: suf =
      if edit && allowed v then cells.modify i degreeCellNext else cells := by
    by_cases h : (edit && allowed v) = true
    · simp [editedCell,h,List.modify_eq_take_cons_drop hi,pre,c,suf]
    · simpa [editedCell,h] using hCells
  rw [← hEq,cells_append]
  rfl

private lemma writeMask (m w n : Word) (v : Cache) :
    run^[m.length+1] (some (atPhase (some .writeMask) v w [] [] n m [])) =
      some (atPhase (some .writeWidth) (none,v.2)
        (false :: ((free v && !allowed v) :: (m.reverse ++ w))) [] []
        (List.replicate (m.length+1) true ++ n) [] []) := by
  induction m generalizing w n v with
  | nil =>
    change some (TM2.stepAux (program .writeMask) _ _) = _
    simp [program,pop,present,free,allowed,jump,TM2.stepAux,registers,setMask,setWire,setWidth]
  | cons b m ih =>
    have hs : run (some (atPhase (some .writeMask) v w [] [] n (b :: m) [])) =
        some (atPhase (some .writeMask) (some b,v.2) (b :: w) [] [] (true :: n) m []) := by
      change some (TM2.stepAux (program .writeMask) _ _) = _
      simp [program,pop,present,bit,jump,TM2.stepAux,registers,setMask,setWire,setWidth]
    rw [List.length_cons,iterate_succ_apply,hs,ih]
    simp only [List.reverse_cons,List.replicate_succ',List.append_assoc,List.singleton_append]
    rfl

private lemma writeWidth (i : ℕ) (w : Word) (v : Cache) :
    run^[i+1] (some (atPhase (some .writeWidth) v w [] [] (List.replicate i true) [] [])) =
      some (atPhase none (none,false,false,false) (List.replicate i true ++ w) [] [] [] [] []) := by
  induction i generalizing w v with
  | zero =>
    change some (TM2.stepAux (program .writeWidth) _ _) = _
    simp [program,pop,present,jump,TM2.stepAux,registers,setWidth]
  | succ i ih =>
    have hs : run (some (atPhase (some .writeWidth) v w [] [] (true :: List.replicate i true) [] [])) =
        some (atPhase (some .writeWidth) (some true,v.2) (true :: w) [] [] (List.replicate i true) [] []) := by
      change some (TM2.stepAux (program .writeWidth) _ _) = _
      simp [program,pop,present,jump,TM2.stepAux,registers,setWire,setWidth]
    rw [iterate_succ_apply]
    change run^[i+1] (run (some (atPhase (some .writeWidth) v w [] [] (true :: List.replicate i true) [] []))) = _
    rw [hs,ih,List.replicate_succ',List.append_assoc,List.singleton_append]

set_option backward.isDefEq.respectTransparency false in
private lemma trimSetup (a b : ℕ) (f : Bool) (mask table : Word) :
    run^[mask.length+1 + (mask.length+1 + (1 + (b+1+(a+1))))]
      (some (atPhase (some (.index false)) (none,false,false,false)
        (List.replicate a true ++ false :: (List.replicate b true ++ false :: (f :: frameWord mask table)))
        [] [] [] [] [])) =
      some (oriented false (.seek false false) (none,f,f,false) table
        (List.replicate a true) (List.replicate b true) mask.reverse []) := by
  rw [iterate_add_apply run (mask.length+1),iterate_add_apply run (mask.length+1),
    iterate_add_apply run 1,iterate_add_apply run (b+1)]
  have hl := readIndex false a (List.replicate b true ++ false :: (f :: frameWord mask table))
    [] [] (none,false,false,false)
  have hr := readIndex true b (f :: frameWord mask table) [] (List.replicate a true)
    (some false,false,false,false)
  simp only [oriented,orientedStacks,Bool.false_eq_true,ite_false,ite_true,List.append_nil] at hl hr
  rw [hl,hr,iterate_one]
  change run^[mask.length+1] (run^[mask.length+1] (run
    (some (atPhase (some .flag) (some false,false,false,false) (f :: frameWord mask table)
      (List.replicate a true) (List.replicate b true) [] [] [])))) = _
  rw [readFlag]
  have hw := readWidth mask.length (mask ++ table) (List.replicate a true) (List.replicate b true) [] (some f,f,f,false)
  rw [List.append_nil] at hw
  change run^[mask.length+1] (run^[mask.length+1]
    (some (atPhase (some .width) (some f,f,f,false) (List.replicate mask.length true ++ false :: (mask ++ table))
      (List.replicate a true) (List.replicate b true) [] [] []))) = _
  rw [hw,readMask,List.append_nil]

private lemma trimFinish (mask table : Word) (v : Cache) :
    run^[mask.length+2 + (mask.length+1)] (some (atPhase (some .writeMask) v table [] [] [] mask.reverse [])) =
      some (atPhase none (none,false,false,false) (frameWord ((free v && !allowed v) :: mask) table) [] [] [] [] []) := by
  have hm := writeMask mask.reverse table [] v
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at hm
  rw [iterate_add_apply,hm]
  exact writeWidth (mask.length+1) _ _

/-- The two probes decide whether a free edge fits. The second pair of visits
performs the counter updates and releases the index stacks. -/
noncomputable def Machine.trimDegreeStep : Machine where
  tm := trimTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  bound := Polynomial.C 6 * Polynomial.X + Polynomial.C 10

set_option backward.isDefEq.respectTransparency false in
theorem Machine.runs_trimDegreeStep (cells : List DegreeCell) (mask : Word)
    (a b : ℕ) (ha : a < cells.length) (hb : b < cells.length) (f : Bool) :
    let accept := f && !cells[a].1 && !cells[b].1
    let next := if accept then (cells.modify a degreeCellNext).modify b degreeCellNext else cells
    Machine.trimDegreeStep.runs
      (List.replicate a true ++ false :: (List.replicate b true ++ false :: (f :: degreeStateWord cells mask)))
      (degreeStateWord next ((f && !accept) :: mask)) := by
  let accept := f && !cells[a].1 && !cells[b].1
  let afterA := if accept then cells.modify a degreeCellNext else cells
  let afterB := if accept then afterA.modify b degreeCellNext else afterA
  have hLen : afterA.length = cells.length := by simp [afterA,apply_ite List.length]
  have hB : b < afterA.length := hLen ▸ hb
  have heq : afterB = if accept then (cells.modify a degreeCellNext).modify b degreeCellNext else cells := by
    by_cases h : accept = true <;> simp [afterA,afterB,h]
  let input := List.replicate a true ++ false :: (List.replicate b true ++ false :: (f :: degreeStateWord cells mask))
  let output := degreeStateWord afterB ((f && !accept) :: mask)
  change Machine.trimDegreeStep.runs input (degreeStateWord
    (if accept then (cells.modify a degreeCellNext).modify b degreeCellNext else cells) ((f && !accept) :: mask))
  rw [← heq]
  change Machine.trimDegreeStep.runs input output
  let setup := mask.length+1 + (mask.length+1 + (1 + (b+1+(a+1))))
  let finish := mask.length+2 + (mask.length+1)
  let steps := finish + ((2*b+2) + ((2*a+2) + ((2*b+2) + ((2*a+2) + setup))))
  have hi : initList trimTM input = atPhase (some (.index false)) (none,false,false,false) input [] [] [] [] [] := by
    have hs : (initList trimTM input).stk = registers input [] [] [] [] [] := by funext k; cases k <;> rfl
    exact congrArg (fun S => (⟨some (.index false),(none,false,false,false),S⟩ : Cfg)) hs
  have ho : haltList trimTM output = atPhase none (none,false,false,false) output [] [] [] [] [] := by
    have hs : (haltList trimTM output).stk = registers output [] [] [] [] [] := by funext k; cases k <;> rfl
    exact congrArg (fun S => (⟨none,(none,false,false,false),S⟩ : Cfg)) hs
  refine ⟨⟨⟨steps,?_⟩,?_⟩⟩
  · change run^[steps] (some (initList trimTM (input.map (Equiv.refl Bool).symm))) =
      some (haltList trimTM (output.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm,Equiv.coe_refl,List.map_id,hi,ho,steps]
    have hSetup := trimSetup a b f mask (degreeCells cells)
    change run^[setup] (some (atPhase (some (.index false)) (none,false,false,false) input [] [] [] [] [])) = _ at hSetup
    rw [iterate_add_apply run finish,iterate_add_apply run (2*b+2),iterate_add_apply run (2*a+2),
      iterate_add_apply run (2*b+2),iterate_add_apply run (2*a+2),hSetup]
    have h₁ := runAccess false false cells a ha (List.replicate b true) mask.reverse (none,f,f,false)
    have h₂ := runAccess false true cells b hb (List.replicate a true) mask.reverse (none,f,f && !cells[a].1,cells[a].1)
    have h₃ := runAccess true false cells a ha (List.replicate b true) mask.reverse (none,f,accept,cells[b].1)
    have h₄ := runAccess true true afterA b hB [] mask.reverse (none,f,accept,cells[a].1)
    simp only [afterRestore,Bool.false_eq_true,ite_false,ite_true,Bool.false_and,Bool.true_and,
      allowedAfter,free,allowed] at h₁ h₂ h₃ h₄
    rw [h₁]
    change run^[finish] (run^[2*b+2] (run^[2*a+2] (run^[2*b+2]
      (some (oriented true (.seek false true) (none,f,f && !cells[a].1,cells[a].1) (degreeCells cells)
        (List.replicate b true) (List.replicate a true) mask.reverse []))))) = _
    rw [h₂]
    change run^[finish] (run^[2*b+2] (run^[2*a+2]
      (some (oriented false (.seek true false) (none,f,accept,cells[b].1) (degreeCells cells)
        (List.replicate a true) (List.replicate b true) mask.reverse [])))) = _
    rw [h₃]
    change run^[finish] (run^[2*b+2]
      (some (oriented true (.seek true true) (none,f,accept,cells[a].1) (degreeCells afterA)
        (List.replicate b true) [] mask.reverse []))) = _
    rw [h₄]
    exact trimFinish mask (degreeCells afterB) (none,f,accept,afterA[b].1)
  · change steps ≤ (Polynomial.C 6 * Polynomial.X + Polynomial.C 10).eval input.length
    simp only [steps,setup,finish,input,degreeStateWord,frameWord_length,degreeCells_length,
      Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      List.length_append,List.length_cons,List.length_replicate]
    omega

end BoundedWeights
