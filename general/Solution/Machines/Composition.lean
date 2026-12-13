module

public import Model
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Serial execution for polynomial-time stack machines.

The two-pass stack transfer and time analysis are adapted from
`forest-augmentation/Solution/Machines/Composition.lean` at revision `ff10561`.
-/

public section
set_option autoImplicit false

namespace WeightedECSS

open Finset
open Function Turing

private abbrev SerialStacks (m n : Machine) := m.tm.K ⊕ (n.tm.K ⊕ Unit)
private abbrev SerialLabels (m n : Machine) := m.tm.Λ ⊕ (n.tm.Λ ⊕ Bool)
private abbrev SerialState (m n : Machine) := m.tm.σ × n.tm.σ × Option Bool

private abbrev serialAlphabet (m n : Machine) : SerialStacks m n → Type
  | .inl k => m.tm.Γ k
  | .inr (.inl k) => n.tm.Γ k
  | .inr (.inr _) => Bool

private abbrev SerialStmt (m n : Machine) :=
  TM2.Stmt (serialAlphabet m n) (SerialLabels m n) (SerialState m n)

private abbrev SerialCfg (m n : Machine) :=
  TM2.Cfg (serialAlphabet m n) (SerialLabels m n) (SerialState m n)

private def serialLeftStmt (m n : Machine) : m.tm.Stmt → SerialStmt m n
  | .push k f q => .push (.inl k) (fun v => f v.1) (serialLeftStmt m n q)
  | .peek k f q => .peek (.inl k) (fun v a => (f v.1 a, v.2)) (serialLeftStmt m n q)
  | .pop k f q => .pop (.inl k) (fun v a => (f v.1 a, v.2)) (serialLeftStmt m n q)
  | .load f q => .load (fun v => (f v.1, v.2)) (serialLeftStmt m n q)
  | .branch f q r => .branch (fun v => f v.1) (serialLeftStmt m n q) (serialLeftStmt m n r)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto (fun _ => .inr (.inr false))

private def serialRightStmt (m n : Machine) : n.tm.Stmt → SerialStmt m n
  | .push k f q => .push (.inr (.inl k)) (fun v => f v.2.1) (serialRightStmt m n q)
  | .peek k f q => .peek (.inr (.inl k)) (fun v a => (v.1, f v.2.1 a, v.2.2)) (serialRightStmt m n q)
  | .pop k f q => .pop (.inr (.inl k)) (fun v a => (v.1, f v.2.1 a, v.2.2)) (serialRightStmt m n q)
  | .load f q => .load (fun v => (v.1, f v.2.1, v.2.2)) (serialRightStmt m n q)
  | .branch f q r => .branch (fun v => f v.2.1) (serialRightStmt m n q) (serialRightStmt m n r)
  | .goto f => .goto (fun v => .inr (.inl (f v.2.1)))
  | .halt => .halt

/-- Move the first output through a Boolean buffer. Two stack reversals
preserve symbol order and leave the previous machine's stacks empty. -/
private def serialTransferStmt (m n : Machine) : Bool → SerialStmt m n
  | false =>
    .pop (.inl m.tm.k₁) (fun v a => (v.1, v.2.1, a.map m.outputAlphabet))
      (.branch (fun v => v.2.2.isSome)
        (.push (.inr (.inr ())) (fun v => v.2.2.getD false) (.goto fun _ => .inr (.inr false)))
        (.goto fun _ => .inr (.inr true)))
  | true =>
    .pop (.inr (.inr ())) (fun v a => (v.1, v.2.1, a))
      (.branch (fun v => v.2.2.isSome)
        (.push (.inr (.inl n.tm.k₀)) (fun v => n.inputAlphabet.symm (v.2.2.getD false))
          (.goto fun _ => .inr (.inr true)))
        (.goto fun _ => .inr (.inl n.tm.main)))

private def serialLabelStmt (m n : Machine) : SerialLabels m n → SerialStmt m n
  | .inl l => serialLeftStmt m n (m.tm.m l)
  | .inr (.inl l) => serialRightStmt m n (n.tm.m l)
  | .inr (.inr b) => serialTransferStmt m n b

private abbrev serialTM (m n : Machine) : FinTM2 := by
  letI : Fintype m.tm.K := m.tm.kFin
  letI : Fintype n.tm.K := n.tm.kFin
  letI : Fintype m.tm.Λ := m.tm.ΛFin
  letI : Fintype n.tm.Λ := n.tm.ΛFin
  letI : Fintype m.tm.σ := m.tm.σFin
  letI : Fintype n.tm.σ := n.tm.σFin
  exact
    { K := SerialStacks m n
      k₀ := .inl m.tm.k₀
      k₁ := .inr (.inl n.tm.k₁)
      Γ := serialAlphabet m n
      Λ := SerialLabels m n
      main := .inl m.tm.main
      σ := SerialState m n
      initialState := (m.tm.initialState, n.tm.initialState, none)
      Γk₀Fin := m.tm.Γk₀Fin
      m := serialLabelStmt m n }

private def serialStackContents (m n : Machine) (a : ∀ k, List (m.tm.Γ k))
    (b : ∀ k, List (n.tm.Γ k)) (buf : Word) : ∀ k, List (serialAlphabet m n k)
  | .inl k => a k
  | .inr (.inl k) => b k
  | .inr (.inr _) => buf

private theorem serial_stack_update_left (m n : Machine) (a : ∀ k, List (m.tm.Γ k))
    (b : ∀ k, List (n.tm.Γ k)) (buf : Word) (k : m.tm.K) (xs : List (m.tm.Γ k)) :
    update (serialStackContents m n a b buf) (.inl k) xs =
      serialStackContents m n (update a k xs) b buf := by
  funext i
  rcases i with i | i
  · by_cases h : i = k
    · subst i
      simp [serialStackContents]
    · rw [update_of_ne (fun he => h (Sum.inl.inj he)), serialStackContents,
        serialStackContents, update_of_ne h]
  · rw [update_of_ne (by simp)]
    cases i <;> rfl

private theorem serial_stack_update_right (m n : Machine) (a : ∀ k, List (m.tm.Γ k))
    (b : ∀ k, List (n.tm.Γ k)) (buf : Word) (k : n.tm.K) (xs : List (n.tm.Γ k)) :
    update (serialStackContents m n a b buf) (.inr (.inl k)) xs =
      serialStackContents m n a (update b k xs) buf := by
  funext i
  rcases i with i | (i | u)
  · rw [update_of_ne (by simp)]
    rfl
  · by_cases h : i = k
    · subst i
      simp [serialStackContents]
    · rw [update_of_ne (fun he => h (Sum.inl.inj (Sum.inr.inj he))), serialStackContents,
        serialStackContents, update_of_ne h]
  · rw [update_of_ne (by simp)]
    rfl

private theorem serial_stack_update_buffer (m n : Machine) (a : ∀ k, List (m.tm.Γ k))
    (b : ∀ k, List (n.tm.Γ k)) (buf xs : Word) :
    update (serialStackContents m n a b buf) (.inr (.inr ())) xs =
      serialStackContents m n a b xs := by
  funext i
  rcases i with i | (i | u)
  · rw [update_of_ne (by simp)]
    rfl
  · rw [update_of_ne (by simp)]
    rfl
  · cases u
    simp [serialStackContents]

private def serialLeftCfg (m n : Machine) (c : m.tm.Cfg) : SerialCfg m n :=
  ⟨some (c.l.elim (.inr (.inr false)) Sum.inl), (c.var, n.tm.initialState, none),
    serialStackContents m n c.stk (fun _ => []) []⟩

private def serialRightCfg (m n : Machine) (c : n.tm.Cfg) : SerialCfg m n :=
  ⟨c.l.map (fun l => .inr (.inl l)), (m.tm.initialState, c.var, none),
    serialStackContents m n (fun _ => []) c.stk []⟩

private theorem serial_left_stmt_runs (m n : Machine) (q : m.tm.Stmt) (v : m.tm.σ)
    (S : ∀ k, List (m.tm.Γ k)) :
    TM2.stepAux (serialLeftStmt m n q) (v, n.tm.initialState, none)
      (serialStackContents m n S (fun _ => []) []) = serialLeftCfg m n (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [serialLeftStmt, TM2.stepAux, serial_stack_update_left, serialStackContents]
    exact ih _ _
  | peek k f q ih =>
    simp only [serialLeftStmt, TM2.stepAux, serialStackContents]
    exact ih _ _
  | pop k f q ih =>
    simp only [serialLeftStmt, TM2.stepAux, serial_stack_update_left, serialStackContents]
    exact ih _ _
  | load f q ih =>
    simp only [serialLeftStmt, TM2.stepAux]
    exact ih _ _
  | branch p q r hq hr =>
    cases h : p v
    · simp only [serialLeftStmt, TM2.stepAux, h, Bool.cond_false]
      exact hr _ _
    · simp only [serialLeftStmt, TM2.stepAux, h, Bool.cond_true]
      exact hq _ _
  | goto f => rfl
  | halt => rfl

private theorem serial_right_stmt_runs (m n : Machine) (q : n.tm.Stmt) (v : n.tm.σ)
    (S : ∀ k, List (n.tm.Γ k)) :
    TM2.stepAux (serialRightStmt m n q) (m.tm.initialState, v, none)
      (serialStackContents m n (fun _ => []) S []) = serialRightCfg m n (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [serialRightStmt, TM2.stepAux, serial_stack_update_right, serialStackContents]
    exact ih _ _
  | peek k f q ih =>
    simp only [serialRightStmt, TM2.stepAux, serialStackContents]
    exact ih _ _
  | pop k f q ih =>
    simp only [serialRightStmt, TM2.stepAux, serial_stack_update_right, serialStackContents]
    exact ih _ _
  | load f q ih =>
    simp only [serialRightStmt, TM2.stepAux]
    exact ih _ _
  | branch p q r hq hr =>
    cases h : p v
    · simp only [serialRightStmt, TM2.stepAux, h, Bool.cond_false]
      exact hr _ _
    · simp only [serialRightStmt, TM2.stepAux, h, Bool.cond_true]
      exact hq _ _
  | goto f => rfl
  | halt => rfl

private theorem serial_left_step (m n : Machine) (c c' : m.tm.Cfg) (h : m.tm.step c = some c') :
    (serialTM m n).step (serialLeftCfg m n c) = some (serialLeftCfg m n c') := by
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => simp [FinTM2.step] at h
  | some l =>
    have he : TM2.stepAux (m.tm.m l) v S = c' := Option.some.inj h
    subst c'
    change some (TM2.stepAux (serialLeftStmt m n (m.tm.m l)) (v, n.tm.initialState, none)
      (serialStackContents m n S (fun _ => []) [])) = _
    exact congrArg some (serial_left_stmt_runs m n _ _ _)

private theorem serial_right_step (m n : Machine) (c c' : n.tm.Cfg) (h : n.tm.step c = some c') :
    (serialTM m n).step (serialRightCfg m n c) = some (serialRightCfg m n c') := by
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => simp [FinTM2.step] at h
  | some l =>
    have he : TM2.stepAux (n.tm.m l) v S = c' := Option.some.inj h
    subst c'
    change some (TM2.stepAux (serialRightStmt m n (n.tm.m l)) (m.tm.initialState, v, none)
      (serialStackContents m n (fun _ => []) S [])) = _
    exact congrArg some (serial_right_stmt_runs m n _ _ _)

private def serialOneStack (t : FinTM2) (k : t.K) (w : List (t.Γ k)) : ∀ i, List (t.Γ i) :=
  update (fun _ => []) k w

private theorem serial_one_stack_at (t : FinTM2) (k : t.K) (w : List (t.Γ k)) :
    serialOneStack t k w k = w := update_self _ _ _

private theorem serial_one_stack_update (t : FinTM2) (k : t.K) (w w' : List (t.Γ k)) :
    update (serialOneStack t k w) k w' = serialOneStack t k w' :=
  update_idem _ _ _

private theorem serial_one_stack_empty (t : FinTM2) (k : t.K) :
    serialOneStack t k [] = fun _ => [] := by
  funext i
  by_cases hi : i = k
  · subst i
    exact serial_one_stack_at t k []
  · exact update_of_ne hi _ _

private theorem serial_init_stack (t : FinTM2) (w : List (t.Γ t.k₀)) :
    (initList t w).stk = serialOneStack t t.k₀ w := by
  funext i
  by_cases hi : i = t.k₀
  · subst i
    simp [initList, serial_one_stack_at]
  · simp only [initList, dite_eq_right hi, serialOneStack, update_of_ne hi]

private theorem serial_halt_stack (t : FinTM2) (w : List (t.Γ t.k₁)) :
    (haltList t w).stk = serialOneStack t t.k₁ w := by
  funext i
  by_cases hi : i = t.k₁
  · subst i
    simp [haltList, serial_one_stack_at]
  · simp only [haltList, dite_eq_right hi, serialOneStack, update_of_ne hi]

private theorem serial_all_stacks_empty (m n : Machine) :
    serialStackContents m n (fun _ => []) (fun _ => []) [] = fun _ => [] := by
  funext k
  rcases k with k | (k | u) <;> rfl

private theorem serial_left_initial (m n : Machine) (w : List (m.tm.Γ m.tm.k₀)) :
    serialLeftCfg m n (initList m.tm w) = initList (serialTM m n) w := by
  have h :
      serialStackContents m n (serialOneStack m.tm m.tm.k₀ w) (fun _ => []) [] =
      serialOneStack (serialTM m n) (.inl m.tm.k₀) w := by
    change serialStackContents m n (update (fun _ => []) m.tm.k₀ w) (fun _ => []) [] = _
    rw [← serial_stack_update_left, serial_all_stacks_empty]
    rfl
  change (⟨some (.inl m.tm.main), (m.tm.initialState, n.tm.initialState, none),
    serialStackContents m n (initList m.tm w).stk (fun _ => []) []⟩ : SerialCfg m n) =
      ⟨some (.inl m.tm.main), (m.tm.initialState, n.tm.initialState, none),
        (initList (serialTM m n) w).stk⟩
  rw [serial_init_stack, serial_init_stack, h]

private theorem serial_right_final (m n : Machine) (w : List (n.tm.Γ n.tm.k₁)) :
    serialRightCfg m n (haltList n.tm w) = haltList (serialTM m n) w := by
  have h :
      serialStackContents m n (fun _ => []) (serialOneStack n.tm n.tm.k₁ w) [] =
      serialOneStack (serialTM m n) (.inr (.inl n.tm.k₁)) w := by
    change serialStackContents m n (fun _ => []) (update (fun _ => []) n.tm.k₁ w) [] = _
    rw [← serial_stack_update_right, serial_all_stacks_empty]
    rfl
  change (⟨none, (m.tm.initialState, n.tm.initialState, none),
    serialStackContents m n (fun _ => []) (haltList n.tm w).stk []⟩ : SerialCfg m n) =
      ⟨none, (m.tm.initialState, n.tm.initialState, none), (haltList (serialTM m n) w).stk⟩
  rw [serial_halt_stack, serial_halt_stack, h]

private def serialAtFirstTransfer (m n : Machine) (w buf : Word) (cached : Option Bool) : SerialCfg m n :=
  ⟨some (.inr (.inr false)), (m.tm.initialState, n.tm.initialState, cached),
    serialStackContents m n (serialOneStack m.tm m.tm.k₁ (w.map m.outputAlphabet.symm)) (fun _ => []) buf⟩

private def serialAtSecondTransfer (m n : Machine) (buf : Word) (w : List (n.tm.Γ n.tm.k₀))
    (cached : Option Bool) : SerialCfg m n :=
  ⟨some (.inr (.inr true)), (m.tm.initialState, n.tm.initialState, cached),
    serialStackContents m n (fun _ => []) (serialOneStack n.tm n.tm.k₀ w) buf⟩

private theorem serial_left_halt_enters_transfer (m n : Machine) (w : Word) :
    serialLeftCfg m n (haltList m.tm (w.map m.outputAlphabet.symm)) =
      serialAtFirstTransfer m n w [] none := by
  change (⟨some (.inr (.inr false)), (m.tm.initialState, n.tm.initialState, none),
    serialStackContents m n (haltList m.tm (w.map m.outputAlphabet.symm)).stk
      (fun _ => []) []⟩ : SerialCfg m n) = _
  rw [serial_halt_stack]
  rfl

private theorem serial_first_transfer_cons (m n : Machine) (b : Bool) (w buf : Word)
    (cached : Option Bool) :
    (serialTM m n).step (serialAtFirstTransfer m n (b :: w) buf cached) =
      some (serialAtFirstTransfer m n w (b :: buf) (some b)) := by
  change some (TM2.stepAux (serialTransferStmt m n false) (m.tm.initialState, n.tm.initialState, cached)
    (serialStackContents m n (serialOneStack m.tm m.tm.k₁ ((b :: w).map m.outputAlphabet.symm))
      (fun _ => []) buf)) = _
  simp [serialTransferStmt, TM2.stepAux, serialStackContents, serial_one_stack_at, serial_stack_update_left,
    serial_stack_update_buffer, serial_one_stack_update, serialAtFirstTransfer]

private theorem serial_first_transfer_empty (m n : Machine) (buf : Word) (cached : Option Bool) :
    (serialTM m n).step (serialAtFirstTransfer m n [] buf cached) =
      some (serialAtSecondTransfer m n buf [] none) := by
  change some (TM2.stepAux (serialTransferStmt m n false) (m.tm.initialState, n.tm.initialState, cached)
    (serialStackContents m n (serialOneStack m.tm m.tm.k₁ ([] : List (m.tm.Γ m.tm.k₁)))
      (fun _ => []) buf)) = _
  simp [serialTransferStmt, TM2.stepAux, serialStackContents, serial_stack_update_left,
    serial_one_stack_empty, serialAtSecondTransfer]

private theorem serial_second_transfer_cons (m n : Machine) (b : Bool) (buf : Word)
    (w : List (n.tm.Γ n.tm.k₀)) (cached : Option Bool) :
    (serialTM m n).step (serialAtSecondTransfer m n (b :: buf) w cached) =
      some (serialAtSecondTransfer m n buf (n.inputAlphabet.symm b :: w) (some b)) := by
  change some (TM2.stepAux (serialTransferStmt m n true) (m.tm.initialState, n.tm.initialState, cached)
    (serialStackContents m n (fun _ => []) (serialOneStack n.tm n.tm.k₀ w) (b :: buf))) = _
  simp [serialTransferStmt, TM2.stepAux, serialStackContents, serial_one_stack_at, serial_stack_update_right,
    serial_stack_update_buffer, serial_one_stack_update, serialAtSecondTransfer]

private theorem serial_second_transfer_empty (m n : Machine) (w : List (n.tm.Γ n.tm.k₀))
    (cached : Option Bool) :
    (serialTM m n).step (serialAtSecondTransfer m n [] w cached) = some (serialRightCfg m n (initList n.tm w)) := by
  change some (TM2.stepAux (serialTransferStmt m n true) (m.tm.initialState, n.tm.initialState, cached)
    (serialStackContents m n (fun _ => []) (serialOneStack n.tm n.tm.k₀ w) [])) = _
  simp [serialTransferStmt, TM2.stepAux, serialStackContents, serial_stack_update_buffer, serialRightCfg,
    serial_init_stack]
  exact ⟨rfl, rfl⟩

private theorem serial_first_transfer_runs (m n : Machine) (w buf : Word) (cached : Option Bool) :
    (fun c => c.bind (serialTM m n).step)^[w.length + 1] (some (serialAtFirstTransfer m n w buf cached)) =
      some (serialAtSecondTransfer m n (w.reverse ++ buf) [] none) := by
  induction w generalizing buf cached with
  | nil => exact serial_first_transfer_empty m n buf cached
  | cons b w ih =>
    change (fun c => c.bind (serialTM m n).step)^[(w.length + 1) + 1]
       (some (serialAtFirstTransfer m n (b :: w) buf cached)) = _
    rw [Function.iterate_succ_apply]
    change (fun c => c.bind (serialTM m n).step)^[w.length + 1]
      ((serialTM m n).step (serialAtFirstTransfer m n (b :: w) buf cached)) = _
    rw [serial_first_transfer_cons m n b w buf cached]
    exact (ih (b :: buf) (some b)).trans (by simp [List.reverse_cons, List.append_assoc])

private theorem serial_second_transfer_runs (m n : Machine) (buf : Word) (w : List (n.tm.Γ n.tm.k₀))
    (cached : Option Bool) :
    (fun c => c.bind (serialTM m n).step)^[buf.length + 1] (some (serialAtSecondTransfer m n buf w cached)) =
      some (serialRightCfg m n (initList n.tm (buf.reverse.map n.inputAlphabet.symm ++ w))) := by
  induction buf generalizing w cached with
  | nil => exact serial_second_transfer_empty m n w cached
  | cons b buf ih =>
    change (fun c => c.bind (serialTM m n).step)^[(buf.length + 1) + 1]
      (some (serialAtSecondTransfer m n (b :: buf) w cached)) = _
    rw [Function.iterate_succ_apply]
    change (fun c => c.bind (serialTM m n).step)^[buf.length + 1]
      ((serialTM m n).step (serialAtSecondTransfer m n (b :: buf) w cached)) = _
    rw [serial_second_transfer_cons m n b buf w cached]
    exact (ih (n.inputAlphabet.symm b :: w) (some b)).trans (by simp [List.reverse_cons, List.append_assoc])

private theorem serial_transfer_runs (m n : Machine) (w : Word) :
    (fun c => c.bind (serialTM m n).step)^[2 * w.length + 2]
      (some (serialLeftCfg m n (haltList m.tm (w.map m.outputAlphabet.symm)))) =
        some (serialRightCfg m n (initList n.tm (w.map n.inputAlphabet.symm))) := by
  have h₁ := serial_first_transfer_runs m n w [] none
  have h₂ := serial_second_transfer_runs m n w.reverse [] none
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h₁ h₂
  rw [show 2 * w.length + 2 = (w.length + 1) + (w.length + 1) by omega,
    serial_left_halt_enters_transfer, Function.iterate_add_apply, h₁, h₂]

private theorem lift_successful_iteration {A B : Type*} (f : A → Option A) (g : B → Option B)
    (embed : A → B) (hstep : ∀ a a', f a = some a' → g (embed a) = some (embed a'))
    (k : ℕ) (a a' : A) (h : (fun x => x.bind f)^[k] (some a) = some a') :
    (fun x => x.bind g)^[k] (some (embed a)) = some (embed a') := by
  induction k generalizing a' with
  | zero =>
    have he : a = a' := Option.some.inj h
    subst a'
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    cases hmid : (fun x => x.bind f)^[k] (some a) with
    | none =>
      rw [hmid] at h
      contradiction
    | some b =>
      rw [ih b hmid]
      rw [hmid] at h
      change f b = some a' at h
      exact hstep b a' h

private theorem serial_polynomial_mono (p : Polynomial ℕ) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro a b hab
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add (hp hab) (hq hab)
  | monomial n c =>
    intro a b hab
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab _)

private noncomputable def serialMachine (m n : Machine) (bound : Polynomial ℕ) : Machine where
  tm := serialTM m n
  inputAlphabet := m.inputAlphabet
  outputAlphabet := n.outputAlphabet
  finiteAlphabet := by
    intro k
    change Finite (serialAlphabet m n k)
    rcases k with k | (k | u)
    · exact m.finiteAlphabet k
    · exact n.finiteAlphabet k
    · exact inferInstanceAs (Finite Bool)
  bound := m.bound + Polynomial.C 2 * bound + Polynomial.C 2 + n.bound.comp bound

/-- Compose two machines using a polynomial bound on the intermediate
word. The first and second executions retain their original clocks, and
the transfer takes two passes over the intermediate word. -/
private theorem serial_machine_runs (m n : Machine) (bound : Polynomial ℕ)
    (input middle output : Word) (hm : m.runs input middle) (hn : n.runs middle output)
    (hsize : middle.length ≤ bound.eval input.length) :
    (serialMachine m n bound).runs input output := by
  obtain ⟨hm⟩ := hm
  obtain ⟨hn⟩ := hn
  let run (c : Option (serialTM m n).Cfg) : Option (serialTM m n).Cfg := c.bind (serialTM m n).step
  let leftInput := initList m.tm (input.map m.inputAlphabet.symm)
  let leftOutput := haltList m.tm (middle.map m.outputAlphabet.symm)
  let rightInput := initList n.tm (middle.map n.inputAlphabet.symm)
  let rightOutput := haltList n.tm (output.map n.outputAlphabet.symm)
  change StateTransition.EvalsToInTime m.tm.step leftInput (some leftOutput)
    (m.bound.eval input.length) at hm
  change StateTransition.EvalsToInTime n.tm.step rightInput (some rightOutput)
    (n.bound.eval middle.length) at hn
  have hleft : run^[hm.steps] (some (serialLeftCfg m n leftInput)) = some (serialLeftCfg m n leftOutput) :=
    lift_successful_iteration m.tm.step (serialTM m n).step (serialLeftCfg m n) (serial_left_step m n)
      hm.steps leftInput leftOutput hm.evals_in_steps
  have htransfer : run^[2 * middle.length + 2] (some (serialLeftCfg m n leftOutput)) =
      some (serialRightCfg m n rightInput) :=
    serial_transfer_runs m n middle
  have hright : run^[hn.steps] (some (serialRightCfg m n rightInput)) = some (serialRightCfg m n rightOutput) :=
    lift_successful_iteration n.tm.step (serialTM m n).step (serialRightCfg m n) (serial_right_step m n)
      hn.steps rightInput rightOutput hn.evals_in_steps
  refine ⟨⟨⟨hn.steps + (2 * middle.length + 2) + hm.steps, ?_⟩, ?_⟩⟩
  · change run^[hn.steps + (2 * middle.length + 2) + hm.steps]
      (some (initList (serialTM m n) (input.map m.inputAlphabet.symm))) =
        some (haltList (serialTM m n) (output.map n.outputAlphabet.symm))
    have hi : serialLeftCfg m n leftInput = initList (serialTM m n) (input.map m.inputAlphabet.symm) :=
      serial_left_initial m n _
    have hf : serialRightCfg m n rightOutput = haltList (serialTM m n) (output.map n.outputAlphabet.symm) :=
      serial_right_final m n _
    erw [← hi, ← hf, Function.iterate_add_apply, hleft, Function.iterate_add_apply, htransfer, hright]
    rfl
  · have hmTime := hm.steps_le_m
    have hnTime : hn.steps ≤ n.bound.eval (bound.eval input.length) :=
      hn.steps_le_m.trans (serial_polynomial_mono n.bound hsize)
    simp only [serialMachine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp]
    omega

private def tmStatementPushLimit {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => tmStatementPushLimit q + 1
  | .peek _ _ q => tmStatementPushLimit q
  | .pop _ _ q => tmStatementPushLimit q
  | .load _ q => tmStatementPushLimit q
  | .branch _ q r => max (tmStatementPushLimit q) (tmStatementPushLimit r)
  | .goto _ => 0
  | .halt => 0

private theorem tm_statement_stack_growth {K : Type*} [DecidableEq K]
    {Γ : K → Type*} {Λ σ : Type*} (q : TM2.Stmt Γ Λ σ)
    (v : σ) (stk : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v stk).stk k).length ≤ (stk k).length + tmStatementPushLimit q := by
  induction q generalizing v stk with
  | push j f q ih =>
    simp only [TM2.stepAux, tmStatementPushLimit]
    apply (ih v _).trans
    by_cases h : k = j
    · subst k
      rw [update_self, List.length_cons]
      omega
    · rw [update_of_ne h]
      omega
  | peek j f q ih => exact ih _ _
  | pop j f q ih =>
    simp only [TM2.stepAux, tmStatementPushLimit]
    apply (ih _ _).trans
    by_cases h : k = j
    · subst k
      rw [update_self]
      rw [List.length_tail]
      omega
    · rw [update_of_ne h]
  | load f q ih => exact ih _ _
  | branch f q r ihq ihr =>
    cases h : f v
    · simp only [TM2.stepAux, tmStatementPushLimit, h, Bool.cond_false]
      exact (ihr _ _).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · simp only [TM2.stepAux, tmStatementPushLimit, h, Bool.cond_true]
      exact (ihq _ _).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f => simp [tmStatementPushLimit]
  | halt => simp [tmStatementPushLimit]

private def tmPushLimit (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  ∑ l, tmStatementPushLimit (tm.m l)

private theorem tm_step_stack_growth (tm : FinTM2) (a b : tm.Cfg) (k : tm.K)
    (h : tm.step a = some b) : (b.stk k).length ≤ (a.stk k).length + tmPushLimit tm := by
  let _ : Fintype tm.Λ := tm.ΛFin
  rcases a with ⟨l, v, S⟩
  cases l with
  | none => simp [FinTM2.step] at h
  | some l =>
    have he : TM2.stepAux (tm.m l) v S = b := Option.some.inj h
    subst b
    have hl : tmStatementPushLimit (tm.m l) ≤ tmPushLimit tm := by
      unfold tmPushLimit
      exact single_le_sum (f := fun j => tmStatementPushLimit (tm.m j)) (fun _ _ => Nat.zero_le _) (mem_univ l)
    exact (tm_statement_stack_growth (tm.m l) v S k).trans (Nat.add_le_add_left hl _)

private theorem tm_run_stack_growth (tm : FinTM2) (k : tm.K) (steps : ℕ) (a b : tm.Cfg)
    (h : (fun c => c.bind tm.step)^[steps] (some a) = some b) :
    (b.stk k).length ≤ (a.stk k).length + steps * tmPushLimit tm := by
  induction steps generalizing b with
  | zero =>
    have he : a = b := Option.some.inj h
    subst b
    simp
  | succ steps ih =>
    rw [Function.iterate_succ_apply'] at h
    cases hmid : (fun c => c.bind tm.step)^[steps] (some a) with
    | none => rw [hmid] at h; contradiction
    | some middle =>
      rw [hmid] at h
      change tm.step middle = some b at h
      have hbefore := ih middle hmid
      have hlast := tm_step_stack_growth tm middle b k h
      rw [Nat.succ_mul]
      omega

noncomputable def Machine.outputLengthBound (m : Machine) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C (tmPushLimit m.tm) * m.bound

theorem Machine.output_length_le (m : Machine) (input output : Word)
    (h : m.runs input output) : output.length ≤ (Machine.outputLengthBound m).eval input.length := by
  obtain ⟨run⟩ := h
  let a := initList m.tm (input.map m.inputAlphabet.symm)
  let b := haltList m.tm (output.map m.outputAlphabet.symm)
  have hlen := tm_run_stack_growth m.tm m.tm.k₁ run.steps a b run.evals_in_steps
  have hinit (k : m.tm.K) : (a.stk k).length ≤ input.length := by
    change ((initList m.tm (input.map m.inputAlphabet.symm)).stk k).length ≤ _
    rw [serial_init_stack]
    by_cases he : k = m.tm.k₀
    · subst k
      rw [serial_one_stack_at, List.length_map]
    · simp [serialOneStack, update_of_ne he]
  have ha := hinit m.tm.k₁
  have hb : (b.stk m.tm.k₁).length = output.length := by
    change ((haltList m.tm (output.map m.outputAlphabet.symm)).stk m.tm.k₁).length = _
    rw [serial_halt_stack, serial_one_stack_at, List.length_map]
  rw [hb] at hlen
  have hsteps := Nat.mul_le_mul_right (tmPushLimit m.tm) run.steps_le_m
  simp only [Machine.outputLengthBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  rw [Nat.mul_comm (tmPushLimit m.tm)]
  omega

noncomputable def Machine.compose (m n : Machine) : Machine :=
  serialMachine m n (Machine.outputLengthBound m)

theorem Machine.runs_compose (m n : Machine) (input middle output : Word)
    (hm : m.runs input middle) (hn : n.runs middle output) :
    (Machine.compose m n).runs input output :=
  serial_machine_runs m n (Machine.outputLengthBound m) input middle output hm hn
    (Machine.output_length_le m input middle hm)

private theorem successful_halting_runs_agree {A : Type*} (step : A → Option A) (a b c : A)
    (n m : ℕ) (hb : (fun x => x.bind step)^[n] (some a) = some b)
    (hc : (fun x => x.bind step)^[m] (some a) = some c)
    (hstopB : step b = none) (hstopC : step c = none) : b = c := by
  wlog h : n ≤ m generalizing b c n m with H
  · exact (H c b m n hc hb hstopC hstopB (by omega)).symm
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  have hcomp :
      (fun x => x.bind step)^[k] (some b) = some c := by
    rw [hk, Nat.add_comm, Function.iterate_add_apply, hb] at hc
    exact hc
  cases k with
  | zero => exact Option.some.inj hcomp
  | succ k =>
    rw [Function.iterate_succ_apply, Option.bind_some, hstopB] at hcomp
    have he (i : ℕ) : (fun x => x.bind step)^[i] (none : Option A) = none := by
      induction i with
      | zero => rfl
      | succ i ih => simpa only [Function.iterate_succ_apply, Option.bind_none] using ih
    rw [he] at hcomp
    contradiction

theorem Machine.output_unique (m : Machine) (input first second : Word)
    (h₁ : m.runs input first) (h₂ : m.runs input second) : first = second := by
  obtain ⟨h₁⟩ := h₁
  obtain ⟨h₂⟩ := h₂
  let start := initList m.tm (input.map m.inputAlphabet.symm)
  let b := haltList m.tm (first.map m.outputAlphabet.symm)
  let c := haltList m.tm (second.map m.outputAlphabet.symm)
  have he := successful_halting_runs_agree m.tm.step start b c h₁.steps h₂.steps
    h₁.evals_in_steps h₂.evals_in_steps (by rfl) (by rfl)
  have hstack := congrArg (fun cfg : m.tm.Cfg => cfg.stk m.tm.k₁) he
  change (haltList m.tm (first.map m.outputAlphabet.symm)).stk m.tm.k₁ =
    (haltList m.tm (second.map m.outputAlphabet.symm)).stk m.tm.k₁ at hstack
  rw [serial_halt_stack, serial_one_stack_at, serial_halt_stack, serial_one_stack_at] at hstack
  have hword := congrArg (List.map m.outputAlphabet) hstack
  simpa [List.map_map, Function.comp_def] using hword

end WeightedECSS
