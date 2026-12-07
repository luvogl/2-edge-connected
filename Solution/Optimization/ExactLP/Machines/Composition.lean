module

public import Solution.Optimization.ExactLP.WordEncoding
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.WordEncoding

/-! # Serial composition and framing of polynomial-time machines -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset
open Function Turing

private abbrev SerialStacks (m n : PolyMachine) := m.tm.K ⊕ (n.tm.K ⊕ Unit)
private abbrev SerialLabels (m n : PolyMachine) := m.tm.Λ ⊕ (n.tm.Λ ⊕ Bool)
private abbrev SerialState (m n : PolyMachine) := m.tm.σ × n.tm.σ × Option Bool

private abbrev serialAlphabet (m n : PolyMachine) : SerialStacks m n → Type
  | .inl k => m.tm.Γ k
  | .inr (.inl k) => n.tm.Γ k
  | .inr (.inr _) => Bool

private abbrev SerialStmt (m n : PolyMachine) :=
  TM2.Stmt (serialAlphabet m n) (SerialLabels m n) (SerialState m n)

private abbrev SerialCfg (m n : PolyMachine) :=
  TM2.Cfg (serialAlphabet m n) (SerialLabels m n) (SerialState m n)

private def serialLeftStmt (m n : PolyMachine) : m.tm.Stmt → SerialStmt m n
  | .push k f q => .push (.inl k) (fun v => f v.1) (serialLeftStmt m n q)
  | .peek k f q => .peek (.inl k) (fun v a => (f v.1 a, v.2)) (serialLeftStmt m n q)
  | .pop k f q => .pop (.inl k) (fun v a => (f v.1 a, v.2)) (serialLeftStmt m n q)
  | .load f q => .load (fun v => (f v.1, v.2)) (serialLeftStmt m n q)
  | .branch f q r => .branch (fun v => f v.1) (serialLeftStmt m n q) (serialLeftStmt m n r)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto (fun _ => .inr (.inr false))

private def serialRightStmt (m n : PolyMachine) : n.tm.Stmt → SerialStmt m n
  | .push k f q => .push (.inr (.inl k)) (fun v => f v.2.1) (serialRightStmt m n q)
  | .peek k f q => .peek (.inr (.inl k)) (fun v a => (v.1, f v.2.1 a, v.2.2)) (serialRightStmt m n q)
  | .pop k f q => .pop (.inr (.inl k)) (fun v a => (v.1, f v.2.1 a, v.2.2)) (serialRightStmt m n q)
  | .load f q => .load (fun v => (v.1, f v.2.1, v.2.2)) (serialRightStmt m n q)
  | .branch f q r => .branch (fun v => f v.2.1) (serialRightStmt m n q) (serialRightStmt m n r)
  | .goto f => .goto (fun v => .inr (.inl (f v.2.1)))
  | .halt => .halt

/-- Move the first output through a Boolean buffer. Two stack reversals
preserve symbol order and leave the previous machine's stacks empty. -/
private def serialTransferStmt (m n : PolyMachine) : Bool → SerialStmt m n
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

private def serialLabelStmt (m n : PolyMachine) : SerialLabels m n → SerialStmt m n
  | .inl l => serialLeftStmt m n (m.tm.m l)
  | .inr (.inl l) => serialRightStmt m n (n.tm.m l)
  | .inr (.inr b) => serialTransferStmt m n b

private abbrev serialTM (m n : PolyMachine) : FinTM2 := by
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

private def serialStackContents (m n : PolyMachine) (a : ∀ k, List (m.tm.Γ k))
    (b : ∀ k, List (n.tm.Γ k)) (buf : Word) : ∀ k, List (serialAlphabet m n k)
  | .inl k => a k
  | .inr (.inl k) => b k
  | .inr (.inr _) => buf

private theorem serial_stack_update_left (m n : PolyMachine) (a : ∀ k, List (m.tm.Γ k))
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

private theorem serial_stack_update_right (m n : PolyMachine) (a : ∀ k, List (m.tm.Γ k))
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

private theorem serial_stack_update_buffer (m n : PolyMachine) (a : ∀ k, List (m.tm.Γ k))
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

private def serialLeftCfg (m n : PolyMachine) (c : m.tm.Cfg) : SerialCfg m n :=
  ⟨some (c.l.elim (.inr (.inr false)) Sum.inl), (c.var, n.tm.initialState, none),
    serialStackContents m n c.stk (fun _ => []) []⟩

private def serialRightCfg (m n : PolyMachine) (c : n.tm.Cfg) : SerialCfg m n :=
  ⟨c.l.map (fun l => .inr (.inl l)), (m.tm.initialState, c.var, none),
    serialStackContents m n (fun _ => []) c.stk []⟩

private theorem serial_left_stmt_runs (m n : PolyMachine) (q : m.tm.Stmt) (v : m.tm.σ)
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

private theorem serial_right_stmt_runs (m n : PolyMachine) (q : n.tm.Stmt) (v : n.tm.σ)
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

private theorem serial_left_step (m n : PolyMachine) (c c' : m.tm.Cfg) (h : m.tm.step c = some c') :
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

private theorem serial_right_step (m n : PolyMachine) (c c' : n.tm.Cfg) (h : n.tm.step c = some c') :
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

private theorem serial_all_stacks_empty (m n : PolyMachine) :
    serialStackContents m n (fun _ => []) (fun _ => []) [] = fun _ => [] := by
  funext k
  rcases k with k | (k | u) <;> rfl

private theorem serial_left_initial (m n : PolyMachine) (w : List (m.tm.Γ m.tm.k₀)) :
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

private theorem serial_right_final (m n : PolyMachine) (w : List (n.tm.Γ n.tm.k₁)) :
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

private def serialAtFirstTransfer (m n : PolyMachine) (w buf : Word) (cached : Option Bool) : SerialCfg m n :=
  ⟨some (.inr (.inr false)), (m.tm.initialState, n.tm.initialState, cached),
    serialStackContents m n (serialOneStack m.tm m.tm.k₁ (w.map m.outputAlphabet.symm)) (fun _ => []) buf⟩

private def serialAtSecondTransfer (m n : PolyMachine) (buf : Word) (w : List (n.tm.Γ n.tm.k₀))
    (cached : Option Bool) : SerialCfg m n :=
  ⟨some (.inr (.inr true)), (m.tm.initialState, n.tm.initialState, cached),
    serialStackContents m n (fun _ => []) (serialOneStack n.tm n.tm.k₀ w) buf⟩

private theorem serial_left_halt_enters_transfer (m n : PolyMachine) (w : Word) :
    serialLeftCfg m n (haltList m.tm (w.map m.outputAlphabet.symm)) =
      serialAtFirstTransfer m n w [] none := by
  change (⟨some (.inr (.inr false)), (m.tm.initialState, n.tm.initialState, none),
    serialStackContents m n (haltList m.tm (w.map m.outputAlphabet.symm)).stk
      (fun _ => []) []⟩ : SerialCfg m n) = _
  rw [serial_halt_stack]
  rfl

private theorem serial_first_transfer_cons (m n : PolyMachine) (b : Bool) (w buf : Word)
    (cached : Option Bool) :
    (serialTM m n).step (serialAtFirstTransfer m n (b :: w) buf cached) =
      some (serialAtFirstTransfer m n w (b :: buf) (some b)) := by
  change some (TM2.stepAux (serialTransferStmt m n false) (m.tm.initialState, n.tm.initialState, cached)
    (serialStackContents m n (serialOneStack m.tm m.tm.k₁ ((b :: w).map m.outputAlphabet.symm))
      (fun _ => []) buf)) = _
  simp [serialTransferStmt, TM2.stepAux, serialStackContents, serial_one_stack_at, serial_stack_update_left,
    serial_stack_update_buffer, serial_one_stack_update, serialAtFirstTransfer]

private theorem serial_first_transfer_empty (m n : PolyMachine) (buf : Word) (cached : Option Bool) :
    (serialTM m n).step (serialAtFirstTransfer m n [] buf cached) =
      some (serialAtSecondTransfer m n buf [] none) := by
  change some (TM2.stepAux (serialTransferStmt m n false) (m.tm.initialState, n.tm.initialState, cached)
    (serialStackContents m n (serialOneStack m.tm m.tm.k₁ ([] : List (m.tm.Γ m.tm.k₁)))
      (fun _ => []) buf)) = _
  simp [serialTransferStmt, TM2.stepAux, serialStackContents, serial_stack_update_left,
    serial_one_stack_empty, serialAtSecondTransfer]

private theorem serial_second_transfer_cons (m n : PolyMachine) (b : Bool) (buf : Word)
    (w : List (n.tm.Γ n.tm.k₀)) (cached : Option Bool) :
    (serialTM m n).step (serialAtSecondTransfer m n (b :: buf) w cached) =
      some (serialAtSecondTransfer m n buf (n.inputAlphabet.symm b :: w) (some b)) := by
  change some (TM2.stepAux (serialTransferStmt m n true) (m.tm.initialState, n.tm.initialState, cached)
    (serialStackContents m n (fun _ => []) (serialOneStack n.tm n.tm.k₀ w) (b :: buf))) = _
  simp [serialTransferStmt, TM2.stepAux, serialStackContents, serial_one_stack_at, serial_stack_update_right,
    serial_stack_update_buffer, serial_one_stack_update, serialAtSecondTransfer]

private theorem serial_second_transfer_empty (m n : PolyMachine) (w : List (n.tm.Γ n.tm.k₀))
    (cached : Option Bool) :
    (serialTM m n).step (serialAtSecondTransfer m n [] w cached) = some (serialRightCfg m n (initList n.tm w)) := by
  change some (TM2.stepAux (serialTransferStmt m n true) (m.tm.initialState, n.tm.initialState, cached)
    (serialStackContents m n (fun _ => []) (serialOneStack n.tm n.tm.k₀ w) [])) = _
  simp [serialTransferStmt, TM2.stepAux, serialStackContents, serial_stack_update_buffer, serialRightCfg,
    serial_init_stack]
  exact ⟨rfl, rfl⟩

private theorem serial_first_transfer_runs (m n : PolyMachine) (w buf : Word) (cached : Option Bool) :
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

private theorem serial_second_transfer_runs (m n : PolyMachine) (buf : Word) (w : List (n.tm.Γ n.tm.k₀))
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

private theorem serial_transfer_runs (m n : PolyMachine) (w : Word) :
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

private noncomputable def serialPolyMachine (m n : PolyMachine) (bound : Polynomial ℕ) : PolyMachine where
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
  timeBound := m.timeBound + Polynomial.C 2 * bound + Polynomial.C 2 + n.timeBound.comp bound

/-- Compose two machines using a polynomial bound on the intermediate
word. The first and second executions retain their original clocks, and
the transfer takes two passes over the intermediate word. -/
private theorem serial_poly_machine_computes (m n : PolyMachine) (bound : Polynomial ℕ)
    (input middle output : Word) (hm : m.computes input middle) (hn : n.computes middle output)
    (hsize : middle.length ≤ bound.eval input.length) :
    (serialPolyMachine m n bound).computes input output := by
  obtain ⟨hm⟩ := hm
  obtain ⟨hn⟩ := hn
  let run (c : Option (serialTM m n).Cfg) : Option (serialTM m n).Cfg := c.bind (serialTM m n).step
  let leftInput := initList m.tm (input.map m.inputAlphabet.symm)
  let leftOutput := haltList m.tm (middle.map m.outputAlphabet.symm)
  let rightInput := initList n.tm (middle.map n.inputAlphabet.symm)
  let rightOutput := haltList n.tm (output.map n.outputAlphabet.symm)
  change StateTransition.EvalsToInTime m.tm.step leftInput (some leftOutput)
    (m.timeBound.eval input.length) at hm
  change StateTransition.EvalsToInTime n.tm.step rightInput (some rightOutput)
    (n.timeBound.eval middle.length) at hn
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
    have hnTime : hn.steps ≤ n.timeBound.eval (bound.eval input.length) :=
      hn.steps_le_m.trans (serial_polynomial_mono n.timeBound hsize)
    simp only [serialPolyMachine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp]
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

private noncomputable def polyMachineOutputBound (m : PolyMachine) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C (tmPushLimit m.tm) * m.timeBound

private theorem poly_machine_output_length (m : PolyMachine) (input output : Word)
    (h : m.computes input output) : output.length ≤ (polyMachineOutputBound m).eval input.length := by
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
  simp only [polyMachineOutputBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  rw [Nat.mul_comm (tmPushLimit m.tm)]
  omega

private noncomputable def composePolyMachines (m n : PolyMachine) : PolyMachine :=
  serialPolyMachine m n (polyMachineOutputBound m)

private theorem compose_poly_machines_computes (m n : PolyMachine) (input middle output : Word)
    (hm : m.computes input middle) (hn : n.computes middle output) :
    (composePolyMachines m n).computes input output :=
  serial_poly_machine_computes m n (polyMachineOutputBound m) input middle output hm hn
    (poly_machine_output_length m input middle hm)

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

private theorem poly_machine_output_unique (m : PolyMachine) (input first second : Word)
    (h₁ : m.computes input first) (h₂ : m.computes input second) : first = second := by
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

private inductive FrameRegister
  | wire | context | counter | scratch
  deriving DecidableEq

private instance : Fintype FrameRegister where
  elems := {.wire, .context, .counter, .scratch}
  complete k := by cases k <;> simp

private inductive FramePhase
  | duplicate | readLength | readContext | readPayload | feed | unload
  | writePayload | writeContext | writeLength
  deriving DecidableEq

private instance : Fintype FramePhase where
  elems := {.duplicate, .readLength, .readContext, .readPayload, .feed, .unload,
    .writePayload, .writeContext, .writeLength}
  complete k := by cases k <;> simp

private abbrev FrameStack (m : PolyMachine) := m.tm.K ⊕ FrameRegister
private abbrev FrameLabel (m : PolyMachine) := m.tm.Λ ⊕ FramePhase
private abbrev FrameState (m : PolyMachine) := m.tm.σ × Option Bool

private abbrev frameAlphabet (m : PolyMachine) : FrameStack m → Type
  | .inl k => m.tm.Γ k
  | .inr _ => Bool

private abbrev FrameStmt (m : PolyMachine) :=
  TM2.Stmt (frameAlphabet m) (FrameLabel m) (FrameState m)

private abbrev FrameCfg (m : PolyMachine) :=
  TM2.Cfg (frameAlphabet m) (FrameLabel m) (FrameState m)

private def frameInnerStmt (m : PolyMachine) : m.tm.Stmt → FrameStmt m
  | .push k f q => .push (.inl k) (fun v => f v.1) (frameInnerStmt m q)
  | .peek k f q => .peek (.inl k) (fun v a => (f v.1 a, v.2)) (frameInnerStmt m q)
  | .pop k f q => .pop (.inl k) (fun v a => (f v.1 a, v.2)) (frameInnerStmt m q)
  | .load f q => .load (fun v => (f v.1, v.2)) (frameInnerStmt m q)
  | .branch f q r => .branch (fun v => f v.1) (frameInnerStmt m q) (frameInnerStmt m r)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto (fun _ => .inr .unload)

private def frameCache {m : PolyMachine} (v : FrameState m) : Bool := v.2.getD false

private def frameGoto {m : PolyMachine} (p : FramePhase) : FrameStmt m := .goto fun _ => .inr p

private def framePop {m : PolyMachine} (k : FrameRegister) (q : FrameStmt m) : FrameStmt m :=
  .pop (.inr k) (fun v a => (v.1, a)) q

private def frameMove {m : PolyMachine} (src dst : FrameRegister) (again : FramePhase)
    (finished : FrameStmt m) : FrameStmt m :=
  framePop src (.branch (fun v => v.2.isSome)
    (.push (.inr dst) frameCache (frameGoto again)) finished)

/-- The external registers hold the raw word, the retained context, a unary
counter, and a stack for reversing the payload in and out of the inner machine. -/
private def frameOuterStmt (m : PolyMachine) : FramePhase → FrameStmt m
  | .duplicate =>
    framePop .wire (.branch (fun v => v.2.isSome)
      (.push (.inr .context) frameCache (.push (.inr .scratch) frameCache (frameGoto .duplicate)))
      (frameGoto .feed))
  | .readLength =>
    framePop .wire (.branch (fun v => v.2.isSome)
      (.branch frameCache (.push (.inr .counter) (fun _ => true) (frameGoto .readLength))
        (frameGoto .readContext)) .halt)
  | .readContext =>
    framePop .counter (.branch (fun v => v.2.isSome)
      (frameMove .wire .context .readContext .halt)
      (frameGoto .readPayload))
  | .readPayload => frameMove .wire .scratch .readPayload (frameGoto .feed)
  | .feed =>
    framePop .scratch (.branch (fun v => v.2.isSome)
      (.push (.inl m.tm.k₀) (fun v => m.inputAlphabet.symm (frameCache v)) (frameGoto .feed))
      (.goto fun _ => .inl m.tm.main))
  | .unload =>
    .pop (.inl m.tm.k₁) (fun v a => (v.1, a.map m.outputAlphabet))
      (.branch (fun v => v.2.isSome)
        (.push (.inr .scratch) frameCache (frameGoto .unload))
        (frameGoto .writePayload))
  | .writePayload => frameMove .scratch .wire .writePayload (frameGoto .writeContext)
  | .writeContext =>
    framePop .context (.branch (fun v => v.2.isSome)
      (.push (.inr .wire) frameCache (.push (.inr .counter) (fun _ => true) (frameGoto .writeContext)))
      (.push (.inr .wire) (fun _ => false) (frameGoto .writeLength)))
  | .writeLength => frameMove .counter .wire .writeLength .halt

private def frameProgram (m : PolyMachine) : FrameLabel m → FrameStmt m
  | .inl l => frameInnerStmt m (m.tm.m l)
  | .inr p => frameOuterStmt m p

private def frameEntry (framed : Bool) : FramePhase := if framed then .readLength else .duplicate

private abbrev frameTM (m : PolyMachine) (framed : Bool) : FinTM2 := by
  letI : Fintype m.tm.K := m.tm.kFin
  letI : Fintype m.tm.Λ := m.tm.ΛFin
  letI : Fintype m.tm.σ := m.tm.σFin
  exact
    { K := FrameStack m
      k₀ := .inr .wire
      k₁ := .inr .wire
      Γ := frameAlphabet m
      Λ := FrameLabel m
      main := .inr (frameEntry framed)
      σ := FrameState m
      initialState := (m.tm.initialState, none)
      m := frameProgram m }

private def frameRegisters (wire context counter scratch : Word) : FrameRegister → Word
  | .wire => wire
  | .context => context
  | .counter => counter
  | .scratch => scratch

private def frameStacks (m : PolyMachine) (inner : ∀ k, List (m.tm.Γ k))
    (outer : FrameRegister → Word) : ∀ k, List (frameAlphabet m k)
  | .inl k => inner k
  | .inr k => outer k

private theorem frame_stacks_update_inner (m : PolyMachine) (inner : ∀ k, List (m.tm.Γ k))
    (outer : FrameRegister → Word) (k : m.tm.K) (xs : List (m.tm.Γ k)) :
    update (frameStacks m inner outer) (.inl k) xs = frameStacks m (update inner k xs) outer := by
  funext i
  rcases i with i | i
  · by_cases h : i = k
    · subst i
      simp [frameStacks]
    · rw [update_of_ne (fun he => h (Sum.inl.inj he)), frameStacks, frameStacks, update_of_ne h]
  · rw [update_of_ne (by simp)]
    rfl

private theorem frame_stacks_update_outer (m : PolyMachine) (inner : ∀ k, List (m.tm.Γ k))
    (outer : FrameRegister → Word) (k : FrameRegister) (xs : Word) :
    update (frameStacks m inner outer) (.inr k) xs = frameStacks m inner (Function.update outer k xs) := by
  funext i
  rcases i with i | i
  · rw [update_of_ne (by simp)]
    rfl
  · by_cases h : i = k
    · subst i
      simp [frameStacks]
    · rw [update_of_ne (fun he => h (Sum.inr.inj he)), frameStacks, frameStacks, Function.update_of_ne h]

private theorem frame_registers_write_wire (w c n s v : Word) :
    Function.update (frameRegisters w c n s) .wire v = frameRegisters v c n s := by
  funext k
  cases k <;> rfl

private theorem frame_registers_write_context (w c n s v : Word) :
    Function.update (frameRegisters w c n s) .context v = frameRegisters w v n s := by
  funext k
  cases k <;> rfl

private theorem frame_registers_write_counter (w c n s v : Word) :
    Function.update (frameRegisters w c n s) .counter v = frameRegisters w c v s := by
  funext k
  cases k <;> rfl

private theorem frame_registers_write_scratch (w c n s v : Word) :
    Function.update (frameRegisters w c n s) .scratch v = frameRegisters w c n v := by
  funext k
  cases k <;> rfl

private abbrev frameAt (m : PolyMachine) (p : FramePhase) (cache : Option Bool) (w c n s : Word)
    (inner : ∀ k, List (m.tm.Γ k) := fun _ => []) : FrameCfg m :=
  ⟨some (.inr p), (m.tm.initialState, cache), frameStacks m inner (frameRegisters w c n s)⟩

private def frameInnerCfg (m : PolyMachine) (outer : FrameRegister → Word) (c : m.tm.Cfg) : FrameCfg m :=
  ⟨some (c.l.elim (.inr .unload) Sum.inl), (c.var, none), frameStacks m c.stk outer⟩

private theorem frame_inner_stmt_runs (m : PolyMachine) (outer : FrameRegister → Word)
    (q : m.tm.Stmt) (v : m.tm.σ) (S : ∀ k, List (m.tm.Γ k)) :
    TM2.stepAux (frameInnerStmt m q) (v, none) (frameStacks m S outer) =
      frameInnerCfg m outer (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [frameInnerStmt, TM2.stepAux, frame_stacks_update_inner, frameStacks]
    exact ih _ _
  | peek k f q ih =>
    simp only [frameInnerStmt, TM2.stepAux, frameStacks]
    exact ih _ _
  | pop k f q ih =>
    simp only [frameInnerStmt, TM2.stepAux, frame_stacks_update_inner, frameStacks]
    exact ih _ _
  | load f q ih =>
    simp only [frameInnerStmt, TM2.stepAux]
    exact ih _ _
  | branch p q r hq hr =>
    cases h : p v
    · simp only [frameInnerStmt, TM2.stepAux, h, Bool.cond_false]
      exact hr _ _
    · simp only [frameInnerStmt, TM2.stepAux, h, Bool.cond_true]
      exact hq _ _
  | goto f => rfl
  | halt => rfl

private theorem frame_inner_step (m : PolyMachine) (framed : Bool) (outer : FrameRegister → Word)
    (c c' : m.tm.Cfg) (h : m.tm.step c = some c') :
    (frameTM m framed).step (frameInnerCfg m outer c) = some (frameInnerCfg m outer c') := by
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => simp [FinTM2.step] at h
  | some l =>
    have he : TM2.stepAux (m.tm.m l) v S = c' := Option.some.inj h
    subst c'
    exact congrArg some (frame_inner_stmt_runs m outer _ _ _)

private abbrev frameRun (m : PolyMachine) (framed : Bool) : Option (FrameCfg m) → Option (FrameCfg m) :=
  fun c => c.bind (frameTM m framed).step

private theorem frame_run_after_step (m : PolyMachine) (framed : Bool) {a b c : FrameCfg m} {steps : ℕ}
    (hab : (frameTM m framed).step a = some b)
    (hbc : (frameRun m framed)^[steps] (some b) = some c) :
    (frameRun m framed)^[steps + 1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change (frameRun m framed)^[steps] ((frameTM m framed).step a) = some c
  rwa [hab]

private theorem frame_duplicate_cons (m : PolyMachine) (framed : Bool) (b : Bool)
    (w c s : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .duplicate cache (b :: w) c [] s) =
      some (frameAt m .duplicate (some b) w (b :: c) [] (b :: s)) := by
  change some (TM2.stepAux (frameOuterStmt m .duplicate) _ _) = _
  simp only [frameOuterStmt, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto,
    frame_stacks_update_outer, frame_registers_write_wire, frame_registers_write_context,
    frame_registers_write_scratch]

private theorem frame_duplicate_empty (m : PolyMachine) (framed : Bool)
    (c s : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .duplicate cache [] c [] s) =
      some (frameAt m .feed none [] c [] s) := by
  change some (TM2.stepAux (frameOuterStmt m .duplicate) _ _) = _
  simp only [frameOuterStmt, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, frameGoto, frame_stacks_update_outer,
    frame_registers_write_wire]

private theorem frame_duplicate_runs (m : PolyMachine) (framed : Bool)
    (w c s : Word) (cache : Option Bool) :
    (frameRun m framed)^[w.length + 1] (some (frameAt m .duplicate cache w c [] s)) =
      some (frameAt m .feed none [] (w.reverse ++ c) [] (w.reverse ++ s)) := by
  induction w generalizing c s cache with
  | nil => exact frame_duplicate_empty m framed c s cache
  | cons b w ih =>
    apply frame_run_after_step m framed (frame_duplicate_cons m framed b w c s cache)
    simpa only [List.reverse_cons, List.length_cons, List.append_eq_has_append, List.append_assoc, List.singleton_append] using ih (b :: c) (b :: s) (some b)

private theorem frame_read_length_cons (m : PolyMachine) (framed : Bool)
    (w n : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .readLength cache (true :: w) [] n []) =
      some (frameAt m .readLength (some true) w [] (true :: n) []) := by
  change some (TM2.stepAux (frameOuterStmt m .readLength) _ _) = _
  simp only [frameOuterStmt, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto,
    frame_stacks_update_outer, frame_registers_write_wire, frame_registers_write_counter]

private theorem frame_read_length_delimiter (m : PolyMachine) (framed : Bool)
    (w n : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .readLength cache (false :: w) [] n []) =
      some (frameAt m .readContext (some false) w [] n []) := by
  change some (TM2.stepAux (frameOuterStmt m .readLength) _ _) = _
  simp only [frameOuterStmt, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, Bool.cond_false, frameCache, Option.getD_some,
    frameGoto, frame_stacks_update_outer, frame_registers_write_wire]

private theorem frame_read_length_runs (m : PolyMachine) (framed : Bool)
    (k : ℕ) (w n : Word) (cache : Option Bool) :
    (frameRun m framed)^[k + 1]
      (some (frameAt m .readLength cache (List.replicate k true ++ false :: w) [] n [])) =
      some (frameAt m .readContext (some false) w [] (List.replicate k true ++ n) []) := by
  induction k generalizing n cache with
  | zero => exact frame_read_length_delimiter m framed w n cache
  | succ k ih =>
    apply frame_run_after_step m framed (frame_read_length_cons m framed _ n cache)
    simpa only [List.replicate_succ', List.append_eq_has_append, List.append_assoc, List.singleton_append] using ih (true :: n) (some true)

private theorem frame_read_context_cons (m : PolyMachine) (framed : Bool) (b : Bool)
    (w c n : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .readContext cache (b :: w) c (true :: n) []) =
      some (frameAt m .readContext (some b) w (b :: c) n []) := by
  change some (TM2.stepAux (frameOuterStmt m .readContext) _ _) = _
  simp only [frameOuterStmt, frameMove, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto,
    frame_stacks_update_outer, frame_registers_write_counter, frame_registers_write_wire,
    frame_registers_write_context]

private theorem frame_read_context_empty (m : PolyMachine) (framed : Bool)
    (w c : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .readContext cache w c [] []) =
      some (frameAt m .readPayload none w c [] []) := by
  change some (TM2.stepAux (frameOuterStmt m .readContext) _ _) = _
  simp only [frameOuterStmt, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, frameGoto, frame_stacks_update_outer,
    frame_registers_write_counter]

private theorem frame_read_context_runs (m : PolyMachine) (framed : Bool)
    (context w c : Word) (cache : Option Bool) :
    (frameRun m framed)^[context.length + 1]
      (some (frameAt m .readContext cache (context ++ w) c (List.replicate context.length true) [])) =
      some (frameAt m .readPayload none w (context.reverse ++ c) [] []) := by
  induction context generalizing c cache with
  | nil => exact frame_read_context_empty m framed w c cache
  | cons b context ih =>
    apply frame_run_after_step m framed (frame_read_context_cons m framed b _ c _ cache)
    simpa only [List.reverse_cons, List.length_cons, List.append_eq_has_append, List.append_assoc, List.singleton_append] using ih (b :: c) (some b)

private theorem frame_read_payload_cons (m : PolyMachine) (framed : Bool) (b : Bool)
    (w c s : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .readPayload cache (b :: w) c [] s) =
      some (frameAt m .readPayload (some b) w c [] (b :: s)) := by
  change some (TM2.stepAux (frameOuterStmt m .readPayload) _ _) = _
  simp only [frameOuterStmt, frameMove, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto,
    frame_stacks_update_outer, frame_registers_write_wire, frame_registers_write_scratch]

private theorem frame_read_payload_empty (m : PolyMachine) (framed : Bool)
    (c s : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .readPayload cache [] c [] s) =
      some (frameAt m .feed none [] c [] s) := by
  change some (TM2.stepAux (frameOuterStmt m .readPayload) _ _) = _
  simp only [frameOuterStmt, frameMove, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, frameGoto, frame_stacks_update_outer,
    frame_registers_write_wire]

private theorem frame_read_payload_runs (m : PolyMachine) (framed : Bool)
    (w c s : Word) (cache : Option Bool) :
    (frameRun m framed)^[w.length + 1] (some (frameAt m .readPayload cache w c [] s)) =
      some (frameAt m .feed none [] c [] (w.reverse ++ s)) := by
  induction w generalizing s cache with
  | nil => exact frame_read_payload_empty m framed c s cache
  | cons b w ih =>
    apply frame_run_after_step m framed (frame_read_payload_cons m framed b w c s cache)
    simpa only [List.reverse_cons, List.length_cons, List.append_eq_has_append, List.append_assoc, List.singleton_append] using ih (b :: s) (some b)

private theorem frame_one_stack_update (t : FinTM2) (k : t.K) (a b : List (t.Γ k)) :
    update (serialOneStack t k a) k b = serialOneStack t k b := by
  simp only [serialOneStack, update_idem]

private theorem frame_feed_cons (m : PolyMachine) (framed : Bool) (b : Bool)
    (c s : Word) (a : List (m.tm.Γ m.tm.k₀)) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .feed cache [] c [] (b :: s) (serialOneStack m.tm m.tm.k₀ a)) =
      some (frameAt m .feed (some b) [] c [] s
        (serialOneStack m.tm m.tm.k₀ (m.inputAlphabet.symm b :: a))) := by
  change some (TM2.stepAux (frameOuterStmt m .feed) _ _) = _
  simp only [frameOuterStmt, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto,
    frame_stacks_update_outer, frame_registers_write_scratch, frame_stacks_update_inner,
    serial_one_stack_at, frame_one_stack_update]

private theorem frame_feed_empty (m : PolyMachine) (framed : Bool)
    (c : Word) (a : List (m.tm.Γ m.tm.k₀)) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .feed cache [] c [] [] (serialOneStack m.tm m.tm.k₀ a)) =
      some (frameInnerCfg m (frameRegisters [] c [] []) (initList m.tm a)) := by
  change some (TM2.stepAux (frameOuterStmt m .feed) _ _) = _
  simp only [frameOuterStmt, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, frame_stacks_update_outer,
    frame_registers_write_scratch]
  unfold frameInnerCfg
  rw [serial_init_stack]
  rfl

private theorem frame_feed_runs (m : PolyMachine) (framed : Bool)
    (c s : Word) (a : List (m.tm.Γ m.tm.k₀)) (cache : Option Bool) :
    (frameRun m framed)^[s.length + 1]
      (some (frameAt m .feed cache [] c [] s (serialOneStack m.tm m.tm.k₀ a))) =
      some (frameInnerCfg m (frameRegisters [] c [] [])
        (initList m.tm (s.reverse.map m.inputAlphabet.symm ++ a))) := by
  induction s generalizing a cache with
  | nil => exact frame_feed_empty m framed c a cache
  | cons b s ih =>
    apply frame_run_after_step m framed (frame_feed_cons m framed b c s a cache)
    simpa only [List.reverse_cons, List.length_cons, List.map_append, List.map_singleton,
      List.append_assoc, List.singleton_append] using ih (m.inputAlphabet.symm b :: a) (some b)

private theorem frame_unload_cons (m : PolyMachine) (framed : Bool) (b : Bool)
    (c w s : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .unload cache [] c [] s
      (serialOneStack m.tm m.tm.k₁ ((b :: w).map m.outputAlphabet.symm))) =
      some (frameAt m .unload (some b) [] c [] (b :: s)
        (serialOneStack m.tm m.tm.k₁ (w.map m.outputAlphabet.symm))) := by
  change some (TM2.stepAux (frameOuterStmt m .unload) _ _) = _
  simp only [frameOuterStmt, TM2.stepAux, frameStacks, List.map_cons, serial_one_stack_at,
    List.head?_cons, Option.map_some, Equiv.apply_symm_apply, List.tail_cons, Option.isSome_some,
    Bool.cond_true, frameCache, Option.getD_some, frameGoto, frame_stacks_update_inner,
    frame_one_stack_update, frame_stacks_update_outer, frameRegisters, frame_registers_write_scratch]

private theorem frame_unload_empty (m : PolyMachine) (framed : Bool)
    (c s : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .unload cache [] c [] s
      (serialOneStack m.tm m.tm.k₁ [])) = some (frameAt m .writePayload none [] c [] s) := by
  change some (TM2.stepAux (frameOuterStmt m .unload) _ _) = _
  simp only [frameOuterStmt, TM2.stepAux, frameStacks, List.head?_nil, Option.map_none, List.tail_nil,
    Option.isSome_none, Bool.cond_false, frameGoto, frame_stacks_update_inner, serial_one_stack_empty]
  have he := serial_one_stack_empty m.tm m.tm.k₁
  change update (fun _ => []) m.tm.k₁ [] = (fun _ => []) at he
  rw [he]

private theorem frame_unload_runs (m : PolyMachine) (framed : Bool) (c w s : Word) (cache : Option Bool) :
    (frameRun m framed)^[w.length + 1]
      (some (frameAt m .unload cache [] c [] s (serialOneStack m.tm m.tm.k₁ (w.map m.outputAlphabet.symm)))) =
      some (frameAt m .writePayload none [] c [] (w.reverse ++ s)) := by
  induction w generalizing s cache with
  | nil => exact frame_unload_empty m framed c s cache
  | cons b w ih =>
    apply frame_run_after_step m framed (frame_unload_cons m framed b c w s cache)
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append] using
      ih (b :: s) (some b)

private theorem frame_write_payload_cons (m : PolyMachine) (framed : Bool) (b : Bool)
    (w c s : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .writePayload cache w c [] (b :: s)) =
      some (frameAt m .writePayload (some b) (b :: w) c [] s) := by
  change some (TM2.stepAux (frameOuterStmt m .writePayload) _ _) = _
  simp only [frameOuterStmt, frameMove, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto,
    frame_stacks_update_outer, frame_registers_write_wire, frame_registers_write_scratch]

private theorem frame_write_payload_empty (m : PolyMachine) (framed : Bool)
    (w c : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .writePayload cache w c [] []) =
      some (frameAt m .writeContext none w c [] []) := by
  change some (TM2.stepAux (frameOuterStmt m .writePayload) _ _) = _
  simp only [frameOuterStmt, frameMove, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, frameGoto, frame_stacks_update_outer,
    frame_registers_write_wire, frame_registers_write_scratch]

private theorem frame_write_payload_runs (m : PolyMachine) (framed : Bool) (w c s : Word) (cache : Option Bool) :
    (frameRun m framed)^[s.length + 1] (some (frameAt m .writePayload cache w c [] s)) =
      some (frameAt m .writeContext none (s.reverse ++ w) c [] []) := by
  induction s generalizing w cache with
  | nil => exact frame_write_payload_empty m framed w c cache
  | cons b s ih =>
    apply frame_run_after_step m framed (frame_write_payload_cons m framed b w c s cache)
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append] using
      ih (b :: w) (some b)

private theorem frame_write_context_cons (m : PolyMachine) (framed : Bool) (b : Bool)
    (w c n : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .writeContext cache w (b :: c) n []) =
      some (frameAt m .writeContext (some b) (b :: w) c (true :: n) []) := by
  change some (TM2.stepAux (frameOuterStmt m .writeContext) _ _) = _
  simp only [frameOuterStmt, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons, List.tail_cons,
    Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto, frame_stacks_update_outer,
    frame_registers_write_wire, frame_registers_write_context, frame_registers_write_counter]

private theorem frame_write_context_empty (m : PolyMachine) (framed : Bool)
    (w n : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .writeContext cache w [] n []) =
      some (frameAt m .writeLength none (false :: w) [] n []) := by
  change some (TM2.stepAux (frameOuterStmt m .writeContext) _ _) = _
  simp only [frameOuterStmt, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false, frameGoto, frame_stacks_update_outer, frame_registers_write_context,
    frame_registers_write_wire]

private theorem frame_write_context_runs (m : PolyMachine) (framed : Bool) (w c n : Word) (cache : Option Bool) :
    (frameRun m framed)^[c.length + 1] (some (frameAt m .writeContext cache w c n [])) =
      some (frameAt m .writeLength none (false :: (c.reverse ++ w)) [] (List.replicate c.length true ++ n) []) := by
  induction c generalizing w n cache with
  | nil => exact frame_write_context_empty m framed w n cache
  | cons b c ih =>
    apply frame_run_after_step m framed (frame_write_context_cons m framed b w c n cache)
    simpa only [List.reverse_cons, List.length_cons, List.replicate_succ', List.append_assoc,
      List.singleton_append] using ih (b :: w) (true :: n) (some b)

private theorem frame_write_length_cons (m : PolyMachine) (framed : Bool) (b : Bool)
    (w n : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .writeLength cache w [] (b :: n) []) =
      some (frameAt m .writeLength (some b) (b :: w) [] n []) := by
  change some (TM2.stepAux (frameOuterStmt m .writeLength) _ _) = _
  simp only [frameOuterStmt, frameMove, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, frameCache, Option.getD_some, frameGoto,
    frame_stacks_update_outer, frame_registers_write_wire, frame_registers_write_counter]

private theorem frame_write_length_empty (m : PolyMachine) (framed : Bool) (w : Word) (cache : Option Bool) :
    (frameTM m framed).step (frameAt m .writeLength cache w [] [] []) =
      some (haltList (frameTM m framed) w) := by
  change some (TM2.stepAux (frameOuterStmt m .writeLength) _ _) = _
  simp only [frameOuterStmt, frameMove, framePop, TM2.stepAux, frameStacks, frameRegisters, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, frame_stacks_update_outer, frame_registers_write_counter]
  have hs : (haltList (frameTM m framed) w).stk =
      frameStacks m (fun _ => []) (frameRegisters w [] [] []) := by
    funext k
    rcases k with k | k
    · rfl
    · cases k <;> rfl
  exact congrArg (fun S => some (⟨none, (m.tm.initialState, none), S⟩ : FrameCfg m)) hs.symm

private theorem frame_write_length_runs (m : PolyMachine) (framed : Bool) (w n : Word) (cache : Option Bool) :
    (frameRun m framed)^[n.length + 1] (some (frameAt m .writeLength cache w [] n [])) =
      some (haltList (frameTM m framed) (n.reverse ++ w)) := by
  induction n generalizing w cache with
  | nil => exact frame_write_length_empty m framed w cache
  | cons b n ih =>
    apply frame_run_after_step m framed (frame_write_length_cons m framed b w n cache)
    exact (ih (b :: w) (some b)).trans (by
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      rfl)

private theorem frame_initial (m : PolyMachine) (framed : Bool) (w : Word) :
    initList (frameTM m framed) w = frameAt m (frameEntry framed) none w [] [] [] := by
  have hs : (initList (frameTM m framed) w).stk =
      frameStacks m (fun _ => []) (frameRegisters w [] [] []) := by
    funext k
    rcases k with k | k
    · rfl
    · cases k <;> rfl
  exact congrArg (fun S => (⟨some (.inr (frameEntry framed)), (m.tm.initialState, none), S⟩ :
    FrameCfg m)) hs

private theorem frame_prepare_unframed (m : PolyMachine) (w : Word) :
    (frameRun m false)^[w.length + 1 + (w.length + 1)]
      (some (initList (frameTM m false) w)) =
      some (frameInnerCfg m (frameRegisters [] w.reverse [] []) (initList m.tm (w.map m.inputAlphabet.symm))) := by
  have hd := frame_duplicate_runs m false w [] [] none
  rw [List.append_nil] at hd
  have hf := frame_feed_runs m false w.reverse w.reverse [] none
  rw [List.reverse_reverse, List.length_reverse, List.append_nil, serial_one_stack_empty] at hf
  change (frameRun m false)^[w.length + 1] (some (frameAt m .feed none [] w.reverse [] w.reverse)) = _ at hf
  rw [frame_initial, frameEntry, ite_eq_right (by decide), Function.iterate_add_apply, hd]
  exact hf

private theorem frame_prepare_framed (m : PolyMachine) (context body : Word) :
    (frameRun m true)^[body.length + 1 + (body.length + 1) + (context.length + 1) + (context.length + 1)]
      (some (initList (frameTM m true) (slackContextWord context body))) =
      some (frameInnerCfg m (frameRegisters [] context.reverse [] [])
        (initList m.tm (body.map m.inputAlphabet.symm))) := by
  have h₁ := frame_read_length_runs m true context.length (context ++ body) [] none
  rw [List.append_nil] at h₁
  have h₂ := frame_read_context_runs m true context body [] (some false)
  rw [List.append_nil] at h₂
  have h₃ := frame_read_payload_runs m true body context.reverse [] none
  rw [List.append_nil] at h₃
  have h₄ := frame_feed_runs m true context.reverse body.reverse [] none
  rw [List.reverse_reverse, List.length_reverse, List.append_nil, serial_one_stack_empty] at h₄
  change (frameRun m true)^[body.length + 1] (some (frameAt m .feed none [] context.reverse [] body.reverse)) = _ at h₄
  rw [frame_initial, Function.iterate_add_apply]
  change (frameRun m true)^[body.length + 1 + (body.length + 1) + (context.length + 1)]
    ((frameRun m true)^[context.length + 1] (some (frameAt m .readLength none
      (List.replicate context.length true ++ false :: (context ++ body)) [] [] []))) = _
  rw [h₁, Function.iterate_add_apply, h₂, Function.iterate_add_apply, h₃]
  exact h₄

private theorem frame_finish (m : PolyMachine) (framed : Bool) (context body : Word) :
    (frameRun m framed)^[context.length + 1 + (context.length + 1) + (body.length + 1) + (body.length + 1)]
      (some (frameInnerCfg m (frameRegisters [] context.reverse [] [])
        (haltList m.tm (body.map m.outputAlphabet.symm)))) =
      some (haltList (frameTM m framed) (slackContextWord context body)) := by
  have hi : frameInnerCfg m (frameRegisters [] context.reverse [] []) (haltList m.tm (body.map m.outputAlphabet.symm)) =
      frameAt m .unload none [] context.reverse [] [] (serialOneStack m.tm m.tm.k₁ (body.map m.outputAlphabet.symm)) := by
    unfold frameInnerCfg
    rw [serial_halt_stack]
    rfl
  have h₁ := frame_unload_runs m framed context.reverse body [] none
  rw [List.append_nil] at h₁
  have h₂ := frame_write_payload_runs m framed [] context.reverse body.reverse none
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at h₂
  have h₃ := frame_write_context_runs m framed body context.reverse [] none
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at h₃
  have h₄ := frame_write_length_runs m framed (false :: (context ++ body)) (List.replicate context.length true) none
  rw [List.length_replicate, List.reverse_replicate] at h₄
  rw [hi, Function.iterate_add_apply, h₁, Function.iterate_add_apply, h₂, Function.iterate_add_apply, h₃]
  exact h₄

/-- With an unframed input, keep a copy of the original word. With a framed
input, run only on its payload and copy the context to the new frame. -/
private noncomputable def framePolyMachine (m : PolyMachine) (framed : Bool) : PolyMachine where
  tm := frameTM m framed
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := by
    intro k
    change Finite (frameAlphabet m k)
    rcases k with k | k
    · exact m.finiteAlphabet k
    · exact inferInstanceAs (Finite Bool)
  timeBound := m.timeBound + Polynomial.C 2 * polyMachineOutputBound m +
    Polynomial.C 4 * Polynomial.X + Polynomial.C 8

private theorem frame_machine_from_preparation (m : PolyMachine) (framed : Bool)
    (wire context body output : Word) (steps : ℕ)
    (hPre : (frameRun m framed)^[steps] (some (initList (frameTM m framed) wire)) =
      some (frameInnerCfg m (frameRegisters [] context.reverse [] []) (initList m.tm (body.map m.inputAlphabet.symm))))
    (hTime : steps ≤ 2 * wire.length + 4) (hContext : context.length ≤ wire.length)
    (hBody : body.length ≤ wire.length) (hm : m.computes body output) :
    (framePolyMachine m framed).computes wire (slackContextWord context output) := by
  have hSize := (poly_machine_output_length m body output hm).trans
    (serial_polynomial_mono (polyMachineOutputBound m) hBody)
  obtain ⟨run⟩ := hm
  have hInner : (frameRun m framed)^[run.steps]
      (some (frameInnerCfg m (frameRegisters [] context.reverse [] []) (initList m.tm (body.map m.inputAlphabet.symm)))) =
      some (frameInnerCfg m (frameRegisters [] context.reverse [] []) (haltList m.tm (output.map m.outputAlphabet.symm))) :=
    lift_successful_iteration m.tm.step (frameTM m framed).step
      (frameInnerCfg m (frameRegisters [] context.reverse [] [])) (frame_inner_step m framed _)
      run.steps _ _ run.evals_in_steps
  let finishSteps := context.length + 1 + (context.length + 1) + (output.length + 1) + (output.length + 1)
  refine ⟨⟨⟨finishSteps + run.steps + steps, ?_⟩, ?_⟩⟩
  · change (frameRun m framed)^[finishSteps + run.steps + steps]
      (some (initList (frameTM m framed) (wire.map (Equiv.refl Bool).symm))) =
      some (haltList (frameTM m framed) ((slackContextWord context output).map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, Function.iterate_add_apply, hPre, hInner]
    exact frame_finish m framed context output
  · have hInnerTime := run.steps_le_m.trans (serial_polynomial_mono m.timeBound hBody)
    simp only [framePolyMachine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    dsimp only [finishSteps] at *
    omega

private theorem frame_machine_retains_input (m : PolyMachine) (input output : Word)
    (hm : m.computes input output) :
    (framePolyMachine m false).computes input (slackContextWord input output) :=
  frame_machine_from_preparation m false input input input output _ (frame_prepare_unframed m input)
    (by omega) le_rfl le_rfl hm

private theorem frame_machine_maps_payload (m : PolyMachine) (context body output : Word)
    (hm : m.computes body output) :
    (framePolyMachine m true).computes (slackContextWord context body) (slackContextWord context output) := by
  apply frame_machine_from_preparation m true _ context body output _ (frame_prepare_framed m context body) _ _ _ hm
  all_goals rw [slack_context_word_length]; omega

private theorem unit_stack_update (xs ys : Word) : update (fun _ : Unit => xs) () ys = fun _ => ys := by
  funext u
  cases u
  rfl

end BoundedWeights.ExactLP
