module

public import Solution.Machines.BinaryValues
public import Solution.Machines.Framing
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.WordFolds
import Solution.Machines.WordTransforms
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-! Multiply binary naturals using a fixed-width shift-and-add fold.

Adapted from `forest-augmentation/Solution/Machines/BinaryArithmetic.lean` at revision `ff10561`.
-/

public section
set_option autoImplicit false

namespace WeightedECSS

open Function Turing

private lemma runs_unframe (context payload : Word) :
    Machine.dropUnaryPrefix.runs (frameWord context payload) (context ++ payload) := by
  simpa only [frameWord] using Machine.runs_dropUnaryPrefix context.length (context ++ payload)

@[expose] def binaryPairWord (pairs : List (Bool × Bool)) : Word :=
  pairs.flatMap fun p => [p.1, p.2]

private theorem binary_pair_word_length (pairs : List (Bool × Bool)) :
    (binaryPairWord pairs).length = 2 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    change (p.1 :: p.2 :: binaryPairWord ps).length = _
    simp only [List.length_cons, ih]
    omega

@[expose] def binaryAddBit (a b carry : Bool) : Bool := (a ^^ b) ^^ carry

@[expose] def binaryAddCarry (a b carry : Bool) : Bool :=
  (a && b) || (carry && (a || b))

private theorem binary_full_adder (a b carry : Bool) :
    2 * (binaryAddCarry a b carry).toNat + (binaryAddBit a b carry).toNat =
      a.toNat + b.toNat + carry.toNat := by
  cases a <;> cases b <;> cases carry <;> decide

@[expose] def multiplyBitPairs (active : Bool) : Bool → Bool → List (Bool × Bool) → List (Bool × Bool)
  | _, _, [] => []
  | carry, prior, (a, b) :: pairs =>
    let bit := active && b
    (binaryAddBit a bit carry, prior) :: multiplyBitPairs active (binaryAddCarry a bit carry) b pairs

theorem multiply_bit_pairs_length (active carry prior : Bool) (pairs : List (Bool × Bool)) :
    (multiplyBitPairs active carry prior pairs).length = pairs.length := by
  induction pairs generalizing carry prior with
  | nil => rfl
  | cons pair pairs ih =>
    obtain ⟨a, b⟩ := pair
    simp only [multiplyBitPairs, List.length_cons, ih]

@[expose] def binaryPairOutput (extract active carry prior : Bool) (pairs : List (Bool × Bool)) : Word :=
  if extract then pairs.map Prod.fst else binaryPairWord (multiplyBitPairs active carry prior pairs)

private theorem binary_pair_output_cons (extract active carry prior a b : Bool) (pairs : List (Bool × Bool)) :
    binaryPairOutput extract active carry prior ((a, b) :: pairs) =
      (if extract then [a] else [binaryAddBit a (active && b) carry, prior]) ++
        binaryPairOutput extract active (binaryAddCarry a (active && b) carry) b pairs := by
  cases extract <;> rfl

private inductive BinaryPairStack
  | wire | out
  deriving DecidableEq

private instance : Fintype BinaryPairStack where
  elems := {.wire, .out}
  complete k := by cases k <;> simp

private inductive BinaryPairPhase
  | flag | scan | print
  deriving DecidableEq

private instance : Fintype BinaryPairPhase where
  elems := {.flag, .scan, .print}
  complete p := by cases p <;> simp

private abbrev BinaryPairMemory := Option Bool × Bool × Bool × Bool × Bool
private abbrev BinaryPairStmt := TM2.Stmt (fun _ : BinaryPairStack => Bool) BinaryPairPhase BinaryPairMemory
private abbrev BinaryPairCfg := TM2.Cfg (fun _ : BinaryPairStack => Bool) BinaryPairPhase BinaryPairMemory

private def bpGoto (p : BinaryPairPhase) : BinaryPairStmt := .goto fun _ => p
private def bpPop (k : BinaryPairStack) (q : BinaryPairStmt) : BinaryPairStmt := .pop k (fun s bit => (bit, s.2)) q
private def bpPresent (s : BinaryPairMemory) : Bool := s.1.isSome
private def bpBit (s : BinaryPairMemory) : Bool := s.1.getD false
private def bpActive (s : BinaryPairMemory) : Bool := s.2.1
private def bpCarry (s : BinaryPairMemory) : Bool := s.2.2.1
private def bpPrior (s : BinaryPairMemory) : Bool := s.2.2.2.1
private def bpAccumulator (s : BinaryPairMemory) : Bool := s.2.2.2.2
private def bpRemember (s : BinaryPairMemory) : BinaryPairMemory :=
  (s.1, bpActive s, bpCarry s, bpPrior s, bpBit s)
private def bpUpdate (s : BinaryPairMemory) : BinaryPairMemory :=
  (s.1, bpActive s, binaryAddCarry (bpAccumulator s) (bpActive s && bpBit s) (bpCarry s), bpBit s, bpAccumulator s)

private def binaryPairProgram (extract : Bool) : BinaryPairPhase → BinaryPairStmt
  | .flag => .pop .wire (fun _ bit => (bit, bit.getD false, false, false, false))
      (.branch bpPresent (bpGoto .scan) .halt)
  | .scan => bpPop .wire (.branch bpPresent (.load bpRemember
      (bpPop .wire (.branch bpPresent
        (if extract then .push .out bpAccumulator (.load bpUpdate (bpGoto .scan))
         else .push .out (fun s => binaryAddBit (bpAccumulator s) (bpActive s && bpBit s) (bpCarry s))
           (.push .out bpPrior (.load bpUpdate (bpGoto .scan)))) .halt))) (bpGoto .print))
  | .print => bpPop .out (.branch bpPresent (.push .wire bpBit (bpGoto .print))
      (.load (fun _ => (none, false, false, false, false)) .halt))

private abbrev binaryPairTM (extract : Bool) : FinTM2 where
  K := BinaryPairStack
  k₀ := .wire
  k₁ := .wire
  Γ := fun _ => Bool
  Λ := BinaryPairPhase
  main := if extract then .scan else .flag
  σ := BinaryPairMemory
  initialState := (none, false, false, false, false)
  m := binaryPairProgram extract

private def bpStacks (wire out : Word) : BinaryPairStack → Word
  | .wire => wire
  | .out => out

private theorem bp_set_wire (w o v : Word) : update (bpStacks w o) .wire v = bpStacks v o := by
  funext k; cases k <;> rfl
private theorem bp_set_out (w o v : Word) : update (bpStacks w o) .out v = bpStacks w v := by
  funext k; cases k <;> rfl

private abbrev bpAt (phase : BinaryPairPhase) (mem : BinaryPairMemory) (w o : Word) : BinaryPairCfg :=
  ⟨some phase, mem, bpStacks w o⟩

private abbrev bpRun (extract : Bool) : Option BinaryPairCfg → Option BinaryPairCfg :=
  fun cfg => cfg.bind (binaryPairTM extract).step

private theorem bp_run_after {extract : Bool} {a b c : BinaryPairCfg} {n : ℕ}
    (hab : (binaryPairTM extract).step a = some b) (hbc : (bpRun extract)^[n] (some b) = some c) :
    (bpRun extract)^[n + 1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change (bpRun extract)^[n] ((binaryPairTM extract).step a) = some c
  rwa [hab]

private theorem bp_flag_step (active : Bool) (w : Word) :
    (binaryPairTM false).step (bpAt .flag (none, false, false, false, false) (active :: w) []) =
      some (bpAt .scan (some active, active, false, false, false) w []) := by
  change some (TM2.stepAux (binaryPairProgram false .flag) _ _) = _
  simp [binaryPairProgram, bpPresent, bpGoto, TM2.stepAux, bpStacks, bp_set_wire]

private theorem bp_scan_step (extract active carry prior last a b : Bool) (cache : Option Bool) (w out : Word) :
    (binaryPairTM extract).step (bpAt .scan (cache, active, carry, prior, last) (a :: b :: w) out) =
      some (bpAt .scan (some b, active, binaryAddCarry a (active && b) carry, b, a) w
        ((if extract then [a] else [binaryAddBit a (active && b) carry, prior]).reverse ++ out)) := by
  cases extract <;> change some (TM2.stepAux (binaryPairProgram _ .scan) _ _) = _
  all_goals simp [binaryPairProgram, bpPop, bpPresent, bpRemember, bpUpdate, bpActive, bpCarry, bpPrior,
    bpAccumulator, bpBit, bpGoto, TM2.stepAux, bpStacks, bp_set_wire, bp_set_out]

private theorem bp_scan_runs (extract active carry prior last : Bool) (cache : Option Bool) (pairs : List (Bool × Bool))
    (out : Word) :
    ∃ c p l : Bool, (bpRun extract)^[pairs.length + 1]
      (some (bpAt .scan (cache, active, carry, prior, last) (binaryPairWord pairs) out)) =
        some (bpAt .print (none, active, c, p, l) [] ((binaryPairOutput extract active carry prior pairs).reverse ++ out)) := by
  induction pairs generalizing carry prior last cache out with
  | nil =>
    refine ⟨carry, prior, last, ?_⟩
    change some (TM2.stepAux (binaryPairProgram extract .scan) (cache, active, carry, prior, last) _) = _
    cases extract <;> simp [binaryPairProgram, bpPop, bpPresent, bpGoto, TM2.stepAux, bpStacks, bp_set_wire,
      binaryPairOutput, binaryPairWord, multiplyBitPairs]
  | cons pair pairs ih =>
    obtain ⟨a, b⟩ := pair
    let chunk := if extract then [a] else [binaryAddBit a (active && b) carry, prior]
    obtain ⟨c, p, l, h⟩ := ih (binaryAddCarry a (active && b) carry) b a (some b) (chunk.reverse ++ out)
    refine ⟨c, p, l, ?_⟩
    change (bpRun extract)^[pairs.length + 1 + 1]
      (some (bpAt .scan (cache, active, carry, prior, last) (a :: b :: binaryPairWord pairs) out)) = _
    apply bp_run_after (bp_scan_step extract active carry prior last a b cache (binaryPairWord pairs) out)
    rw [binary_pair_output_cons, List.reverse_append, List.append_assoc]
    exact h

private theorem bp_print_runs (extract : Bool) (mem : BinaryPairMemory) (w out : Word) :
    (bpRun extract)^[out.length + 1] (some (bpAt .print mem w out)) =
      some (haltList (binaryPairTM extract) (out.reverse ++ w)) := by
  induction out generalizing w mem with
  | nil =>
    change some (TM2.stepAux (binaryPairProgram extract .print) _ _) = _
    simp only [binaryPairProgram, bpPop, bpPresent, TM2.stepAux, bpStacks, List.head?_nil, List.tail_nil,
      Option.isSome_none, Bool.cond_false, bp_set_out, List.reverse_nil, List.nil_append]
    have hs : (haltList (binaryPairTM extract) w).stk = bpStacks w [] := by funext k; cases k <;> rfl
    exact congrArg (fun S => some (⟨none, (none, false, false, false, false), S⟩ : BinaryPairCfg)) hs.symm
  | cons bit out ih =>
    have h : (binaryPairTM extract).step (bpAt .print mem w (bit :: out)) =
        some (bpAt .print (some bit, mem.2) (bit :: w) out) := by
      change some (TM2.stepAux (binaryPairProgram extract .print) _ _) = _
      simp [binaryPairProgram, bpPop, bpPresent, bpBit, bpGoto, TM2.stepAux, bpStacks, bp_set_wire, bp_set_out]
    apply bp_run_after h
    exact (ih (some bit, mem.2) (bit :: w)).trans (by rw [List.reverse_cons, List.append_assoc, List.singleton_append]; rfl)

noncomputable def binaryPairMachine (extract : Bool) : Machine where
  tm := binaryPairTM extract
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  bound := Polynomial.C 2 * Polynomial.X + Polynomial.C 3

@[expose] def binaryPairInput (extract active : Bool) (pairs : List (Bool × Bool)) : Word :=
  if extract then binaryPairWord pairs else active :: binaryPairWord pairs

theorem binary_pair_machine_computes (extract active : Bool) (pairs : List (Bool × Bool)) :
    (binaryPairMachine extract).runs (binaryPairInput extract active pairs)
      (binaryPairOutput extract (if extract then false else active) false false pairs) := by
  let w := binaryPairInput extract active pairs
  let factor := if extract then false else active
  let out := binaryPairOutput extract factor false false pairs
  let steps := out.length + 1 + (pairs.length + 1) + (if extract then 0 else 1)
  let cache := if extract then none else some active
  obtain ⟨c, p, l, hScan⟩ := bp_scan_runs extract factor false false false cache pairs []
  rw [List.append_nil] at hScan
  change (bpRun extract)^[pairs.length + 1]
    (some (bpAt .scan (cache, factor, false, false, false) (binaryPairWord pairs) [])) =
      some (bpAt .print (none, factor, c, p, l) [] out.reverse) at hScan
  have hPrint := bp_print_runs extract (none, factor, c, p, l) [] out.reverse
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at hPrint
  refine ⟨⟨⟨steps, ?_⟩, ?_⟩⟩
  · have hi : initList (binaryPairTM extract) w =
        bpAt (if extract then .scan else .flag) (none, false, false, false, false) w [] := by
      have hs : (initList (binaryPairTM extract) w).stk = bpStacks w [] := by funext k; cases k <;> rfl
      exact congrArg (fun S => (⟨some (if extract then .scan else .flag), (none, false, false, false, false), S⟩ :
        BinaryPairCfg)) hs
    change (bpRun extract)^[steps] (some (initList (binaryPairTM extract) (w.map (Equiv.refl Bool).symm))) =
      some (haltList (binaryPairTM extract) (out.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, hi, steps]
    cases extract
    · simp only [Bool.false_eq_true, ite_false, w, binaryPairInput]
      simp only [cache, factor, Bool.false_eq_true, ite_false] at hScan hPrint
      apply bp_run_after (bp_flag_step active _)
      rw [Function.iterate_add_apply, hScan]
      exact hPrint
    · simp only [ite_true, Nat.add_zero, w, binaryPairInput]
      simp only [cache, factor, ite_true] at hScan hPrint
      rw [Function.iterate_add_apply, hScan]
      exact hPrint
  · have hOut : out.length ≤ 2 * pairs.length := by
      cases extract
      · simp only [out, binaryPairOutput, Bool.false_eq_true, ite_false, binary_pair_word_length, multiply_bit_pairs_length,
          le_refl]
      · simp only [out, binaryPairOutput, ite_true, List.length_map]
        omega
    have hIn : 2 * pairs.length ≤ w.length := by
      cases extract <;> simp [w, binaryPairInput, binary_pair_word_length]
    simp only [binaryPairMachine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change steps ≤ 2 * w.length + 3
    have hSelect : (if extract then 0 else 1) ≤ (1 : ℕ) := by cases extract <;> decide
    dsimp only [steps]
    omega

private noncomputable def multiplyBitMachine : Machine :=
  Machine.compose (Machine.compose Machine.swapFrame Machine.dropUnaryPrefix) (binaryPairMachine false)

private theorem multiply_bit_machine_computes (pairs : List (Bool × Bool)) (bit : Bool) :
    multiplyBitMachine.runs (frameWord (binaryPairWord pairs) [bit])
      (binaryPairWord (multiplyBitPairs bit false false pairs)) :=
  Machine.runs_compose _ _ _ _ _
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_swapFrame (binaryPairWord pairs) [bit])
      (runs_unframe [bit] (binaryPairWord pairs)))
    (binary_pair_machine_computes false bit pairs)

theorem extract_binary_pairs_computes (pairs : List (Bool × Bool)) :
    (binaryPairMachine true).runs (binaryPairWord pairs) (pairs.map Prod.fst) :=
  binary_pair_machine_computes true false pairs

theorem binary_word_value_lt_pow (bits : Word) : binaryValue bits < 2 ^ bits.length := by
  induction bits with
  | nil => decide
  | cons bit bits ih =>
    rw [binaryValue_cons, List.length_cons, pow_succ']
    have hb : bit.toNat ≤ 1 := by cases bit <;> decide
    omega

theorem binary_word_value_padding (bits : Word) (n : ℕ) :
    binaryValue (bits ++ List.replicate n false) = binaryValue bits := by
  have hZero : binaryValue (List.replicate n false) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ, binaryValue_cons, ih, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
  induction bits with
  | nil => exact hZero
  | cons bit bits ih => simp only [List.cons_append, binaryValue_cons, ih]

theorem multiply_bit_pairs_values (active carry prior : Bool) (pairs : List (Bool × Bool)) :
    let next := multiplyBitPairs active carry prior pairs
    ∃ carryOut shiftOut : Bool,
      binaryValue (next.map Prod.fst) + 2 ^ pairs.length * carryOut.toNat =
        binaryValue (pairs.map Prod.fst) +
          (if active then binaryValue (pairs.map Prod.snd) else 0) + carry.toNat ∧
      binaryValue (next.map Prod.snd) + 2 ^ pairs.length * shiftOut.toNat =
        2 * binaryValue (pairs.map Prod.snd) + prior.toNat := by
  induction pairs generalizing carry prior with
  | nil =>
    refine ⟨carry, prior, ?_, ?_⟩
    all_goals simp [multiplyBitPairs, binaryValue]
  | cons pair pairs ih =>
    obtain ⟨a, b⟩ := pair
    obtain ⟨c, s, ha, hs⟩ := ih (binaryAddCarry a (active && b) carry) b
    refine ⟨c, s, ?_, ?_⟩
    · have hBit := binary_full_adder a (active && b) carry
      simp only [multiplyBitPairs, List.map_cons, binaryValue_cons, List.length_cons, pow_succ', Nat.mul_assoc]
      cases active <;> simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false, ite_true,
        Bool.toNat_false, Nat.add_zero] at ha hBit ⊢ <;> omega
    · simp only [multiplyBitPairs, List.map_cons, binaryValue_cons, List.length_cons, pow_succ', Nat.mul_assoc]
      omega

private def binaryMultiplicationFold (pairs : List (Bool × Bool)) (bits : Word) : List (Bool × Bool) :=
  bits.foldl (fun state bit => multiplyBitPairs bit false false state) pairs

private theorem binary_multiplication_fold_length (pairs : List (Bool × Bool)) (bits : Word) :
    (binaryMultiplicationFold pairs bits).length = pairs.length := by
  induction bits generalizing pairs with
  | nil => rfl
  | cons bit bits ih =>
    change (binaryMultiplicationFold (multiplyBitPairs bit false false pairs) bits).length = _
    rw [ih, multiply_bit_pairs_length]

private theorem binary_multiplication_fold_value (pairs : List (Bool × Bool)) (bits : Word) :
    binaryValue ((binaryMultiplicationFold pairs bits).map Prod.fst) ≡
      binaryValue (pairs.map Prod.fst) + binaryValue (pairs.map Prod.snd) * binaryValue bits
        [MOD 2 ^ pairs.length] := by
  induction bits generalizing pairs with
  | nil =>
    change binaryValue (pairs.map Prod.fst) ≡ binaryValue (pairs.map Prod.fst) + _ * 0 [MOD _]
    simp only [Nat.mul_zero, Nat.add_zero, Nat.ModEq.refl]
  | cons bit bits ih =>
    let next := multiplyBitPairs bit false false pairs
    let a := binaryValue (pairs.map Prod.fst)
    let f := binaryValue (pairs.map Prod.snd)
    let w := 2 ^ pairs.length
    obtain ⟨c, s, ha, hs⟩ := multiply_bit_pairs_values bit false false pairs
    change binaryValue (next.map Prod.fst) + w * c.toNat = a + (if bit then f else 0) + 0 at ha
    change binaryValue (next.map Prod.snd) + w * s.toNat = 2 * f + 0 at hs
    rw [Nat.add_zero] at ha hs
    have ha' : binaryValue (next.map Prod.fst) ≡ a + (if bit then f else 0) [MOD w] := by
      rw [← ha]
      simp
    have hs' : binaryValue (next.map Prod.snd) ≡ 2 * f [MOD w] := by
      rw [← hs]
      simp
    have hind := ih next
    rw [show next.length = pairs.length from multiply_bit_pairs_length ..] at hind
    change binaryValue ((binaryMultiplicationFold next bits).map Prod.fst) ≡ a + f * binaryValue (bit :: bits) [MOD w]
    apply hind.trans
    have h := ha'.add (hs'.mul_right (binaryValue bits))
    have hGoal : a + (if bit then f else 0) + 2 * f * binaryValue bits =
        a + f * binaryValue (bit :: bits) := by
      cases bit <;> simp only [binaryValue_cons, Bool.false_eq_true, ite_false, ite_true, Bool.toNat_false,
        Bool.toNat_true, Nat.add_zero] <;> ring
    exact h.trans (hGoal ▸ Nat.ModEq.refl _)

private theorem binary_multiplication_fold_trace (pairs : List (Bool × Bool)) (bits : Word) :
    WidthPreservingWordFold multiplyBitMachine (binaryPairWord pairs) (bits.map fun b => [b])
      (binaryPairWord (binaryMultiplicationFold pairs bits)) := by
  induction bits generalizing pairs with
  | nil => exact .nil _
  | cons bit bits ih =>
    apply WordFoldTrace.cons (multiply_bit_machine_computes pairs bit)
    · simp only [binary_pair_word_length, multiply_bit_pairs_length]
    · exact ih (multiplyBitPairs bit false false pairs)

private def initialBinaryProduct (left right : Word) : List (Bool × Bool) :=
  (left ++ List.replicate right.length false).map fun bit => (false, bit)

private noncomputable def binaryMultiplicationInputMachine : Machine :=
  let rightPadding := Machine.compose Machine.takeFramePayload (Machine.mapWord (fun _ => [false]) [])
  let factor := Machine.compose (Machine.pairOutput Machine.keepFrameContext rightPadding) Machine.dropUnaryPrefix
  let state := Machine.compose factor (Machine.mapWord (fun b => [false, b]) [])
  let entries := Machine.compose Machine.takeFramePayload (Machine.mapWord (fun b => batchEntryWord [b]) [])
  Machine.pairOutput state entries

private theorem binary_multiplication_input_machine_computes (left right : Word) :
    binaryMultiplicationInputMachine.runs (frameWord left right)
      (frameWord (binaryPairWord (initialBinaryProduct left right)) (wordBatch (right.map fun b => [b]))) := by
  let pad := List.replicate right.length false
  have hFalse (w : Word) : w.flatMap (fun _ => [false]) = List.replicate w.length false := by
    induction w with
    | nil => rfl
    | cons b w ih => simp only [List.flatMap_cons, List.singleton_append, ih, List.length_cons, List.replicate_succ]
  have hPad := Machine.runs_mapWord (fun _ => [false]) [] right
  rw [List.append_nil, hFalse] at hPad
  have hRight := Machine.runs_takeFramePayload left right
  have hLeft := Machine.runs_keepFrameContext left right
  have hFactor := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hLeft
    (Machine.runs_compose _ _ _ _ _ hRight hPad)) (runs_unframe left pad)
  have hState := Machine.runs_mapWord (fun b => [false, b]) [] (left ++ pad)
  have hStateOut : (left ++ pad).flatMap (fun b => [false, b]) ++ [] = binaryPairWord (initialBinaryProduct left right) := by
    simp only [List.append_nil, binaryPairWord, initialBinaryProduct, List.flatMap_map, pad]
  rw [hStateOut] at hState
  have hBatch := Machine.runs_mapWord (fun b => batchEntryWord [b]) [] right
  have hBatchOut : right.flatMap (fun b => batchEntryWord [b]) ++ [] = wordBatch (right.map fun b => [b]) := by
    simp only [List.append_nil, wordBatch, List.flatMap_map]
  rw [hBatchOut] at hBatch
  exact Machine.runs_pairOutput _ _ _ _ _
    (Machine.runs_compose _ _ _ _ _ hFactor hState) (Machine.runs_compose _ _ _ _ _ hRight hBatch)

noncomputable def Machine.multiplyBinary : Machine :=
  Machine.compose
    (Machine.compose binaryMultiplicationInputMachine (Machine.foldWords multiplyBitMachine))
    (binaryPairMachine true)

/-- Multiply two little-endian binary fields. The output has the sum
of their widths, so the fixed-width fold cannot discard a product bit. -/
theorem Machine.runs_multiplyBinary (left right : Word) :
    ∃ product : Word, product.length = left.length + right.length ∧
      binaryValue product = binaryValue left * binaryValue right ∧
      Machine.multiplyBinary.runs (frameWord left right) product := by
  let initial := initialBinaryProduct left right
  let final := binaryMultiplicationFold initial right
  let product := final.map Prod.fst
  have hInitial : initial.length = left.length + right.length := by
    simp only [initial, initialBinaryProduct, List.length_map, List.length_append, List.length_replicate]
  have hWidth : product.length = left.length + right.length := by
    rw [show product.length = final.length from List.length_map _, binary_multiplication_fold_length, hInitial]
  have hZeros : binaryValue (initial.map Prod.fst) = 0 := by
    simp only [initial, initialBinaryProduct, List.map_map, Function.comp_def, List.map_const']
    induction (left ++ List.replicate right.length false).length with
    | zero => rfl
    | succ n ih =>
      simp only [List.replicate_succ, binaryValue_cons, ih, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
  have hFactor : binaryValue (initial.map Prod.snd) = binaryValue left := by
    simp only [initial, initialBinaryProduct, List.map_map, Function.comp_def, List.map_id', binary_word_value_padding]
  have hMod := binary_multiplication_fold_value initial right
  rw [hZeros, hFactor, Nat.zero_add, hInitial] at hMod
  have hProduct : binaryValue left * binaryValue right < 2 ^ (left.length + right.length) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (binary_word_value_lt_pow left) (binary_word_value_lt_pow right)
  have hp := binary_word_value_lt_pow product
  rw [hWidth] at hp
  refine ⟨product, hWidth, hMod.eq_of_lt_of_lt hp hProduct, ?_⟩
  have hFold := Machine.runs_foldWords _ _ _ _ (binary_multiplication_fold_trace initial right)
  exact Machine.runs_compose _ _ _ _ _
    (Machine.runs_compose _ _ _ _ _ (binary_multiplication_input_machine_computes left right) hFold)
    (extract_binary_pairs_computes final)

end WeightedECSS
