module

public import Solution.Optimization.ExactLP.Machines.BinaryIndices
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Machines.BinaryIndices

/-! # Binary multiplication and exact rational comparison -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset
open Function Turing

private def binaryPairWord (pairs : List (Bool × Bool)) : Word :=
  pairs.flatMap fun p => [p.1, p.2]

private theorem binary_pair_word_length (pairs : List (Bool × Bool)) :
    (binaryPairWord pairs).length = 2 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    change (p.1 :: p.2 :: binaryPairWord ps).length = _
    simp only [List.length_cons, ih]
    omega

private def binaryAddBit (a b carry : Bool) : Bool := (a ^^ b) ^^ carry

private def binaryAddCarry (a b carry : Bool) : Bool :=
  (a && b) || (carry && (a || b))

private theorem binary_full_adder (a b carry : Bool) :
    2 * (binaryAddCarry a b carry).toNat + (binaryAddBit a b carry).toNat =
      a.toNat + b.toNat + carry.toNat := by
  cases a <;> cases b <;> cases carry <;> decide

private def multiplyBitPairs (active : Bool) : Bool → Bool → List (Bool × Bool) → List (Bool × Bool)
  | _, _, [] => []
  | carry, prior, (a, b) :: pairs =>
    let bit := active && b
    (binaryAddBit a bit carry, prior) :: multiplyBitPairs active (binaryAddCarry a bit carry) b pairs

private theorem multiply_bit_pairs_length (active carry prior : Bool) (pairs : List (Bool × Bool)) :
    (multiplyBitPairs active carry prior pairs).length = pairs.length := by
  induction pairs generalizing carry prior with
  | nil => rfl
  | cons pair pairs ih =>
    obtain ⟨a, b⟩ := pair
    simp only [multiplyBitPairs, List.length_cons, ih]

private def binaryPairOutput (extract active carry prior : Bool) (pairs : List (Bool × Bool)) : Word :=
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

private noncomputable def binaryPairMachine (extract : Bool) : PolyMachine where
  tm := binaryPairTM extract
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  timeBound := Polynomial.C 2 * Polynomial.X + Polynomial.C 3

private def binaryPairInput (extract active : Bool) (pairs : List (Bool × Bool)) : Word :=
  if extract then binaryPairWord pairs else active :: binaryPairWord pairs

private theorem binary_pair_machine_computes (extract active : Bool) (pairs : List (Bool × Bool)) :
    (binaryPairMachine extract).computes (binaryPairInput extract active pairs)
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

private noncomputable def multiplyBitMachine : PolyMachine :=
  composePolyMachines (composePolyMachines swapFrameMachine stripPrefixMachine) (binaryPairMachine false)

private theorem multiply_bit_machine_computes (pairs : List (Bool × Bool)) (bit : Bool) :
    multiplyBitMachine.computes (slackContextWord (binaryPairWord pairs) [bit])
      (binaryPairWord (multiplyBitPairs bit false false pairs)) :=
  compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (swap_frame_machine_computes (binaryPairWord pairs) [bit])
      (strip_prefix_machine_computes [bit] (binaryPairWord pairs)))
    (binary_pair_machine_computes false bit pairs)

private theorem extract_binary_pairs_computes (pairs : List (Bool × Bool)) :
    (binaryPairMachine true).computes (binaryPairWord pairs) (pairs.map Prod.fst) :=
  binary_pair_machine_computes true false pairs

private def binaryWordValue (bits : Word) : ℕ :=
  bits.foldr (fun bit acc => binaryIndexStep acc bit) 0

private def signedBinaryWordValue : Word → ℤ
  | [] => 0
  | sign :: bits => if sign then -(binaryWordValue bits : ℤ) else (binaryWordValue bits : ℤ)

private theorem binary_word_value_cons (bit : Bool) (bits : Word) :
    binaryWordValue (bit :: bits) = 2 * binaryWordValue bits + bit.toNat := rfl

private theorem binary_word_value_encode (n : ℕ) : binaryWordValue (Computability.encodeNat n) = n := by
  have h := binary_index_fold_nat n
  rw [List.foldl_reverse] at h
  exact h

private theorem binary_word_value_lt_pow (bits : Word) : binaryWordValue bits < 2 ^ bits.length := by
  induction bits with
  | nil => decide
  | cons bit bits ih =>
    rw [binary_word_value_cons, List.length_cons, pow_succ']
    have hb : bit.toNat ≤ 1 := by cases bit <;> decide
    omega

private theorem binary_word_value_padding (bits : Word) (n : ℕ) :
    binaryWordValue (bits ++ List.replicate n false) = binaryWordValue bits := by
  have hZero : binaryWordValue (List.replicate n false) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ, binary_word_value_cons, ih, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
  induction bits with
  | nil => exact hZero
  | cons bit bits ih => simp only [List.cons_append, binary_word_value_cons, ih]

private theorem multiply_bit_pairs_values (active carry prior : Bool) (pairs : List (Bool × Bool)) :
    let next := multiplyBitPairs active carry prior pairs
    ∃ carryOut shiftOut : Bool,
      binaryWordValue (next.map Prod.fst) + 2 ^ pairs.length * carryOut.toNat =
        binaryWordValue (pairs.map Prod.fst) +
          (if active then binaryWordValue (pairs.map Prod.snd) else 0) + carry.toNat ∧
      binaryWordValue (next.map Prod.snd) + 2 ^ pairs.length * shiftOut.toNat =
        2 * binaryWordValue (pairs.map Prod.snd) + prior.toNat := by
  induction pairs generalizing carry prior with
  | nil =>
    refine ⟨carry, prior, ?_, ?_⟩
    all_goals simp [multiplyBitPairs, binaryWordValue]
  | cons pair pairs ih =>
    obtain ⟨a, b⟩ := pair
    obtain ⟨c, s, ha, hs⟩ := ih (binaryAddCarry a (active && b) carry) b
    refine ⟨c, s, ?_, ?_⟩
    · have hBit := binary_full_adder a (active && b) carry
      simp only [multiplyBitPairs, List.map_cons, binary_word_value_cons, List.length_cons, pow_succ', Nat.mul_assoc]
      cases active <;> simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false, ite_true,
        Bool.toNat_false, Nat.add_zero] at ha hBit ⊢ <;> omega
    · simp only [multiplyBitPairs, List.map_cons, binary_word_value_cons, List.length_cons, pow_succ', Nat.mul_assoc]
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
    binaryWordValue ((binaryMultiplicationFold pairs bits).map Prod.fst) ≡
      binaryWordValue (pairs.map Prod.fst) + binaryWordValue (pairs.map Prod.snd) * binaryWordValue bits
        [MOD 2 ^ pairs.length] := by
  induction bits generalizing pairs with
  | nil =>
    change binaryWordValue (pairs.map Prod.fst) ≡ binaryWordValue (pairs.map Prod.fst) + _ * 0 [MOD _]
    simp only [Nat.mul_zero, Nat.add_zero, Nat.ModEq.refl]
  | cons bit bits ih =>
    let next := multiplyBitPairs bit false false pairs
    let a := binaryWordValue (pairs.map Prod.fst)
    let f := binaryWordValue (pairs.map Prod.snd)
    let w := 2 ^ pairs.length
    obtain ⟨c, s, ha, hs⟩ := multiply_bit_pairs_values bit false false pairs
    change binaryWordValue (next.map Prod.fst) + w * c.toNat = a + (if bit then f else 0) + 0 at ha
    change binaryWordValue (next.map Prod.snd) + w * s.toNat = 2 * f + 0 at hs
    rw [Nat.add_zero] at ha hs
    have ha' : binaryWordValue (next.map Prod.fst) ≡ a + (if bit then f else 0) [MOD w] := by
      rw [← ha]
      simp
    have hs' : binaryWordValue (next.map Prod.snd) ≡ 2 * f [MOD w] := by
      rw [← hs]
      simp
    have hind := ih next
    rw [show next.length = pairs.length from multiply_bit_pairs_length ..] at hind
    change binaryWordValue ((binaryMultiplicationFold next bits).map Prod.fst) ≡ a + f * binaryWordValue (bit :: bits) [MOD w]
    apply hind.trans
    have h := ha'.add (hs'.mul_right (binaryWordValue bits))
    have hGoal : a + (if bit then f else 0) + 2 * f * binaryWordValue bits =
        a + f * binaryWordValue (bit :: bits) := by
      cases bit <;> simp only [binary_word_value_cons, Bool.false_eq_true, ite_false, ite_true, Bool.toNat_false,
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

private noncomputable def binaryMultiplicationInputMachine : PolyMachine :=
  let rightPadding := composePolyMachines takeFramePayloadMachine (mapWordMachine (fun _ => [false]) [])
  let factor := composePolyMachines (pairOutputMachine keepFrameContextMachine rightPadding) stripPrefixMachine
  let state := composePolyMachines factor (mapWordMachine (fun b => [false, b]) [])
  let entries := composePolyMachines takeFramePayloadMachine (mapWordMachine (fun b => batchEntryWord [b]) [])
  pairOutputMachine state entries

private theorem binary_multiplication_input_machine_computes (left right : Word) :
    binaryMultiplicationInputMachine.computes (slackContextWord left right)
      (slackContextWord (binaryPairWord (initialBinaryProduct left right)) (wordBatch (right.map fun b => [b]))) := by
  let pad := List.replicate right.length false
  have hFalse (w : Word) : w.flatMap (fun _ => [false]) = List.replicate w.length false := by
    induction w with
    | nil => rfl
    | cons b w ih => simp only [List.flatMap_cons, List.singleton_append, ih, List.length_cons, List.replicate_succ]
  have hPad := map_word_machine_computes (fun _ => [false]) [] right
  rw [List.append_nil, hFalse] at hPad
  have hRight := take_frame_payload_computes left right
  have hLeft := keep_frame_context_machine_computes left right
  have hFactor := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hLeft
    (compose_poly_machines_computes _ _ _ _ _ hRight hPad)) (strip_prefix_machine_computes left pad)
  have hState := map_word_machine_computes (fun b => [false, b]) [] (left ++ pad)
  have hStateOut : (left ++ pad).flatMap (fun b => [false, b]) ++ [] = binaryPairWord (initialBinaryProduct left right) := by
    simp only [List.append_nil, binaryPairWord, initialBinaryProduct, List.flatMap_map, pad]
  rw [hStateOut] at hState
  have hBatch := map_word_machine_computes (fun b => batchEntryWord [b]) [] right
  have hBatchOut : right.flatMap (fun b => batchEntryWord [b]) ++ [] = wordBatch (right.map fun b => [b]) := by
    simp only [List.append_nil, wordBatch, List.flatMap_map]
  rw [hBatchOut] at hBatch
  exact pair_output_machine_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hFactor hState) (compose_poly_machines_computes _ _ _ _ _ hRight hBatch)

private noncomputable def binaryMultiplicationMachine : PolyMachine :=
  composePolyMachines
    (composePolyMachines binaryMultiplicationInputMachine (wordFoldMachine multiplyBitMachine))
    (binaryPairMachine true)

/-- Multiply two little-endian binary fields. The output has the sum
of their widths, so the fixed-width fold cannot discard a product bit. -/
private theorem binary_multiplication_machine_computes (left right : Word) :
    ∃ product : Word, product.length = left.length + right.length ∧
      binaryWordValue product = binaryWordValue left * binaryWordValue right ∧
      binaryMultiplicationMachine.computes (slackContextWord left right) product := by
  let initial := initialBinaryProduct left right
  let final := binaryMultiplicationFold initial right
  let product := final.map Prod.fst
  have hInitial : initial.length = left.length + right.length := by
    simp only [initial, initialBinaryProduct, List.length_map, List.length_append, List.length_replicate]
  have hWidth : product.length = left.length + right.length := by
    rw [show product.length = final.length from List.length_map _, binary_multiplication_fold_length, hInitial]
  have hZeros : binaryWordValue (initial.map Prod.fst) = 0 := by
    simp only [initial, initialBinaryProduct, List.map_map, Function.comp_def, List.map_const']
    induction (left ++ List.replicate right.length false).length with
    | zero => rfl
    | succ n ih =>
      simp only [List.replicate_succ, binary_word_value_cons, ih, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
  have hFactor : binaryWordValue (initial.map Prod.snd) = binaryWordValue left := by
    simp only [initial, initialBinaryProduct, List.map_map, Function.comp_def, List.map_id', binary_word_value_padding]
  have hMod := binary_multiplication_fold_value initial right
  rw [hZeros, hFactor, Nat.zero_add, hInitial] at hMod
  have hProduct : binaryWordValue left * binaryWordValue right < 2 ^ (left.length + right.length) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (binary_word_value_lt_pow left) (binary_word_value_lt_pow right)
  have hp := binary_word_value_lt_pow product
  rw [hWidth] at hp
  refine ⟨product, hWidth, hMod.eq_of_lt_of_lt hp hProduct, ?_⟩
  have hFold := word_fold_machine_computes _ _ _ _ (binary_multiplication_fold_trace initial right)
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (binary_multiplication_input_machine_computes left right) hFold)
    (extract_binary_pairs_computes final)

private def binaryLessStep (lt a b : Bool) : Bool := if a = b then lt else b

private def binaryLessScan : Word → Word → Bool → Bool
  | [], [], lt => lt
  | [], b :: right, lt => binaryLessScan [] right (binaryLessStep lt false b)
  | a :: left, [], lt => binaryLessScan left [] (binaryLessStep lt a false)
  | a :: left, b :: right, lt => binaryLessScan left right (binaryLessStep lt a b)
termination_by left right _ => left.length + right.length
decreasing_by
  all_goals simp_wf
  omega

private theorem binary_less_step_value (lt a b : Bool) (x y : ℕ) :
    (decide (x < y) || (decide (x = y) && binaryLessStep lt a b)) =
      (decide (2 * x + a.toNat < 2 * y + b.toNat) ||
        (decide (2 * x + a.toNat = 2 * y + b.toNat) && lt)) := by
  cases a <;> cases b <;> cases lt <;> apply Bool.eq_iff_iff.mpr <;>
    simp [binaryLessStep, Bool.or_eq_true, decide_eq_true_eq] <;> omega

private theorem binary_less_scan_value (left right : Word) (lt : Bool) :
    binaryLessScan left right lt =
      (decide (binaryWordValue left < binaryWordValue right) ||
        (decide (binaryWordValue left = binaryWordValue right) && lt)) := by
  have hZero : binaryWordValue ([] : Word) = 0 := rfl
  induction left generalizing right lt with
  | nil =>
    induction right generalizing lt with
    | nil => simp [binaryLessScan]
    | cons b right ih =>
      rw [binaryLessScan, ih, binary_word_value_cons, hZero]
      simpa only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] using
        binary_less_step_value lt false b 0 (binaryWordValue right)
  | cons a left ih =>
    cases right with
    | nil =>
      rw [binaryLessScan, ih, binary_word_value_cons, hZero]
      simpa only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] using
        binary_less_step_value lt a false (binaryWordValue left) 0
    | cons b right =>
      rw [binaryLessScan, ih, binary_word_value_cons, binary_word_value_cons]
      exact binary_less_step_value lt a b (binaryWordValue left) (binaryWordValue right)

private inductive BinaryLessStack
  | wire | left | scratch
  deriving DecidableEq

private instance : Fintype BinaryLessStack where
  elems := {.wire, .left, .scratch}
  complete k := by cases k <;> simp

private inductive BinaryLessPhase
  | length | takeLeft | restoreLeft | scan
  deriving DecidableEq

private instance : Fintype BinaryLessPhase where
  elems := {.length, .takeLeft, .restoreLeft, .scan}
  complete p := by cases p <;> simp

private abbrev BinaryLessMemory := Option Bool × Option Bool × Bool
private abbrev BinaryLessStmt := TM2.Stmt (fun _ : BinaryLessStack => Bool) BinaryLessPhase BinaryLessMemory
private abbrev BinaryLessCfg := TM2.Cfg (fun _ : BinaryLessStack => Bool) BinaryLessPhase BinaryLessMemory

private def blGoto (p : BinaryLessPhase) : BinaryLessStmt := .goto fun _ => p
private def blPop (k : BinaryLessStack) (q : BinaryLessStmt) : BinaryLessStmt := .pop k (fun s b => (b, s.2)) q
private def blPresent (s : BinaryLessMemory) : Bool := s.1.isSome
private def blBit (s : BinaryLessMemory) : Bool := s.1.getD false

private def binaryLessProgram : BinaryLessPhase → BinaryLessStmt
  | .length => blPop .wire (.branch blPresent
      (.branch blBit (.push .left (fun _ => true) (blGoto .length)) (blGoto .takeLeft)) .halt)
  | .takeLeft => blPop .left (.branch blPresent
      (blPop .wire (.branch blPresent (.push .scratch blBit (blGoto .takeLeft)) .halt)) (blGoto .restoreLeft))
  | .restoreLeft => blPop .scratch (.branch blPresent (.push .left blBit (blGoto .restoreLeft)) (blGoto .scan))
  | .scan => .pop .left (fun s b => (s.1, b, s.2.2))
      (blPop .wire (.branch (fun s => s.1.isSome || s.2.1.isSome)
        (.load (fun s => (s.1, s.2.1, binaryLessStep s.2.2 (s.2.1.getD false) (blBit s))) (blGoto .scan))
        (.push .wire (fun s => s.2.2) (.load (fun _ => (none, none, false)) .halt))))

private abbrev binaryLessTM : FinTM2 where
  K := BinaryLessStack
  k₀ := .wire
  k₁ := .wire
  Γ := fun _ => Bool
  Λ := BinaryLessPhase
  main := .length
  σ := BinaryLessMemory
  initialState := (none, none, false)
  m := binaryLessProgram

private def blStacks (wire left scratch : Word) : BinaryLessStack → Word
  | .wire => wire
  | .left => left
  | .scratch => scratch

private theorem bl_set_wire (w l s b : Word) : update (blStacks w l s) .wire b = blStacks b l s := by
  funext k; cases k <;> rfl
private theorem bl_set_left (w l s b : Word) : update (blStacks w l s) .left b = blStacks w b s := by
  funext k; cases k <;> rfl
private theorem bl_set_scratch (w l s b : Word) : update (blStacks w l s) .scratch b = blStacks w l b := by
  funext k; cases k <;> rfl

private abbrev blAt (phase : BinaryLessPhase) (mem : BinaryLessMemory) (w l s : Word) : BinaryLessCfg :=
  ⟨some phase, mem, blStacks w l s⟩

private abbrev blRun : Option BinaryLessCfg → Option BinaryLessCfg := fun c => c.bind binaryLessTM.step

private theorem bl_run_after {a b c : BinaryLessCfg} {n : ℕ}
    (hab : binaryLessTM.step a = some b) (hbc : blRun^[n] (some b) = some c) :
    blRun^[n + 1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change blRun^[n] (binaryLessTM.step a) = some c
  rwa [hab]

private theorem bl_length_runs (n : ℕ) (w l : Word) (cache : Option Bool) :
    blRun^[n + 1] (some (blAt .length (cache, none, false) (List.replicate n true ++ false :: w) l [])) =
      some (blAt .takeLeft (some false, none, false) w (List.replicate n true ++ l) []) := by
  induction n generalizing l cache with
  | zero =>
    change some (TM2.stepAux (binaryLessProgram .length) _ _) = _
    simp [binaryLessProgram, blPop, blPresent, blBit, blGoto, TM2.stepAux, blStacks, bl_set_wire]
  | succ n ih =>
    let tail := List.replicate n true ++ false :: w
    have h : binaryLessTM.step (blAt .length (cache, none, false) (true :: tail) l []) =
        some (blAt .length (some true, none, false) tail (true :: l) []) := by
      change some (TM2.stepAux (binaryLessProgram .length) _ _) = _
      simp [binaryLessProgram, blPop, blPresent, blBit, blGoto, TM2.stepAux, blStacks, bl_set_wire, bl_set_left]
    apply bl_run_after h
    simpa only [tail, List.replicate_succ', List.append_assoc, List.singleton_append] using ih (true :: l) (some true)

private theorem bl_take_left_runs (l w scratch : Word) (cache : Option Bool) :
    blRun^[l.length + 1]
      (some (blAt .takeLeft (cache, none, false) (l ++ w) (List.replicate l.length true) scratch)) =
        some (blAt .restoreLeft (none, none, false) w [] (l.reverse ++ scratch)) := by
  induction l generalizing scratch cache with
  | nil =>
    change some (TM2.stepAux (binaryLessProgram .takeLeft) _ _) = _
    simp [binaryLessProgram, blPop, blPresent, blGoto, TM2.stepAux, blStacks, bl_set_left]
  | cons b l ih =>
    have h : binaryLessTM.step (blAt .takeLeft (cache, none, false) (b :: (l ++ w))
        (true :: List.replicate l.length true) scratch) =
        some (blAt .takeLeft (some b, none, false) (l ++ w) (List.replicate l.length true) (b :: scratch)) := by
      change some (TM2.stepAux (binaryLessProgram .takeLeft) _ _) = _
      simp [binaryLessProgram, blPop, blPresent, blBit, blGoto, TM2.stepAux, blStacks, bl_set_left,
        bl_set_wire, bl_set_scratch]
    simp only [List.length_cons, List.cons_append, List.replicate_succ]
    apply bl_run_after h
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using ih (b :: scratch) (some b)

private theorem bl_restore_runs (scratch w l : Word) (cache : Option Bool) :
    blRun^[scratch.length + 1] (some (blAt .restoreLeft (cache, none, false) w l scratch)) =
      some (blAt .scan (none, none, false) w (scratch.reverse ++ l) []) := by
  induction scratch generalizing l cache with
  | nil =>
    change some (TM2.stepAux (binaryLessProgram .restoreLeft) _ _) = _
    simp [binaryLessProgram, blPop, blPresent, blGoto, TM2.stepAux, blStacks, bl_set_scratch]
  | cons b scratch ih =>
    have h : binaryLessTM.step (blAt .restoreLeft (cache, none, false) w l (b :: scratch)) =
        some (blAt .restoreLeft (some b, none, false) w (b :: l) scratch) := by
      change some (TM2.stepAux (binaryLessProgram .restoreLeft) _ _) = _
      simp [binaryLessProgram, blPop, blPresent, blBit, blGoto, TM2.stepAux, blStacks, bl_set_left, bl_set_scratch]
    apply bl_run_after h
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using ih (b :: l) (some b)

private theorem bl_scan_step (right left : Word) (lt : Bool) (b a : Option Bool)
    (h : left ≠ [] ∨ right ≠ []) :
    binaryLessTM.step (blAt .scan (b, a, lt) right left []) =
      some (blAt .scan (right.head?, left.head?, binaryLessStep lt (left.head?.getD false)
        (right.head?.getD false)) right.tail left.tail []) := by
  cases left <;> cases right <;> simp at h
  all_goals change some (TM2.stepAux (binaryLessProgram .scan) _ _) = _
  all_goals simp [binaryLessProgram, blPop, blBit, blGoto, TM2.stepAux, blStacks, bl_set_wire, bl_set_left]

private theorem bl_scan_runs (left right : Word) (lt : Bool) (a b : Option Bool) :
    ∃ n, n ≤ left.length + right.length + 1 ∧ blRun^[n] (some (blAt .scan (b, a, lt) right left [])) =
      some (haltList binaryLessTM [binaryLessScan left right lt]) := by
  cases left with
  | nil =>
    cases right with
    | nil =>
      refine ⟨1, by decide, ?_⟩
      change some (TM2.stepAux (binaryLessProgram .scan) _ _) = _
      simp only [binaryLessProgram, blPop, TM2.stepAux, blStacks, bl_set_wire, bl_set_left, List.head?_nil,
        List.tail_nil, Option.isSome_none, Bool.or_false, Bool.cond_false, binaryLessScan]
      have hs : (haltList binaryLessTM [lt]).stk = blStacks [lt] [] [] := by funext k; cases k <;> rfl
      exact congrArg (fun S => some (⟨none, (none, none, false), S⟩ : BinaryLessCfg)) hs.symm
    | cons r right =>
      have hStep := bl_scan_step (r :: right) [] lt b a (Or.inr (List.cons_ne_nil _ _))
      obtain ⟨n, hn, hRun⟩ := bl_scan_runs [] right (binaryLessStep lt false r) none (some r)
      refine ⟨n + 1, ?_, ?_⟩
      · simp only [List.length_nil, List.length_cons] at hn ⊢
        omega
      · rw [binaryLessScan]
        exact bl_run_after hStep hRun
  | cons l left =>
    cases right with
    | nil =>
      have hStep := bl_scan_step [] (l :: left) lt b a (Or.inl (List.cons_ne_nil _ _))
      obtain ⟨n, hn, hRun⟩ := bl_scan_runs left [] (binaryLessStep lt l false) (some l) none
      refine ⟨n + 1, ?_, ?_⟩
      · simp only [List.length_nil, List.length_cons] at hn ⊢
        omega
      · rw [binaryLessScan]
        exact bl_run_after hStep hRun
    | cons r right =>
      have hStep := bl_scan_step (r :: right) (l :: left) lt b a (Or.inl (List.cons_ne_nil _ _))
      obtain ⟨n, hn, hRun⟩ := bl_scan_runs left right (binaryLessStep lt l r) (some l) (some r)
      refine ⟨n + 1, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · rw [binaryLessScan]
        exact bl_run_after hStep hRun
termination_by left.length + right.length
decreasing_by
  all_goals simp_wf
  omega

private noncomputable def binaryLessMachine : PolyMachine where
  tm := binaryLessTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  timeBound := Polynomial.C 3 * Polynomial.X + Polynomial.C 4

/-- Compare little-endian fields, allowing either field to have high zero
padding. Each newly read differing bit takes precedence over lower bits. -/
private theorem binary_less_machine_computes (left right : Word) :
    binaryLessMachine.computes (slackContextWord left right) [decide (binaryWordValue left < binaryWordValue right)] := by
  let w := slackContextWord left right
  let out := [decide (binaryWordValue left < binaryWordValue right)]
  obtain ⟨n, hn, hScan⟩ := bl_scan_runs left right false none none
  simp only [binary_less_scan_value, Bool.and_false, Bool.or_false] at hScan
  let steps := n + (left.length + 1) + (left.length + 1) + (left.length + 1)
  refine ⟨⟨⟨steps, ?_⟩, ?_⟩⟩
  · have hInit : initList binaryLessTM w = blAt .length (none, none, false) w [] [] := by
      have hs : (initList binaryLessTM w).stk = blStacks w [] [] := by
        funext k
        cases k <;> simp [initList, blStacks]
      exact congrArg (fun S => (⟨some .length, (none, none, false), S⟩ : BinaryLessCfg)) hs
    have h₁ := bl_length_runs left.length (left ++ right) [] none
    have h₂ := bl_take_left_runs left right [] (some false)
    have h₃ := bl_restore_runs left.reverse right [] none
    simp only [List.append_nil, List.length_reverse, List.reverse_reverse] at h₁ h₂ h₃
    change blRun^[steps] (some (initList binaryLessTM (w.map (Equiv.refl Bool).symm))) =
      some (haltList binaryLessTM (out.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, hInit, steps]
    change blRun^[_] (some (blAt .length (none, none, false)
      (List.replicate left.length true ++ false :: (left ++ right)) [] [])) = _
    rw [Function.iterate_add_apply, h₁, Function.iterate_add_apply, h₂, Function.iterate_add_apply, h₃]
    exact hScan
  · have hw : w.length = 2 * left.length + 1 + right.length := slack_context_word_length _ _
    simp only [binaryLessMachine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change steps ≤ 3 * w.length + 4
    dsimp only [steps]
    omega

private abbrev HeadBitState := Option Bool × Bool
private abbrev HeadBitStmt := TM2.Stmt (fun _ : Unit => Bool) Bool HeadBitState
private abbrev HeadBitCfg := TM2.Cfg (fun _ : Unit => Bool) Bool HeadBitState

private def headBitProgram : Bool → HeadBitStmt
  | false => .pop () (fun _ bit => (bit, bit.getD false)) (.goto fun _ => true)
  | true => .pop () (fun s bit => (bit, s.2)) (.branch (fun s => s.1.isSome) (.goto fun _ => true)
      (.push () Prod.snd (.load (fun _ => (none, false)) .halt)))

private abbrev headBitTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Bool
  main := false
  σ := HeadBitState
  initialState := (none, false)
  m := headBitProgram

private abbrev hbAt (phase : Bool) (mem : HeadBitState) (w : Word) : HeadBitCfg :=
  ⟨some phase, mem, fun _ => w⟩

private abbrev hbRun : Option HeadBitCfg → Option HeadBitCfg := fun c => c.bind headBitTM.step

private theorem hb_clear_runs (w : Word) (saved : Bool) (cache : Option Bool) :
    hbRun^[w.length + 1] (some (hbAt true (cache, saved) w)) = some (haltList headBitTM [saved]) := by
  induction w generalizing cache with
  | nil =>
    change some (TM2.stepAux (headBitProgram true) _ _) = _
    simp only [headBitProgram, TM2.stepAux, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, unit_stack_update]
    have hs : (haltList headBitTM [saved]).stk = fun _ => [saved] := by funext k; cases k; rfl
    exact congrArg (fun S => some (⟨none, (none, false), S⟩ : HeadBitCfg)) hs.symm
  | cons b w ih =>
    have h : headBitTM.step (hbAt true (cache, saved) (b :: w)) = some (hbAt true (some b, saved) w) := by
      change some (TM2.stepAux (headBitProgram true) _ _) = _
      simp [headBitProgram, TM2.stepAux, unit_stack_update]
    change hbRun^[w.length + 1 + 1] (some (hbAt true (cache, saved) (b :: w))) = _
    rw [Function.iterate_succ_apply]
    change hbRun^[w.length + 1] (headBitTM.step _) = _
    rw [h]
    exact ih (some b)

private noncomputable def headBitMachine : PolyMachine where
  tm := headBitTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  timeBound := Polynomial.X + Polynomial.C 1

private theorem head_bit_machine_computes (b : Bool) (w : Word) : headBitMachine.computes (b :: w) [b] := by
  refine ⟨⟨⟨w.length + 1 + 1, ?_⟩, ?_⟩⟩
  · have hi : initList headBitTM (b :: w) = hbAt false (none, false) (b :: w) := by
      have hs : (initList headBitTM (b :: w)).stk = fun _ => b :: w := by funext k; cases k; rfl
      exact congrArg (fun S => (⟨some false, (none, false), S⟩ : HeadBitCfg)) hs
    have h : headBitTM.step (hbAt false (none, false) (b :: w)) = some (hbAt true (some b, b) w) := by
      change some (TM2.stepAux (headBitProgram false) _ _) = _
      simp [headBitProgram, TM2.stepAux, unit_stack_update]
    change hbRun^[w.length + 1 + 1] (some (initList headBitTM ((b :: w).map (Equiv.refl Bool).symm))) =
      some (haltList headBitTM ([b].map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, hi, Function.iterate_succ_apply]
    change hbRun^[w.length + 1] (headBitTM.step _) = _
    rw [h]
    exact hb_clear_runs w b (some b)
  · simp only [headBitMachine, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, List.length_cons, le_refl]

private def selectSignedLess (negativeLeft negativeRight less greater : Bool) : Bool :=
  if negativeLeft then (if negativeRight then greater else true) else (if negativeRight then false else less)

private abbrev SignComparisonMemory := Bool × Bool × Bool × Bool
private abbrev SignComparisonStmt := TM2.Stmt (fun _ : Unit => Bool) Unit SignComparisonMemory
private abbrev SignComparisonCfg := TM2.Cfg (fun _ : Unit => Bool) Unit SignComparisonMemory

private def signComparisonProgram : SignComparisonStmt :=
  .pop () (fun s b => (b.getD false, s.2))
    (.pop () (fun s b => (s.1, b.getD false, s.2.2))
      (.pop () (fun s b => (s.1, s.2.1, b.getD false, s.2.2.2))
        (.pop () (fun s b => (s.1, s.2.1, s.2.2.1, b.getD false))
          (.push () (fun s => selectSignedLess s.1 s.2.1 s.2.2.1 s.2.2.2)
            (.load (fun _ => (false, false, false, false)) .halt)))))

private abbrev signComparisonTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := SignComparisonMemory
  initialState := (false, false, false, false)
  m := fun _ => signComparisonProgram

private noncomputable def signComparisonMachine : PolyMachine where
  tm := signComparisonTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  timeBound := Polynomial.C 1

private theorem sign_comparison_machine_computes (a b lt gt : Bool) :
    signComparisonMachine.computes [a, b, lt, gt] [selectSignedLess a b lt gt] := by
  let w : Word := [a, b, lt, gt]
  let out : Word := [selectSignedLess a b lt gt]
  refine ⟨⟨⟨1, ?_⟩, ?_⟩⟩
  · have hi : (initList signComparisonTM w).stk = fun _ => w := by funext k; cases k; rfl
    have ho : (haltList signComparisonTM out).stk = fun _ => out := by funext k; cases k; rfl
    change ((fun c : Option SignComparisonCfg => c.bind signComparisonTM.step)^[1])
      (some (initList signComparisonTM (w.map (Equiv.refl Bool).symm))) =
        some (haltList signComparisonTM (out.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, Function.iterate_one]
    change some (TM2.stepAux signComparisonProgram (false, false, false, false) (initList signComparisonTM w).stk) = _
    rw [hi]
    simp only [w, signComparisonProgram, TM2.stepAux, List.head?_cons, List.tail_cons, Option.getD_some, unit_stack_update]
    exact congrArg (fun S => some (⟨none, (false, false, false, false), S⟩ : SignComparisonCfg)) ho.symm
  · simp only [signComparisonMachine, Polynomial.eval_C, le_refl]

private theorem rational_less_from_magnitudes (q r : ℚ) :
    selectSignedLess (decide (q.num < 0)) (decide (r.num < 0))
      (decide (q.num.natAbs * r.den < r.num.natAbs * q.den))
      (decide (r.num.natAbs * q.den < q.num.natAbs * r.den)) = decide (q < r) := by
  have qden : 0 < (q.den : ℤ) := by exact_mod_cast q.pos
  have rden : 0 < (r.den : ℤ) := by exact_mod_cast r.pos
  have hNeg (a : ℚ) (b : ℕ) (h : a.num < 0) : a.num * b = -((a.num.natAbs * b : ℕ) : ℤ) := by
    calc
      _ = -(a.num.natAbs : ℤ) * b := congrArg (fun x : ℤ => x * b) (Int.eq_neg_natAbs_of_nonpos h.le)
      _ = _ := by push_cast; ring
  have hNonneg (a : ℚ) (b : ℕ) (h : 0 ≤ a.num) : a.num * b = ((a.num.natAbs * b : ℕ) : ℤ) := by
    rw [Int.natCast_mul, Int.natAbs_of_nonneg h]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, Rat.lt_iff]
  by_cases hq : q.num < 0 <;> by_cases hr : r.num < 0
  · simp only [hq, hr, decide_true, selectSignedLess, ite_true, decide_eq_true_eq, hNeg q r.den hq, hNeg r q.den hr,
      neg_lt_neg_iff, Int.ofNat_lt]
  · have h := (mul_neg_of_neg_of_pos hq rden).trans_le (mul_nonneg (le_of_not_gt hr) qden.le)
    simp [hq, hr, selectSignedLess, h]
  · have h := not_lt_of_ge ((mul_neg_of_neg_of_pos hr qden).le.trans (mul_nonneg (le_of_not_gt hq) rden.le))
    simp [hq, hr, selectSignedLess, h]
  · simp only [hq, hr, decide_false, selectSignedLess, Bool.false_eq_true, ite_false, decide_eq_true_eq,
      hNonneg q r.den (le_of_not_gt hq), hNonneg r q.den (le_of_not_gt hr), Int.ofNat_lt]

private def rationalNumeratorBits (q : ℚ) : Word := Computability.encodeNat q.num.natAbs
private def rationalDenominatorBits (q : ℚ) : Word := Computability.encodeNat q.den

private theorem rat_word_append_fields (q : ℚ) (tail : Word) :
    ratWord q ++ tail = decide (q.num < 0) ::
      slackContextWord (rationalNumeratorBits q) (slackContextWord (rationalDenominatorBits q) tail) := by
  have h (n : ℕ) (w : Word) : natWord n ++ w = slackContextWord (Computability.encodeNat n) w := by
    simp only [natWord, slackContextWord, List.append_assoc, List.cons_append, List.nil_append]
  unfold ratWord intWord
  rw [List.append_assoc, List.cons_append, h, h]
  rfl

private noncomputable def rationalNumeratorMachine : PolyMachine :=
  composePolyMachines dropHeadMachine keepFrameContextMachine

private noncomputable def rationalDenominatorMachine : PolyMachine :=
  composePolyMachines dropHeadMachine (composePolyMachines takeFramePayloadMachine keepFrameContextMachine)

private noncomputable def dropRationalMachine : PolyMachine :=
  composePolyMachines dropHeadMachine (composePolyMachines takeFramePayloadMachine takeFramePayloadMachine)

private theorem rational_numerator_machine_computes (q : ℚ) (tail : Word) :
    rationalNumeratorMachine.computes (ratWord q ++ tail) (rationalNumeratorBits q) := by
  rw [rat_word_append_fields]
  exact compose_poly_machines_computes _ _ _ _ _ (drop_head_machine_computes _)
    (keep_frame_context_machine_computes (rationalNumeratorBits q) (slackContextWord (rationalDenominatorBits q) tail))

private theorem rational_denominator_machine_computes (q : ℚ) (tail : Word) :
    rationalDenominatorMachine.computes (ratWord q ++ tail) (rationalDenominatorBits q) := by
  rw [rat_word_append_fields]
  exact compose_poly_machines_computes _ _ _ _ _ (drop_head_machine_computes _)
    (compose_poly_machines_computes _ _ _ _ _
      (take_frame_payload_computes (rationalNumeratorBits q) (slackContextWord (rationalDenominatorBits q) tail))
      (keep_frame_context_machine_computes (rationalDenominatorBits q) tail))

private theorem drop_rational_machine_computes (q : ℚ) (tail : Word) :
    dropRationalMachine.computes (ratWord q ++ tail) tail := by
  rw [rat_word_append_fields]
  exact compose_poly_machines_computes _ _ _ _ _ (drop_head_machine_computes _)
    (compose_poly_machines_computes _ _ _ _ _
      (take_frame_payload_computes (rationalNumeratorBits q) (slackContextWord (rationalDenominatorBits q) tail))
      (take_frame_payload_computes (rationalDenominatorBits q) tail))

private theorem rational_sign_machine_computes (q : ℚ) (tail : Word) :
    headBitMachine.computes (ratWord q ++ tail) [decide (q.num < 0)] := by
  rw [rat_word_append_fields]
  exact head_bit_machine_computes _ _

private noncomputable def rationalCrossProductsMachine : PolyMachine :=
  let rightNumerator := composePolyMachines dropRationalMachine rationalNumeratorMachine
  let rightDenominator := composePolyMachines dropRationalMachine rationalDenominatorMachine
  let leftProduct := composePolyMachines (pairOutputMachine rationalNumeratorMachine rightDenominator) binaryMultiplicationMachine
  let rightProduct := composePolyMachines (pairOutputMachine rightNumerator rationalDenominatorMachine) binaryMultiplicationMachine
  pairOutputMachine leftProduct rightProduct

private theorem rational_cross_products_machine_computes (q r : ℚ) :
    ∃ left right : Word,
      binaryWordValue left = q.num.natAbs * r.den ∧ binaryWordValue right = r.num.natAbs * q.den ∧
      rationalCrossProductsMachine.computes (ratWord q ++ ratWord r) (slackContextWord left right) := by
  have hDrop := drop_rational_machine_computes q (ratWord r)
  have hNr := rational_numerator_machine_computes r []
  have hDr := rational_denominator_machine_computes r []
  rw [List.append_nil] at hNr hDr
  have hLeft := pair_output_machine_computes _ _ _ _ _ (rational_numerator_machine_computes q (ratWord r))
    (compose_poly_machines_computes _ _ _ _ _ hDrop hDr)
  have hRight := pair_output_machine_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hDrop hNr) (rational_denominator_machine_computes q (ratWord r))
  obtain ⟨left, _, hl, hLeftProduct⟩ := binary_multiplication_machine_computes (rationalNumeratorBits q) (rationalDenominatorBits r)
  obtain ⟨right, _, hr, hRightProduct⟩ := binary_multiplication_machine_computes (rationalNumeratorBits r) (rationalDenominatorBits q)
  simp only [rationalNumeratorBits, rationalDenominatorBits, binary_word_value_encode] at hl hr
  refine ⟨left, right, hl, hr, ?_⟩
  exact pair_output_machine_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hLeft hLeftProduct)
    (compose_poly_machines_computes _ _ _ _ _ hRight hRightProduct)

private noncomputable def unsignedComparisonBitsMachine : PolyMachine :=
  composePolyMachines
    (pairOutputMachine binaryLessMachine (composePolyMachines swapFrameMachine binaryLessMachine))
    stripPrefixMachine

private theorem unsigned_comparison_bits_machine_computes (left right : Word) :
    unsignedComparisonBitsMachine.computes (slackContextWord left right)
      [decide (binaryWordValue left < binaryWordValue right), decide (binaryWordValue right < binaryWordValue left)] := by
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (binary_less_machine_computes left right)
      (compose_poly_machines_computes _ _ _ _ _ (swap_frame_machine_computes left right) (binary_less_machine_computes right left)))
    (strip_prefix_machine_computes [_] [_])

private noncomputable def rationalPairSignsMachine : PolyMachine :=
  composePolyMachines (pairOutputMachine headBitMachine (composePolyMachines dropRationalMachine headBitMachine))
    stripPrefixMachine

private theorem rational_pair_signs_machine_computes (q r : ℚ) :
    rationalPairSignsMachine.computes (ratWord q ++ ratWord r) [decide (q.num < 0), decide (r.num < 0)] := by
  have hRight := rational_sign_machine_computes r []
  rw [List.append_nil] at hRight
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (rational_sign_machine_computes q (ratWord r))
      (compose_poly_machines_computes _ _ _ _ _ (drop_rational_machine_computes q (ratWord r)) hRight))
    (strip_prefix_machine_computes [_] [_])

private noncomputable def rationalLessMachine : PolyMachine :=
  let compare := composePolyMachines rationalCrossProductsMachine unsignedComparisonBitsMachine
  let tests := composePolyMachines (pairOutputMachine rationalPairSignsMachine compare) stripPrefixMachine
  composePolyMachines tests signComparisonMachine

/-- Compare two consecutive rational words by two fixed-width products
and a sign test. No bound on their magnitudes is needed. -/
private theorem rational_less_machine_computes (q r : ℚ) :
    rationalLessMachine.computes (ratWord q ++ ratWord r) [decide (q < r)] := by
  obtain ⟨left, right, hl, hr, hProducts⟩ := rational_cross_products_machine_computes q r
  have hUnsigned := unsigned_comparison_bits_machine_computes left right
  rw [hl, hr] at hUnsigned
  let lt := decide (q.num.natAbs * r.den < r.num.natAbs * q.den)
  let gt := decide (r.num.natAbs * q.den < q.num.natAbs * r.den)
  let a := decide (q.num < 0)
  let b := decide (r.num < 0)
  have hTests := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (rational_pair_signs_machine_computes q r)
      (compose_poly_machines_computes _ _ _ _ _ hProducts hUnsigned))
    (strip_prefix_machine_computes [a, b] [lt, gt])
  have hSelect := sign_comparison_machine_computes a b lt gt
  have hResult : selectSignedLess a b lt gt = decide (q < r) := rational_less_from_magnitudes q r
  rw [hResult] at hSelect
  exact compose_poly_machines_computes _ _ _ _ _ hTests hSelect

end BoundedWeights.ExactLP
