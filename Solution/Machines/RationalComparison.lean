module

public import Solution.Machines.BinaryComparison
public import Solution.Machines.BinaryMultiplication
import Solution.Machines.BinaryFields
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader

/-! Compare exact rational words by signed cross multiplication.

Adapted from `forest-augmentation/Solution/Machines/BinaryArithmetic.lean` at revision `ff10561`.
-/

public section
set_option autoImplicit false

namespace BoundedWeights

open Function Turing

private lemma runs_unframe (context payload : Word) :
    Machine.dropUnaryPrefix.runs (frameWord context payload) (context ++ payload) := by
  simpa only [frameWord] using Machine.runs_dropUnaryPrefix context.length (context ++ payload)

private lemma runs_dropLeading (b : Bool) (w : Word) :
    Machine.dropBit.runs (b :: w) w := Machine.runs_dropBit b w

private lemma unit_stack_update {α : Type} (w v : α) :
    update (fun _ : Unit => w) () v = fun _ => v := by
  funext u
  cases u
  rfl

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

private noncomputable def signComparisonMachine : Machine where
  tm := signComparisonTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  bound := Polynomial.C 1

private theorem sign_comparison_machine_computes (a b lt gt : Bool) :
    signComparisonMachine.runs [a, b, lt, gt] [selectSignedLess a b lt gt] := by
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

@[expose] def rationalNumeratorBits (q : ℚ) : Word := Computability.encodeNat q.num.natAbs
@[expose] def rationalDenominatorBits (q : ℚ) : Word := Computability.encodeNat q.den

private theorem rat_word_append_fields (q : ℚ) (tail : Word) :
    ratWord q ++ tail = decide (q.num < 0) ::
      frameWord (rationalNumeratorBits q) (frameWord (rationalDenominatorBits q) tail) := by
  have h (n : ℕ) (w : Word) : natWord n ++ w = frameWord (Computability.encodeNat n) w := by
    simp only [natWord, frameWord, List.append_assoc, List.cons_append, List.nil_append]
  have hSign : (q < 0) ↔ q.num < 0 := Rat.num_neg.symm
  simp only [ratWord,List.append_assoc,List.singleton_append,h,hSign,rationalNumeratorBits,rationalDenominatorBits]
  simp only [List.cons_append,h]

noncomputable def rationalNumeratorMachine : Machine :=
  Machine.compose Machine.dropBit Machine.keepFrameContext

noncomputable def rationalDenominatorMachine : Machine :=
  Machine.compose Machine.dropBit (Machine.compose Machine.takeFramePayload Machine.keepFrameContext)

private noncomputable def dropRationalMachine : Machine :=
  Machine.compose Machine.dropBit (Machine.compose Machine.takeFramePayload Machine.takeFramePayload)

theorem rational_numerator_machine_computes (q : ℚ) (tail : Word) :
    rationalNumeratorMachine.runs (ratWord q ++ tail) (rationalNumeratorBits q) := by
  rw [rat_word_append_fields]
  exact Machine.runs_compose _ _ _ _ _ (runs_dropLeading _ _)
    (Machine.runs_keepFrameContext (rationalNumeratorBits q) (frameWord (rationalDenominatorBits q) tail))

theorem rational_denominator_machine_computes (q : ℚ) (tail : Word) :
    rationalDenominatorMachine.runs (ratWord q ++ tail) (rationalDenominatorBits q) := by
  rw [rat_word_append_fields]
  exact Machine.runs_compose _ _ _ _ _ (runs_dropLeading _ _)
    (Machine.runs_compose _ _ _ _ _
      (Machine.runs_takeFramePayload (rationalNumeratorBits q) (frameWord (rationalDenominatorBits q) tail))
      (Machine.runs_keepFrameContext (rationalDenominatorBits q) tail))

private theorem drop_rational_machine_computes (q : ℚ) (tail : Word) :
    dropRationalMachine.runs (ratWord q ++ tail) tail := by
  rw [rat_word_append_fields]
  exact Machine.runs_compose _ _ _ _ _ (runs_dropLeading _ _)
    (Machine.runs_compose _ _ _ _ _
      (Machine.runs_takeFramePayload (rationalNumeratorBits q) (frameWord (rationalDenominatorBits q) tail))
      (Machine.runs_takeFramePayload (rationalDenominatorBits q) tail))

private theorem rational_sign_machine_computes (q : ℚ) (tail : Word) :
    Machine.firstBit.runs (ratWord q ++ tail) [decide (q.num < 0)] := by
  rw [rat_word_append_fields]
  exact Machine.runs_firstBit _ _

private noncomputable def rationalCrossProductsMachine : Machine :=
  let rightNumerator := Machine.compose dropRationalMachine rationalNumeratorMachine
  let rightDenominator := Machine.compose dropRationalMachine rationalDenominatorMachine
  let leftProduct := Machine.compose (Machine.pairOutput rationalNumeratorMachine rightDenominator) Machine.multiplyBinary
  let rightProduct := Machine.compose (Machine.pairOutput rightNumerator rationalDenominatorMachine) Machine.multiplyBinary
  Machine.pairOutput leftProduct rightProduct

private theorem rational_cross_products_machine_computes (q r : ℚ) :
    ∃ left right : Word,
      binaryValue left = q.num.natAbs * r.den ∧ binaryValue right = r.num.natAbs * q.den ∧
      rationalCrossProductsMachine.runs (ratWord q ++ ratWord r) (frameWord left right) := by
  have hDrop := drop_rational_machine_computes q (ratWord r)
  have hNr := rational_numerator_machine_computes r []
  have hDr := rational_denominator_machine_computes r []
  rw [List.append_nil] at hNr hDr
  have hLeft := Machine.runs_pairOutput _ _ _ _ _ (rational_numerator_machine_computes q (ratWord r))
    (Machine.runs_compose _ _ _ _ _ hDrop hDr)
  have hRight := Machine.runs_pairOutput _ _ _ _ _
    (Machine.runs_compose _ _ _ _ _ hDrop hNr) (rational_denominator_machine_computes q (ratWord r))
  obtain ⟨left, _, hl, hLeftProduct⟩ := Machine.runs_multiplyBinary (rationalNumeratorBits q) (rationalDenominatorBits r)
  obtain ⟨right, _, hr, hRightProduct⟩ := Machine.runs_multiplyBinary (rationalNumeratorBits r) (rationalDenominatorBits q)
  simp only [rationalNumeratorBits, rationalDenominatorBits, binaryValue_encode] at hl hr
  refine ⟨left, right, hl, hr, ?_⟩
  exact Machine.runs_pairOutput _ _ _ _ _
    (Machine.runs_compose _ _ _ _ _ hLeft hLeftProduct)
    (Machine.runs_compose _ _ _ _ _ hRight hRightProduct)

private noncomputable def unsignedComparisonBitsMachine : Machine :=
  Machine.compose
    (Machine.pairOutput Machine.lessBinary (Machine.compose Machine.swapFrame Machine.lessBinary))
    Machine.dropUnaryPrefix

private theorem unsigned_comparison_bits_machine_computes (left right : Word) :
    unsignedComparisonBitsMachine.runs (frameWord left right)
      [decide (binaryValue left < binaryValue right), decide (binaryValue right < binaryValue left)] := by
  exact Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_lessBinary left right)
      (Machine.runs_compose _ _ _ _ _ (Machine.runs_swapFrame left right) (Machine.runs_lessBinary right left)))
    (runs_unframe [_] [_])

private noncomputable def rationalPairSignsMachine : Machine :=
  Machine.compose (Machine.pairOutput Machine.firstBit (Machine.compose dropRationalMachine Machine.firstBit))
    Machine.dropUnaryPrefix

private theorem rational_pair_signs_machine_computes (q r : ℚ) :
    rationalPairSignsMachine.runs (ratWord q ++ ratWord r) [decide (q.num < 0), decide (r.num < 0)] := by
  have hRight := rational_sign_machine_computes r []
  rw [List.append_nil] at hRight
  exact Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ _ _ _ (rational_sign_machine_computes q (ratWord r))
      (Machine.runs_compose _ _ _ _ _ (drop_rational_machine_computes q (ratWord r)) hRight))
    (runs_unframe [_] [_])

noncomputable def Machine.lessRat : Machine :=
  let compare := Machine.compose rationalCrossProductsMachine unsignedComparisonBitsMachine
  let tests := Machine.compose (Machine.pairOutput rationalPairSignsMachine compare) Machine.dropUnaryPrefix
  Machine.compose tests signComparisonMachine

/-- Compare two consecutive rational words by two fixed-width products
and a sign test. No bound on their magnitudes is needed. -/
theorem Machine.runs_lessRat (q r : ℚ) :
    Machine.lessRat.runs (ratWord q ++ ratWord r) [decide (q < r)] := by
  obtain ⟨left, right, hl, hr, hProducts⟩ := rational_cross_products_machine_computes q r
  have hUnsigned := unsigned_comparison_bits_machine_computes left right
  rw [hl, hr] at hUnsigned
  let lt := decide (q.num.natAbs * r.den < r.num.natAbs * q.den)
  let gt := decide (r.num.natAbs * q.den < q.num.natAbs * r.den)
  let a := decide (q.num < 0)
  let b := decide (r.num < 0)
  have hTests := Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ _ _ _ (rational_pair_signs_machine_computes q r)
      (Machine.runs_compose _ _ _ _ _ hProducts hUnsigned))
    (runs_unframe [a, b] [lt, gt])
  have hSelect := sign_comparison_machine_computes a b lt gt
  have hResult : selectSignedLess a b lt gt = decide (q < r) := rational_less_from_magnitudes q r
  rw [hResult] at hSelect
  exact Machine.runs_compose _ _ _ _ _ hTests hSelect

end BoundedWeights
