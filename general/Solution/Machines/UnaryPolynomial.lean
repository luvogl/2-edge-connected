module

public import Solution.Machines.UnaryArithmetic
import Solution.Machines.Composition
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameOperations
import Solution.Machines.WordTransforms
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Produce a unary counter whose size is a fixed polynomial of the input length. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

private def unaryPower (k : ℕ) : Machine :=
  match k with
  | 0 => Machine.constantWord [true]
  | k+1 => ((unaryPower k).pairOutput (Machine.unaryLengthAffine 1 0)).compose Machine.repeatWord

private theorem runs_unaryPower (k : ℕ) (w : Word) :
    (unaryPower k).runs w (List.replicate (w.length^k) true) := by
  induction k with
  | zero => exact Machine.runs_constantWord w [true]
  | succ k ih =>
    have hLength := Machine.runs_unaryLengthAffine 1 0 w
    simp only [Nat.mul_one,add_zero] at hLength
    rw [pow_succ]
    exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ ih hLength)
      (Machine.runs_multiplyUnary (w.length^k) w.length)

private theorem unaryPolynomial_exists (P : Polynomial ℕ) :
    ∃ M : Machine, ∀ w : Word, M.runs w (List.replicate (P.eval w.length) true) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨L,hL⟩ := hp
    obtain ⟨R,hR⟩ := hq
    refine ⟨L.concatOutput R,fun w => ?_⟩
    rw [Polynomial.eval_add,← List.replicate_append_replicate]
    exact Machine.runs_concatOutput _ _ w _ _ (hL w) (hR w)
  | monomial k c =>
    refine ⟨((Machine.constantWord (List.replicate c true)).pairOutput (unaryPower k)).compose Machine.repeatWord,fun w => ?_⟩
    rw [Polynomial.eval_monomial]
    exact Machine.runs_compose _ _ _ _ _
      (Machine.runs_pairOutput _ _ w _ _ (Machine.runs_constantWord w (List.replicate c true)) (runs_unaryPower k w))
      (Machine.runs_multiplyUnary c (w.length^k))

def Machine.unaryPolynomial (P : Polynomial ℕ) : Machine := Classical.choose (unaryPolynomial_exists P)

theorem Machine.runs_unaryPolynomial (P : Polynomial ℕ) (w : Word) :
    (Machine.unaryPolynomial P).runs w (List.replicate (P.eval w.length) true) :=
  Classical.choose_spec (unaryPolynomial_exists P) w

end WeightedECSS
