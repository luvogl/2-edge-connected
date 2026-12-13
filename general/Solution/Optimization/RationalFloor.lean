module

public import Solution.Optimization.RationalArithmetic
import Solution.Machines.Composition
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameOperations
import Solution.Optimization.ExactLPBridge
import all Solution.Optimization.ExactLP.Machines.BinaryArithmetic
import all Solution.Optimization.ExactLP.Slack.BinaryRationalFloor
import all Solution.Optimization.ExactLP.Slack.BinaryRationalCanonicalization
import all Solution.Optimization.ExactLP.Slack.BinaryRationalArithmetic
import all Solution.Optimization.ExactLP.WordEncoding
import Mathlib.Tactic

/-! Round a rational down to an integer, retaining the canonical rational encoding. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

def Machine.floorRat : Machine :=
  let binary := ExactLP.binaryRationalWordOfRatMachine.toMachine
  let digits := binary.compose ExactLP.binaryRationalFloorMachine.toMachine
  (digits.pairOutput (Machine.constantWord [true])).compose ExactLP.canonicalBinaryRationalMachine.toMachine

theorem Machine.runs_floorRat (q : ℚ) : Machine.floorRat.runs (ratWord q) (ratWord (⌊q⌋ : ℚ)) := by
  let b := ExactLP.binaryRationalWordOfRat q
  have hb := ExactLP.binaryRationalWordOfRatMachine.runs_toMachine (ExactLP.binary_rational_word_of_rat_machine_computes q [])
  simp only [List.append_nil,ExactLP.ratWord_eq] at hb
  obtain ⟨digits,hDigits,hSign,_,hRun⟩ :=
    ExactLP.binary_rational_floor_machine_computes b (ExactLP.binary_rational_word_of_rat_valid q)
  let result : ExactLP.BinaryRationalWord := ⟨digits,[true]⟩
  have hValid : result.valid := by
    refine ⟨?_,by change 0 < ExactLP.binaryWordValue [true]; decide⟩
    change digits ≠ []
    intro he
    rw [he] at hSign
    cases hSign
  have hValue : result.value = (⌊q⌋ : ℚ) := by
    have hh := ExactLP.binary_rational_word_of_rat_value q
    change (ExactLP.signedBinaryWordValue digits : ℚ)/(ExactLP.binaryWordValue [true] : ℚ) = (⌊q⌋ : ℚ)
    rw [show ExactLP.binaryWordValue [true] = 1 by decide,Nat.cast_one,div_one,hDigits,hh]
  have hFloor := Machine.runs_compose _ _ _ _ _ hb (ExactLP.binaryRationalFloorMachine.runs_toMachine hRun)
  have hc := ExactLP.canonicalBinaryRationalMachine.runs_toMachine
    (ExactLP.canonical_binary_rational_machine_computes result hValid)
  rw [hValue,ExactLP.ratWord_eq] at hc
  exact Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ (ratWord q) _ _ hFloor (Machine.runs_constantWord (ratWord q) [true])) hc

end WeightedECSS
