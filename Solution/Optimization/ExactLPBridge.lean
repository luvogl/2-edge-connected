module

public import Model
public import Solution.Optimization.ExactLP.Model

/-! Shared machine and rational encodings for the exact optimization routines. -/

public section
set_option autoImplicit false

namespace BoundedWeights.ExactLP

def PolyMachine.toBoundedMachine (M : PolyMachine) : BoundedWeights.Machine where
  toTM2ComputableAux := M.toTM2ComputableAux
  finiteAlphabet := M.finiteAlphabet
  bound := M.timeBound

theorem PolyMachine.runs_toBoundedMachine (M : PolyMachine) {input output : Word}
    (h : M.computes input output) : M.toBoundedMachine.runs input output := h

theorem ratWord_eq (q : ℚ) : ratWord q = BoundedWeights.ratWord q := by
  have hs : decide (q.num < 0) = decide (q < 0) := decide_eq_decide.mpr Rat.num_neg
  simp only [ratWord,intWord,BoundedWeights.ratWord,natWord,BoundedWeights.natWord,hs,List.cons_append,List.nil_append]

end BoundedWeights.ExactLP
