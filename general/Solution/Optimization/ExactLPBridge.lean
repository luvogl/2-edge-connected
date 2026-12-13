module

public import Model
public import Solution.Optimization.ExactLP.Model

/-! Shared machine and rational encodings for the exact optimization routines. -/

public section
set_option autoImplicit false

namespace WeightedECSS.ExactLP

def PolyMachine.toMachine (M : PolyMachine) : WeightedECSS.Machine where
  toTM2ComputableAux := M.toTM2ComputableAux
  finiteAlphabet := M.finiteAlphabet
  bound := M.timeBound

theorem PolyMachine.runs_toMachine (M : PolyMachine) {input output : Word}
    (h : M.computes input output) : M.toMachine.runs input output := h

theorem ratWord_eq (q : ℚ) : ratWord q = WeightedECSS.ratWord q := by
  have hs : decide (q.num < 0) = decide (q < 0) := decide_eq_decide.mpr Rat.num_neg
  simp only [ratWord,intWord,WeightedECSS.ratWord,natWord,WeightedECSS.natWord,hs,List.cons_append,List.nil_append]

end WeightedECSS.ExactLP
