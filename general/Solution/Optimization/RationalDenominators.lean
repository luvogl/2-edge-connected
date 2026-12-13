module

public import Solution.Optimization.RationalQueries
public import Solution.Optimization.VectorGrid
import Solution.Machines.BinaryFields
import Solution.Machines.Composition
import Solution.Machines.FiniteLookup
import Solution.Machines.RecordProducts
import Solution.Machines.WordFolds
import Mathlib.Tactic

/-! Compute a common denominator for a framed batch of rationals. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

private def ratDenominator : WordQuery ratWord (fun (q : ℚ) => natWord q.den) where
  machine := Machine.dropBit.compose Machine.dropNatWord
  runs q := by
    have h := Machine.runs_dropBit (decide (q < 0)) (natWord q.num.natAbs ++ natWord q.den)
    exact Machine.runs_compose _ _ _ _ _ h (Machine.runs_dropNatWord q.num.natAbs (natWord q.den))

private theorem natProduct_trace (xs : List ℕ) (a : ℕ) :
    InputBoundedWordFold Machine.multiplyRat (ratWord (a : ℚ)) (xs.map (fun k : ℕ => ratWord (k : ℚ)))
      (ratWord ((a*xs.prod : ℕ) : ℚ)) := by
  induction xs generalizing a with
  | nil => simpa only [List.prod_nil,Nat.mul_one,List.map_nil] using WordFoldTrace.nil (ratWord (a : ℚ))
  | cons k ks ih =>
    have hWidth (m : ℕ) : (ratWord (m : ℚ)).length = 2*m.size+5 := by
      rw [Flow.rat_word_length]
      simp only [Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast]
      rfl
    have hSize : (a*k).size ≤ a.size+k.size := Nat.size_le.mpr (by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self a) (Nat.lt_size_self k))
    have hStep := Machine.runs_multiplyRat (a : ℚ) (k : ℚ)
    rw [← Nat.cast_mul] at hStep
    have hOut : (ratWord ((a*k : ℕ) : ℚ)).length ≤ (ratWord (a : ℚ)).length + (ratWord (k : ℚ)).length := by
      simp only [hWidth]
      omega
    simpa only [List.map_cons,List.prod_cons,Nat.mul_assoc] using WordFoldTrace.cons hStep hOut (ih (a*k))

def Machine.denominatorProduct : Machine :=
  let rows := Machine.mapRecords ratDenominator.ratNaturals.machine
  ((Machine.constantWord (ratWord 1)).pairOutput rows).compose (Machine.foldWords Machine.multiplyRat)

theorem Machine.runs_denominatorProduct (xs : List ℚ) :
    Machine.denominatorProduct.runs (wordBatch (xs.map ratWord)) (ratWord ((xs.map Rat.den).prod : ℚ)) := by
  let values := xs.map Rat.den
  let w := wordBatch (xs.map ratWord)
  have he := Machine.runs_mapRecords ratDenominator.ratNaturals.machine xs ratWord
    (fun q => ratWord (q.den : ℚ)) (fun q _ => ratDenominator.ratNaturals.runs q)
  have hEq : xs.map (fun q => ratWord (q.den : ℚ)) = values.map (fun k : ℕ => ratWord (k : ℚ)) := by
    simp only [values,List.map_map,Function.comp_def]
  rw [hEq] at he
  have hf := Machine.runs_foldWords_inputBounded Machine.multiplyRat _ _ _ (natProduct_trace values 1)
  simp only [Nat.one_mul,Nat.cast_one] at hf
  exact Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ w _ _ (Machine.runs_constantWord w (ratWord 1)) he) hf

end WeightedECSS
