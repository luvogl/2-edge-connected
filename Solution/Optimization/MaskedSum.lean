module

public import Solution.Optimization.VectorArithmetic
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.UnaryBounds
import Solution.Machines.WordTransforms

/-! Sum the rational entries selected by a mask. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

noncomputable def Machine.maskedSum : Machine :=
  let width := Machine.keepFrameContext.compose Machine.wordLength
  let flags := Machine.keepFrameContext.compose (Machine.mapWord (fun b => ratWord (if b then 1 else 0)) [])
  (width.pairOutput (flags.pairOutput Machine.takeFramePayload)).compose Machine.dotRat

theorem Machine.runs_maskedSum {n : ℕ} (A : Finset (Fin n)) (p : Fin n → ℚ) :
    Machine.maskedSum.runs (frameWord (setWord A) (vectorWord p)) (ratWord (∑ i ∈ A, p i)) := by
  let bits := setWord A
  let values := vectorWord p
  let input := frameWord bits values
  let ind (i : Fin n) : ℚ := if i ∈ A then 1 else 0
  have hBits := Machine.runs_keepFrameContext bits values
  have hLen := Machine.runs_wordLength bits
  rw [show bits.length = n from List.length_ofFn] at hLen
  have hFlag := Machine.runs_mapWord (fun b => ratWord (if b then 1 else 0)) [] bits
  have hW : bits.flatMap (fun b => ratWord (if b then 1 else 0)) ++ [] = vectorWord ind := by
    simp only [List.append_nil,bits,setWord,List.flatMap_def,List.map_ofFn,Function.comp_def,decide_eq_true_eq,vectorWord,ind]
  rw [hW] at hFlag
  have hDot := Machine.runs_dotRat ind p
  have hD : lpDot (List.ofFn ind) (List.ofFn p) = ∑ i ∈ A, p i := by
    rw [lpDot_ofFn,show A = univ.filter (· ∈ A) by simp,sum_filter]
    simp only [ind,ite_mul,one_mul,zero_mul]
  rw [hD] at hDot
  exact Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ input _ _ (Machine.runs_compose _ _ _ _ _ hBits hLen)
      (Machine.runs_pairOutput _ _ input _ _ (Machine.runs_compose _ _ _ _ _ hBits hFlag)
        (Machine.runs_takeFramePayload bits values))) hDot

end BoundedWeights
