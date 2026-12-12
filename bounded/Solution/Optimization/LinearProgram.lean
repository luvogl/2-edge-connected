module

public import Model
import Solution.Optimization.ExactLPBridge
import all Solution.Optimization.ExactLP.Slack.BinaryLPAssignment
import all Solution.Optimization.ExactLP.Slack.BoundedLPVertices
import all Solution.Optimization.ExactLP.Slack.LPCertificate
import all Solution.Optimization.ExactLP.Slack.OptimizationReduction

/-! Exact lexicographic optimization of bounded rational linear programs. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

abbrev RationalLP := List ℚ × List (ℚ × List ℚ)

@[expose] def lpDot (cost point : List ℚ) : ℚ := (List.zipWith (· * ·) cost point).sum

lemma lpDot_ofFn {n : ℕ} (a p : Fin n → ℚ) :
    lpDot (List.ofFn a) (List.ofFn p) = ∑ i, a i * p i := ExactLP.listed_dot_of_fn a p

lemma point_ofFn {n : ℕ} (p : List ℚ) (hp : p.length = n) :
    List.ofFn (fun i : Fin n => p[i.val]?.getD 0) = p := by
  apply List.ext_getElem
  · exact List.length_ofFn.trans hp.symm
  · intro i hi h'
    simp only [List.getElem_ofFn,List.getElem?_eq_getElem h',Option.getD_some]

@[expose] def RationalLP.feasible (lp : RationalLP) (point : List ℚ) : Prop :=
  point.length = lp.1.length ∧ ∀ row ∈ lp.2, row.1 ≤ lpDot row.2 point

@[expose] def RationalLP.bounded (lp : RationalLP) : Prop :=
  ∃ bound : ℚ, ∀ point, lp.feasible point → ∀ q ∈ point, |q| ≤ bound

@[expose] def RationalLP.optimal (lp : RationalLP) (point : List ℚ) : Prop :=
  lp.feasible point ∧ ∀ other, lp.feasible other → lpDot lp.1 other ≤ lpDot lp.1 point

@[expose] def RationalLP.word (lp : RationalLP) : Word :=
  natWord lp.1.length ++ natWord lp.2.length ++ lp.1.flatMap ratWord ++ lp.2.flatMap fun r => ratWord r.1 ++ r.2.flatMap ratWord

noncomputable def Machine.optimizeLinearProgram : Machine := ExactLP.binaryBoundedLPOptimizer.toBoundedMachine

private theorem lp_word_eq (lp : RationalLP) : ExactLP.listedLPWord lp = lp.word := by
  have hRat : ExactLP.ratWord = ratWord := funext ExactLP.ratWord_eq
  have hRow : ExactLP.encodeListedLPRow = fun r => ratWord r.1 ++ r.2.flatMap ratWord := by
    funext r
    simp only [ExactLP.encodeListedLPRow,hRat]
  simp only [ExactLP.listedLPWord,RationalLP.word,hRat,hRow]
  rfl

theorem Machine.runs_optimizeLinearProgram (lp : RationalLP) (hr : ∀ row ∈ lp.2, row.2.length = lp.1.length)
    (hb : lp.bounded) (hf : ∃ point, lp.feasible point) :
    ∃ point, lp.optimal point ∧
      (∀ other, lp.optimal other → ∀ j : Fin lp.1.length,
        (∀ i < j.val, other[i]?.getD 0 = point[i]?.getD 0) → other[j.val]?.getD 0 ≤ point[j.val]?.getD 0) ∧
      Machine.optimizeLinearProgram.runs lp.word (point.flatMap ratWord) := by
  obtain ⟨point,ho,hl,hRun⟩ := ExactLP.binary_bounded_lp_optimizer_lex_computes lp hr hb hf
  have hRat : ExactLP.ratWord = ratWord := funext ExactLP.ratWord_eq
  rw [lp_word_eq lp,hRat] at hRun
  exact ⟨point,ho,hl,ExactLP.binaryBoundedLPOptimizer.runs_toBoundedMachine hRun⟩

end BoundedWeights
