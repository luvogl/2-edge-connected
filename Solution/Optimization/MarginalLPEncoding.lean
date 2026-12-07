module

public import Solution.Optimization.MarginalDescriptors
public import Solution.Optimization.LPBoxEncoding
import Solution.Machines.BatchLength
import Solution.Machines.RecordProducts
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.UnaryBounds
import Solution.Machines.UnaryArithmetic

/-! Compile a marginal table into the standard listed-LP encoding. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

@[expose] def MarginalEquation.rows (cols : List MarginalColumn) (e : MarginalEquation) :
    List (ℚ × List ℚ) :=
  [(e.rhs,cols.map e.coef),(-e.rhs,cols.map (fun c => -e.coef c))]

@[expose] def marginalTableLP {n : ℕ} (columns : Fin n → MarginalColumn) (equations : List MarginalEquation)
    (enabled : Finset (Fin n)) (costs : Fin n → ℚ) : RationalLP :=
  (List.ofFn costs,(List.ofFn (coordinateBoxRows enabled)).flatten ++ equations.flatMap (MarginalEquation.rows (List.ofFn columns)))

private abbrev MarginalRowRequest := MarginalEquation × List MarginalColumn

private def marginalRowInput (x : MarginalRowRequest) : Word := frameWord x.1.word (wordBatch (x.2.map MarginalColumn.word))

private def oneMarginalRow (reverse : Bool) : WordQuery marginalRowInput
    (fun x => RationalLP.rowWord (if reverse then (-x.1.rhs,x.2.map (fun c => -x.1.coef c)) else (x.1.rhs,x.2.map x.1.coef))) :=
  let parts := WordQuery.id marginalRowInput
  let rhs := parts.left.mapOutput (Machine.marginalRhs reverse) (fun x => Machine.runs_marginalRhs reverse x.1)
  let terms := parts.mapOutput (Machine.mapSharedRecords (Machine.marginalCoefficient reverse)) (fun x =>
    Machine.runs_mapSharedRecords _ x.1.word x.2 MarginalColumn.word
      (fun c => ratWord (if reverse then -x.1.coef c else x.1.coef c))
      (fun c _ => Machine.runs_marginalCoefficient reverse x.1 c))
  (rhs.append terms).castOutput fun x => by
    cases reverse <;> simp only [Bool.false_eq_true,ite_false,ite_true,RationalLP.rowWord,List.flatMap_map]

private def marginalRow : WordQuery marginalRowInput (fun x => (x.1.rows x.2).flatMap RationalLP.rowWord) :=
  ((oneMarginalRow false).append (oneMarginalRow true)).castOutput fun x =>
    by simp only [Bool.false_eq_true,ite_false,ite_true,MarginalEquation.rows,List.flatMap_cons,List.flatMap_nil,List.append_nil]

noncomputable def Machine.writeMarginalEquations : Machine := Machine.mapSharedRecords marginalRow.machine

theorem Machine.runs_writeMarginalEquations (cols : List MarginalColumn) (eqs : List MarginalEquation) :
    Machine.writeMarginalEquations.runs (frameWord (wordBatch (cols.map MarginalColumn.word)) (wordBatch (eqs.map MarginalEquation.word)))
      ((eqs.flatMap (MarginalEquation.rows cols)).flatMap RationalLP.rowWord) := by
  rw [List.flatMap_assoc]
  exact Machine.runs_mapSharedRecords _ _ eqs MarginalEquation.word _ (fun e _ => marginalRow.runs (e,cols))

structure MarginalTable where
  n : ℕ
  columns : Fin n → MarginalColumn
  equations : List MarginalEquation
  enabled : Finset (Fin n)
  cost : Fin n → ℚ

@[expose] def MarginalTable.word (M : MarginalTable) : Word :=
  frameWord (setWord M.enabled)
    (frameWord ((List.ofFn M.cost).flatMap ratWord)
      (frameWord (wordBatch ((List.ofFn M.columns).map MarginalColumn.word)) (wordBatch (M.equations.map MarginalEquation.word))))

@[expose] def MarginalTable.lp (M : MarginalTable) : RationalLP := marginalTableLP M.columns M.equations M.enabled M.cost

private def listedMarginalQuery : WordQuery MarginalTable.word (fun M => M.lp.word) :=
  let input := WordQuery.id MarginalTable.word
  let flags := input.left
  let costs := input.right.left
  let tables := input.right.right
  let width : WordQuery MarginalTable.word (fun M => List.replicate M.n true) :=
    flags.mapOutput Machine.wordLength (fun M => by
      simpa only [setWord,List.length_ofFn] using Machine.runs_wordLength (setWord M.enabled))
  let eqCount : WordQuery MarginalTable.word (fun M => List.replicate M.equations.length true) :=
    tables.right.mapOutput Machine.batchUnaryLength (fun M => by
      simpa only [List.length_map] using Machine.runs_batchUnaryLength (M.equations.map MarginalEquation.word))
  let rows := (width.append eqCount).mapOutput (Machine.unaryLengthAffine 2 0) (fun M => by
    simpa only [List.length_append,List.length_replicate,Nat.add_zero] using
      Machine.runs_unaryLengthAffine 2 0 (List.replicate M.n true ++ List.replicate M.equations.length true))
  let box := flags.mapOutput Machine.writeBoxRows (fun M => Machine.runs_writeBoxRows M.enabled)
  let equations := tables.mapOutput Machine.writeMarginalEquations (fun M =>
    Machine.runs_writeMarginalEquations (List.ofFn M.columns) M.equations)
  (width.natValue.append (rows.natValue.append (costs.append (box.append equations)))).castOutput fun M => by
    simp only [MarginalTable.lp,marginalTableLP,RationalLP.word_eq,List.length_append,List.length_ofFn,List.flatMap_append,
      List.append_assoc]
    have hBox (i : Fin M.n) : (coordinateBoxRows M.enabled i).length = 2 := rfl
    have hEq (e : MarginalEquation) : (e.rows (List.ofFn M.columns)).length = 2 := rfl
    have hBounding : (List.ofFn (coordinateBoxRows M.enabled)).flatten.length = M.n*2 := by
      simp only [List.length_flatten,List.map_ofFn,Function.comp_def,hBox,List.ofFn_const,List.sum_replicate,Nat.nsmul_eq_mul]
    have hEquations : (M.equations.flatMap (MarginalEquation.rows (List.ofFn M.columns))).length = M.equations.length*2 := by
      simp only [List.length_flatMap,hEq,List.map_const',List.sum_replicate,Nat.nsmul_eq_mul]
    rw [hBounding,hEquations,Nat.add_mul]

noncomputable def Machine.writeMarginalLP : Machine := listedMarginalQuery.machine

theorem Machine.runs_writeMarginalLP (M : MarginalTable) : Machine.writeMarginalLP.runs M.word M.lp.word :=
  listedMarginalQuery.runs M

end BoundedWeights
