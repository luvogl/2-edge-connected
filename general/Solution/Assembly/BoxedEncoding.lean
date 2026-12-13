module

public import Solution.Assembly.BoxedOptimum
public import Solution.Graph.QueryOperations
public import Solution.Machines.WordQueries
import all Solution.Optimization.TwoTermEquation
public import Solution.Optimization.VectorArithmetic
import Solution.Optimization.RationalQueries
import Solution.Optimization.LPFields
import Solution.Machines.GraphPrefix
import Solution.Machines.GuidePrefix
import Solution.Machines.UnaryLookups
import Solution.Machines.MaskSlices
import Mathlib.Tactic

/-! Write the paired-arc flow LP, append one equality per edge, and
extract the physical capacities from the exact optimizer. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Assembly.BoxedInput
open Graph

variable (a : BoxedInput)

@[reducible, expose] def word : Word := graphWord a.G ++ guideWord a.d
@[reducible, expose] def parsed : Word := frameWord (graphWord a.G) (vectorWord a.d)

def parse : WordQuery word parsed :=
  let raw := WordQuery.id word
  let G := raw.mapOutput Machine.graphPrefix (fun a => Machine.runs_graphPrefix a.G (guideWord a.d))
  let d : WordQuery word (fun a => vectorWord a.d) := raw.mapOutput Machine.graphGuide (fun a => by
    simpa only [word,guideWord,vectorWord,List.append_nil,List.flatMap_def,List.map_ofFn,Function.comp_def] using
      Machine.runs_graphGuide a.G a.d [])
  G.pair d

private abbrev EdgeJob := (a : BoxedInput) × E a.G

@[reducible] private def edgeJob (r : EdgeJob) : Word :=
  frameWord (List.replicate r.2.val true) r.1.parsed

private def row (reverse : Bool) (x : EdgeJob) : Word :=
  x.1.network.row (if reverse then x.2.natAdd x.1.G.m else x.2.castAdd x.1.G.m)

private def arcRow (reverse : Bool) : WordQuery edgeJob (row reverse) :=
  let raw := WordQuery.id edgeJob
  let graph : WordQuery edgeJob (fun r => graphWord r.1.G) := raw.right.left
  let ends := raw.left.endTicks (G := fun r : EdgeJob => r.1.G) (e := fun r => r.2) graph
  let price : WordQuery edgeJob (fun r => ratWord (r.1.d r.2)) :=
    (raw.left.pair raw.right.right).mapOutput Machine.ratWordAt (fun r => by
      have h := Machine.runs_ratWordAt (List.ofFn r.1.d) [] r.2.val (by simp)
      simpa only [vectorWord,List.append_nil,List.getElem_ofFn,Fin.eta] using h)
  let data := (WordQuery.const edgeJob [true]).pair price
  match reverse with
  | false => (ends.left.natValue.pair (ends.right.natValue.pair data)).castOutput fun r => by
      simp only [row,network,RootedPurchaseNetwork.row,Bool.false_eq_true,ite_false,Graph.bidirectedArc_castAdd]
  | true => (ends.right.natValue.pair (ends.left.natValue.pair data)).castOutput fun r => by
      simp only [row,network,RootedPurchaseNetwork.row,ite_true,Graph.bidirectedArc_natAdd]

def networkQuery : WordQuery parsed (fun a => a.network.word) :=
  let raw := WordQuery.id parsed
  let n := raw.left.vertexTicks (G := fun a : BoxedInput => a.G)
  let m := raw.left.edgeTicks (G := fun a : BoxedInput => a.G)
  let count : WordQuery parsed (fun a => List.replicate a.network.m true) :=
    (m.append m).castOutput fun _ => List.replicate_append_replicate
  let rows (reverse : Bool) := (m.pair raw).indexedFramed (dataWord := parsed)
    (entry := fun a e => row reverse ⟨a,e⟩) (arcRow reverse)
  let records : WordQuery parsed (fun a => wordBatch (List.ofFn a.network.row)) :=
    ((rows false).append (rows true)).castOutput fun a => by
      change wordBatch _ ++ wordBatch _ = _
      rw [ofFn_addCases]
      simp only [wordBatch,List.flatMap_append,row,Bool.false_eq_true,ite_false,ite_true]
  (n.pair count).pair ((WordQuery.const parsed (frameWord (natWord 0) (ratWord 2))).pair records)

@[reducible, expose] def lpData : Word :=
  frameWord (List.replicate a.network.lp.1.length true) (frameWord a.network.lp.word a.parsed)

private def lpDataQuery : WordQuery parsed lpData :=
  let raw := WordQuery.id parsed
  let lp := networkQuery.mapOutput Machine.encodeRootedFlowLP (fun a => Machine.runs_encodeRootedFlowLP a.network)
  let size := lp.mapOutput Machine.readLPFields (fun a => Machine.runs_readLPFields a.network.lp)
  size.left.pair (lp.pair raw)

private abbrev EquationJob := (a : BoxedInput) × E a.G

@[reducible] private def equationJob (r : EquationJob) : Word :=
  frameWord (List.replicate r.2.val true) r.1.lpData

private def equalityRow : WordQuery equationJob (fun r =>
    (twoTermEquation (r.1.firstColumn r.2) (r.1.reverseColumn r.2) 1 (-1) 0).flatMap RationalLP.rowWord) :=
  let raw := WordQuery.id equationJob
  let m := raw.right.right.right.left.edgeTicks (G := fun r : EquationJob => r.1.G)
  let j : WordQuery equationJob (fun r => List.replicate (r.1.reverseColumn r.2).val true) :=
    (m.append raw.left).castOutput (fun _ => List.replicate_append_replicate)
  let oneNeg := WordQuery.const equationJob (frameWord (ratWord 1) (ratWord (-1)))
  let z := WordQuery.const equationJob (ratWord 0)
  let args : WordQuery equationJob (fun r => twoTermEquationWord (r.1.firstColumn r.2) (r.1.reverseColumn r.2) 1 (-1) 0) :=
    raw.right.left.pair (z.pair (raw.left.pair (j.pair oneNeg)))
  args.mapOutput Machine.twoTermEquation (fun r => Machine.runs_twoTermEquation (r.1.firstColumn r.2) (r.1.reverseColumn r.2) 1 (-1) 0)

def lpQuery : WordQuery parsed (fun a => a.lp.word) :=
  let raw := WordQuery.id lpData
  let m := raw.right.right.left.edgeTicks (G := fun a : BoxedInput => a.G)
  let batch : WordQuery lpData (fun a => a.equalityRows.flatMap RationalLP.rowWord) :=
    ((m.pair raw).indexed (dataWord := lpData)
      (entry := fun a e => (twoTermEquation (a.firstColumn e) (a.reverseColumn e) 1 (-1) 0).flatMap RationalLP.rowWord)
      equalityRow).castOutput fun a => by
        unfold equalityRows
        rw [List.flatMap_assoc]
        simp only [List.flatMap_def,List.finRange,List.map_ofFn,Function.comp_def]
  let count : WordQuery lpData (fun a => List.replicate a.equalityRows.length true) :=
    (m.append m).castOutput fun a => by
      have h : a.equalityRows.length = a.G.m+a.G.m := by
        simp only [equalityRows,List.length_flatMap,twoTermEquation,List.length_cons,List.length_nil,
          List.map_const',List.length_finRange,List.sum_replicate,nsmul_eq_mul,Nat.mul_succ,mul_zero,zero_add]
        rfl
      rw [List.replicate_append_replicate,h]
  lpDataQuery.pipe ((raw.right.left.pair (count.pair batch)).mapOutput Machine.appendLPRows
    (fun a => Machine.runs_appendLPRows a.network.lp a.equalityRows))

@[expose] def solution : List ℚ := Classical.choose a.optimize
lemma solution_spec : Machine.optimizeLinearProgram.runs a.lp.word (a.solution.flatMap ratWord) ∧
    a.G.m ≤ a.solution.length ∧ a.G.boxed (realPoint (a.project a.solution)) ∧ ∀ g, a.G.boxed (realPoint g) →
      a.G.dot a.d (realPoint (a.project a.solution)) ≤ a.G.dot a.d (realPoint g) :=
  Classical.choose_spec a.optimize

@[expose] def guide : Guide a.G := a.project a.solution

def solutionQuery : WordQuery parsed (fun a => a.solution.flatMap ratWord) :=
  lpQuery.mapOutput Machine.optimizeLinearProgram (fun a => a.solution_spec.1)

private abbrev OutputJob := (a : BoxedInput) × E a.G
@[reducible] private def outputJob (r : OutputJob) : Word :=
  frameWord (List.replicate r.2.val true) (r.1.solution.flatMap ratWord)

private def outputAt : WordQuery outputJob (fun r => ratWord (r.1.guide r.2)) :=
  (WordQuery.id outputJob).mapOutput Machine.ratWordAt fun r => by
    have h := Machine.runs_ratWordAt r.1.solution [] r.2.val (r.2.isLt.trans_le r.1.solution_spec.2.1)
    simpa only [List.append_nil,guide,project,List.getElem?_eq_getElem (r.2.isLt.trans_le r.1.solution_spec.2.1),
      Option.getD_some] using h

def guideQuery : WordQuery parsed (fun a => vectorWord a.guide) :=
  let m := (WordQuery.id parsed).left.edgeTicks (G := fun a : BoxedInput => a.G)
  ((m.pair solutionQuery).indexed (dataWord := fun a : BoxedInput => a.solution.flatMap ratWord)
    (entry := fun a i => ratWord (a.guide i)) outputAt).castOutput fun a => by
      simp only [vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def]

end WeightedECSS.Assembly.BoxedInput
