module

public import Solution.ThinSets.CoverMatrixEncoding
import Solution.Machines.Composition
import Solution.Machines.RecordProducts
import Solution.Machines.FrameOperations
import Solution.Machines.SharedBatches
import Solution.Machines.IndexedBatches
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Write the objective and equations for the exact cover optimizer. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS.ThinInput

private def totalEquations : WordQuery word (fun a => wordBatch (List.ofFn fun v : V a.G => (totalEquation v.val).word)) :=
  vertexRecords.mapOutput (Machine.mapRecords totalEquationQuery.machine) fun a => by
    have h := Machine.runs_mapRecords totalEquationQuery.machine (List.finRange a.G.n) a.vertexRecord
      (fun v => (totalEquation v.val).word) (fun v _ => totalEquationQuery.runs ⟨a,v⟩)
    simpa only [← List.ofFn_id,List.map_ofFn,Function.comp_def,id_eq] using h

private def sideEquations (side : Bool) (b : ℕ) : WordQuery word (fun a => wordBatch (List.ofFn
    ((fun p : Fin a.T.card × Fin (a.stateCount b) => (sidedEquation side a b (a.edgeOrder p.1).val p.2).word)
      ∘ finProdFinEquiv.symm))) :=
  (edgeRecords.pair (stateRecords b)).mapOutput (Machine.productRecords (sidedEquationQuery side b).machine) fun a => by
    have h := Machine.runs_productRecords_map (sidedEquationQuery side b).machine (List.finRange a.T.card)
      (List.finRange (a.stateCount b)) (fun e => a.edgeRecord (a.edgeOrder e).val) (a.stateRecord b)
      (fun e i => (sidedEquation side a b (a.edgeOrder e).val i).word)
      (fun e _ i _ => (sidedEquationQuery side b).runs ⟨a,(a.edgeOrder e).val,i⟩)
    rw [ofFn_prod]
    simpa only [← List.ofFn_id,List.map_ofFn,Function.comp_def,id_eq] using h

private lemma equationWords (a : ThinInput) (b : ℕ) (q : ℚ) :
    ((a.marginalTableFor b q).equations.map MarginalEquation.word) =
      (List.ofFn fun v : V a.G => (totalEquation v.val).word) ++
      (List.ofFn ((fun p : Fin a.T.card × Fin (a.stateCount b) => (sidedEquation false a b (a.edgeOrder p.1).val p.2).word)
        ∘ finProdFinEquiv.symm)) ++
      (List.ofFn ((fun p : Fin a.T.card × Fin (a.stateCount b) => (sidedEquation true a b (a.edgeOrder p.1).val p.2).word)
        ∘ finProdFinEquiv.symm)) := by
  have castLE_eq_castAdd {m n : ℕ} (i : Fin m) (h : m ≤ m+n) : i.castLE h = i.castAdd n := rfl
  simp only [List.ofFn_add,List.map_append,List.map_ofFn,Function.comp_def,castLE_eq_castAdd,
    equationOrder,Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,Equiv.refl_apply,equationLabel,totalEquation,marginalOrder,sidedEquation,Equiv.prodCongr_apply,
    Prod.map_fst,Prod.map_snd,
    Equiv.symm_apply_apply,ite_true,Bool.false_eq_true,ite_false,List.append_assoc]

private def compiledEquations (b : ℕ) : WordQuery requestWord (fun x =>
    wordBatch ((x.1.marginalTableFor b x.2).equations.map MarginalEquation.word)) :=
  let queries := totalEquations.append ((sideEquations false b).append (sideEquations true b))
  ((WordQuery.id requestWord).right.pipe (queries.reindex (fun x : CoverRequest => x.1))).castOutput fun x => by
    rw [x.1.equationWords b x.2]
    simp only [wordBatch,List.flatMap_append,List.append_assoc,Function.comp_apply]

private def compiledLabels (b : ℕ) : WordQuery requestWord
    (fun x => wordBatch ((List.ofFn (x.1.marginalTableFor b x.2).columns).map MarginalColumn.word)) :=
  (compiledColumns b).mapOutput (Machine.mapRecords Machine.keepFrameContext) fun x => by
    let M := x.1.marginalTableFor b x.2
    have h := Machine.runs_mapRecords Machine.keepFrameContext (List.finRange M.n) (x.1.compiledCoordinate b x.2)
      (fun i => (M.columns i).word) (fun i _ => Machine.runs_keepFrameContext _ _)
    simpa only [← List.ofFn_id,List.map_ofFn,Function.comp_def,id_eq,M] using h

private def compiledFlags (b : ℕ) : WordQuery requestWord (fun x => setWord (x.1.marginalTableFor b x.2).enabled) :=
  let flag := Machine.takeFramePayload.compose Machine.keepFrameContext
  (compiledColumns b).mapOutput (Machine.batch flag) fun x => by
    let M := x.1.marginalTableFor b x.2
    have h := Machine.runs_batch_map flag (List.finRange M.n) (x.1.compiledCoordinate b x.2) (fun i => [decide (i ∈ M.enabled)])
      (fun i _ => Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload _ _) (Machine.runs_keepFrameContext _ _))
    simpa only [← List.ofFn_id,List.map_ofFn,Function.comp_def,id_eq,List.flatMap_def,flatten_ofFn_singleton,setWord,M] using h

private def compiledCost (b : ℕ) : WordQuery requestWord (fun x => (List.ofFn (x.1.marginalTableFor b x.2).cost).flatMap ratWord) :=
  let cost := Machine.takeFramePayload.compose Machine.takeFramePayload
  (compiledColumns b).mapOutput (Machine.batch cost) fun x => by
    let M := x.1.marginalTableFor b x.2
    have h := Machine.runs_batch_map cost (List.finRange M.n) (x.1.compiledCoordinate b x.2) (fun i => ratWord (M.cost i))
      (fun i _ => Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload _ _) (Machine.runs_takeFramePayload _ _))
    simpa only [← List.ofFn_id,List.map_ofFn,Function.comp_def,id_eq,List.flatMap_def,M] using h

def coverLPWriter (b : ℕ) : WordQuery requestWord (fun x => (x.1.coverLP b x.2).word) :=
  ((compiledFlags b).pair ((compiledCost b).pair ((compiledLabels b).pair (compiledEquations b)))).mapOutput
    Machine.writeMarginalLP fun x => by
      rw [← x.1.marginalTableFor_lp b x.2]
      exact Machine.runs_writeMarginalLP (x.1.marginalTableFor b x.2)

end WeightedECSS.ThinInput
