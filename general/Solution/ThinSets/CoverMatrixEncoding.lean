module

public import Solution.ThinSets.CoverEntries
import Solution.Machines.Composition
import Solution.Machines.IndexedBatches
import Solution.Machines.RecordProducts
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Assemble the cover LP from vertex-state and edge-state products. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace WeightedECSS.ThinInput

abbrev CoverRequest := ThinInput × ℚ

@[expose] def requestWord (x : CoverRequest) : Word := frameWord (ratWord x.2) x.1.word

private def pricedVertices : WordQuery requestWord
    (fun x => wordBatch (List.ofFn fun v : V x.1.G => frameWord (x.1.vertexRecord v) (ratWord x.2))) :=
  let fields := WordQuery.id requestWord
  let vertices := fields.right.pipe (vertexRecords.reindex (fun x : CoverRequest => x.1))
  let query := (vertices.pair fields.left.frame).mapOutput (Machine.productRecords Machine.swapFrame) fun x => by
    have h := Machine.runs_productRecords_map Machine.swapFrame (List.finRange x.1.G.n) [x.2] x.1.vertexRecord ratWord
      (fun v q => frameWord (x.1.vertexRecord v) (ratWord q)) (fun v _ q _ => Machine.runs_swapFrame _ _)
    simpa only [← List.ofFn_id,List.map_ofFn,Function.comp_def,id_eq,List.map_cons,List.map_nil,List.flatMap_def,
      flatten_ofFn_singleton,wordBatch,List.flatten_cons,List.flatten_nil,List.append_nil] using h
  query

private def statePairs (b : ℕ) : WordQuery word (fun a => wordBatch (List.ofFn
    ((fun st : Fin (a.stateCount b) × Fin (a.stateCount b) => frameWord (a.stateRecord b st.1) (a.stateRecord b st.2))
      ∘ finProdFinEquiv.symm))) :=
  let states := stateRecords b
  (states.pair states).mapOutput (Machine.productRecords Machine.swapFrame) fun a => by
    have h := Machine.runs_productRecords_map Machine.swapFrame (List.finRange (a.stateCount b)) (List.finRange (a.stateCount b))
      (a.stateRecord b) (a.stateRecord b) (fun i j => frameWord (a.stateRecord b i) (a.stateRecord b j))
      (fun i _ j _ => Machine.runs_swapFrame _ _)
    rw [ofFn_prod]
    simpa only [← List.ofFn_id,List.map_ofFn,Function.comp_def,id_eq] using h

private def nodeOutput (a : ThinInput) (b : ℕ) (q : ℚ) (i : Fin (a.nodeCount b)) : Word :=
  let j := finProdFinEquiv.symm i
  a.nodeColumn b q j.1 j.2

private def pairOutput (a : ThinInput) (b : ℕ) (i : Fin (a.pairCount b)) : Word :=
  let j := finProdFinEquiv.symm i
  let st := finProdFinEquiv.symm j.2
  a.edgeColumn b (a.edgeOrder j.1).val st.1 st.2

private def nodeColumns (b : ℕ) : WordQuery requestWord (fun x => wordBatch (List.ofFn (x.1.nodeOutput b x.2))) :=
  let states := (WordQuery.id requestWord).right.pipe ((stateRecords b).reindex (fun x : CoverRequest => x.1))
  (pricedVertices.pair states).mapOutput (Machine.productRecords (nodeColumnQuery b).machine) fun x => by
    have h := Machine.runs_productRecords_map (nodeColumnQuery b).machine (List.finRange x.1.G.n)
      (List.finRange (x.1.stateCount b)) (fun v => frameWord (x.1.vertexRecord v) (ratWord x.2)) (x.1.stateRecord b)
      (x.1.nodeColumn b x.2) (fun v _ i _ => (nodeColumnQuery b).runs ⟨x.1,((v,i),x.2)⟩)
    unfold nodeOutput
    rw [show (fun i => x.1.nodeColumn b x.2 (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) =
      (fun p : V x.1.G × Fin (x.1.stateCount b) => x.1.nodeColumn b x.2 p.1 p.2) ∘ finProdFinEquiv.symm from rfl,ofFn_prod]
    simpa only [← List.ofFn_id,List.map_ofFn,Function.comp_def,id_eq] using h

private def pairColumns (b : ℕ) : WordQuery word (fun x => wordBatch (List.ofFn (x.pairOutput b))) :=
  (edgeRecords.pair (statePairs b)).mapOutput (Machine.productRecords (edgeColumnQuery b).machine) fun a => by
    let s := a.stateCount b
    have h := Machine.runs_productRecords_map (edgeColumnQuery b).machine (List.finRange a.T.card) (List.finRange (s*s))
      (fun e => a.edgeRecord (a.edgeOrder e).val)
      (fun i => frameWord (a.stateRecord b (finProdFinEquiv.symm i).1) (a.stateRecord b (finProdFinEquiv.symm i).2))
      (fun e i => a.edgeColumn b (a.edgeOrder e).val (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
      (fun e _ i _ => (edgeColumnQuery b).runs ⟨a,(a.edgeOrder e).val,finProdFinEquiv.symm i⟩)
    unfold pairOutput
    rw [show (fun i => a.edgeColumn b (a.edgeOrder (finProdFinEquiv.symm i).1).val
      (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).1 (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).2) =
      (fun p : Fin a.T.card × Fin (s*s) => a.edgeColumn b (a.edgeOrder p.1).val
        (finProdFinEquiv.symm p.2).1 (finProdFinEquiv.symm p.2).2) ∘ finProdFinEquiv.symm from rfl]
    rw [ofFn_prod (fun p : Fin a.T.card × Fin (s*s) => a.edgeColumn b (a.edgeOrder p.1).val
      (finProdFinEquiv.symm p.2).1 (finProdFinEquiv.symm p.2).2)]
    simpa only [← List.ofFn_id,List.map_ofFn,Function.comp_def,id_eq,s] using h

@[expose] def compiledCoordinate (a : ThinInput) (b : ℕ) (q : ℚ) (i : Fin (a.coordCount b)) : Word :=
  let M := a.marginalTableFor b q
  columnRecord (M.columns i) (decide (i ∈ M.enabled)) (M.cost i)

private lemma compile_node (a : ThinInput) (b : ℕ) (q : ℚ) (i : Fin (a.nodeCount b)) :
    a.compiledCoordinate b q (i.castAdd (a.pairCount b)) = a.nodeOutput b q i := by
  have hOrder : a.coordOrder b (i.castAdd (a.pairCount b)) = .inl (a.nodeOrder b i) := by
    simp only [coordOrder,Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd,Equiv.sumCongr_apply,Sum.map_inl]
  have hEnabled : (i.castAdd (a.pairCount b)) ∈ (a.marginalTableFor b q).enabled ↔
      a.G.stateAllowed a.T a.r a.U (finProdFinEquiv.symm i).1 (a.stateOrder b (finProdFinEquiv.symm i).2) := by
    constructor
    · intro he
      have h := (mem_filter.mp he).2
      rwa [hOrder] at h
    · intro he
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [hOrder]
      exact he
  unfold compiledCoordinate
  dsimp only
  have hFlag := (@decide_eq_decide _ _ (inferInstance) (Classical.propDecidable _)).mpr hEnabled
  rw [hFlag]
  change columnRecord (a.columnLabel b (a.coordOrder b _)) _ (a.G.coverCost a.reference q (a.coordOrder b _)) = _
  rw [hOrder]
  simp only [nodeOrder,nodeOutput,nodeColumn,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,Equiv.refl_apply,
    columnLabel,Equiv.symm_apply_apply]
  rfl

private lemma compile_pair (a : ThinInput) (b : ℕ) (q : ℚ) (i : Fin (a.pairCount b)) :
    a.compiledCoordinate b q (i.natAdd (a.nodeCount b)) = a.pairOutput b i := by
  have hOrder : a.coordOrder b (i.natAdd (a.nodeCount b)) = .inr (a.pairOrder b i) := by
    simp only [coordOrder,Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd,Equiv.sumCongr_apply,Sum.map_inr]
  have hEnabled : (i.natAdd (a.nodeCount b)) ∈ (a.marginalTableFor b q).enabled ↔
      a.G.stateCompatible a.T a.r a.U (a.edgeOrder (finProdFinEquiv.symm i).1).val
        (a.stateOrder b (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).1)
        (a.stateOrder b (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).2) := by
    constructor
    · intro he
      have h := (mem_filter.mp he).2
      rwa [hOrder] at h
    · intro he
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [hOrder]
      exact he
  unfold compiledCoordinate
  dsimp only
  have hFlag := (@decide_eq_decide _ _ (inferInstance) (Classical.propDecidable _)).mpr hEnabled
  rw [hFlag]
  change columnRecord (a.columnLabel b (a.coordOrder b _)) _ (a.G.coverCost a.reference q (a.coordOrder b _)) = _
  rw [hOrder]
  simp only [pairOrder,pairOutput,edgeColumn,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,columnLabel,
    Equiv.symm_apply_apply,Graph.coverCost]

def compiledColumns (b : ℕ) : WordQuery requestWord (fun x => wordBatch (List.ofFn (x.1.compiledCoordinate b x.2))) :=
  ((nodeColumns b).append ((WordQuery.id requestWord).right.pipe ((pairColumns b).reindex (fun x : CoverRequest => x.1)))).castOutput
    fun x => by
      rw [show List.ofFn (x.1.compiledCoordinate b x.2) =
          List.ofFn (x.1.nodeOutput b x.2) ++ List.ofFn (x.1.pairOutput b) by
        rw [List.ofFn_add]
        simp only [show ∀ i : Fin (x.1.nodeCount b),
          i.castLE (Nat.le_add_right _ (x.1.pairCount b)) = i.castAdd (x.1.pairCount b) from fun _ => Fin.ext rfl,
          compile_node,compile_pair]]
      simp only [wordBatch,List.flatMap_append,Function.comp_apply]

end WeightedECSS.ThinInput
