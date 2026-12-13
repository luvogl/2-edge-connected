module

public import Solution.ThinSets.CoverLPWriter
import Solution.Machines.BatchLength
import Solution.Machines.FiniteLookup
import Solution.Machines.RationalComparison
import Solution.Machines.UnaryLookups
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Read the selected shadows from the optimizer's node marginals. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace WeightedECSS.ThinInput

structure CoverPoint (b : ℕ) where
  input : ThinInput
  q : ℚ
  assignment : V input.G → input.G.CoverState b

@[expose] def CoverPoint.vector {b : ℕ} (p : CoverPoint b) : Fin (p.input.coordCount b) → ℚ :=
  (p.input.G.coverTree p.input.T p.input.tree.1 p.input.r p.input.U b).atom p.assignment ∘ p.input.coordOrder b

@[expose] def CoverPoint.word {b : ℕ} (p : CoverPoint b) : Word :=
  frameWord (vectorWord p.vector) (requestWord (p.input,p.q))

@[expose] def CoverPoint.shadows {b : ℕ} (p : CoverPoint b) : Finset p.input.G.ShadowIndex :=
  (univ : Finset (V p.input.G)).biUnion fun v => (p.assignment v).indices

private def solutionData {b : ℕ} (p : CoverPoint b) : Word :=
  frameWord (List.replicate p.input.G.n true)
    (frameWord (List.replicate (p.input.stateCount b) true)
      (frameWord (wordBatch (List.ofFn (p.input.stateRecord b))) (vectorWord p.vector)))

private def dataQuery (b : ℕ) : WordQuery (CoverPoint.word (b := b)) solutionData :=
  let fields := WordQuery.id (CoverPoint.word (b := b))
  let states := fields.right.right.pipe ((stateRecords b).reindex (fun p : CoverPoint b => p.input))
  let count := states.mapOutput Machine.batchUnaryLength (fun p => by
    simpa only [List.length_ofFn,Function.comp_apply] using Machine.runs_batchUnaryLength (List.ofFn (p.input.stateRecord b)))
  let vertices := fields.right.right.pipe (inputSize.reindex (fun p : CoverPoint b => p.input))
  vertices.pair (count.pair (states.pair fields.left))

private abbrev ShadowPick (b : ℕ) := (p : CoverPoint b) × p.input.G.ShadowIndex
private abbrev VertexPick (b : ℕ) := (x : ShadowPick b) × V x.1.input.G
private abbrev StatePick (b : ℕ) := (x : VertexPick b) × Fin (x.1.1.input.stateCount b)

private def shadowPickWord {b : ℕ} (x : ShadowPick b) : Word :=
  frameWord (List.replicate x.2.val true) (solutionData x.1)

private def vertexPickWord {b : ℕ} (x : VertexPick b) : Word :=
  frameWord (List.replicate x.2.val true) (shadowPickWord x.1)

private def statePickWord {b : ℕ} (x : StatePick b) : Word :=
  frameWord (List.replicate x.2.val true) (vertexPickWord x.1)

private def chosenAt {b : ℕ} (x : StatePick b) : ℚ :=
  if x.1.1.1.input.stateOrder b x.2 = x.1.1.1.assignment x.1.2 then 1 else 0

private lemma atom_at_node {b : ℕ} (x : StatePick b) :
    let a := x.1.1.1.input
    let j := (finProdFinEquiv (x.1.2,x.2)).castAdd (a.pairCount b)
    x.1.1.1.vector j = chosenAt x := by
  simp only [CoverPoint.vector,Function.comp_apply,coordOrder,Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply,Sum.map_inl,nodeOrder,Equiv.symm_apply_apply,Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,
    Equiv.refl_apply,TreeConstraints.atom,chosenAt]
  by_cases h : x.1.1.1.input.stateOrder b x.2 = x.1.1.1.assignment x.1.2 <;> simp only [h,ite_true,ite_false]

private def stateContains (b : ℕ) : WordQuery (statePickWord (b := b)) (fun x =>
    [decide (x.1.1.1.input.stateOrder b x.2 = x.1.1.1.assignment x.1.2 ∧
      x.1.1.2 ∈ (x.1.1.1.input.stateOrder b x.2).indices)]) :=
  let fields := WordQuery.id (statePickWord (b := b))
  let j := fields.left
  let v := fields.right.left
  let i := fields.right.right.left
  let dataWord := fields.right.right.right
  let size := dataWord.right.left
  let states := dataWord.right.right.left
  let point := dataWord.right.right.right
  let record := WordQuery.batchLookup (A := StatePick b) (n := fun x => x.1.1.1.input.stateCount b)
    (i := Sigma.snd) (record := fun x => x.1.1.1.input.stateRecord b) j states
  let hasShadow := WordQuery.maskBit (A := StatePick b) (n := fun x => x.1.1.1.input.G.n*x.1.1.1.input.G.n)
    (i := fun x => x.1.1.2) (mask := fun x => (x.1.1.1.input.stateOrder b x.2).indices) i record.right.left
  let offset := (j.append (v.mulUnary size)).castOutput fun (x : StatePick b) =>
    (List.replicate_add x.2.val (x.1.2.val*x.1.1.1.input.stateCount b) true).symm
  let entry : WordQuery (statePickWord (b := b)) (fun x => ratWord (chosenAt x)) :=
    (offset.pair point).mapOutput Machine.ratWordAt fun x => by
      let p := x.1.1.1
      let a := p.input
      let j := (finProdFinEquiv (x.1.2,x.2)).castAdd (a.pairCount b)
      have hAt := Machine.runs_ratWordAt (List.ofFn p.vector) [] j.val (by simpa only [List.length_ofFn] using j.isLt)
      simp only [List.append_nil,List.getElem_ofFn,Fin.eta] at hAt
      rw [show p.vector j = chosenAt x from atom_at_node x] at hAt
      have hj : j.val = x.2.val+x.1.2.val*a.stateCount b := by
        change x.2.val+a.stateCount b*x.1.2.val = _
        ac_rfl
      simpa only [hj,vectorWord,p,a] using hAt
  let isChosen := ((WordQuery.const _ (ratWord 0)).append entry).mapOutput Machine.lessRat (fun x =>
    Machine.runs_lessRat 0 (chosenAt x))
  (isChosen.andBit hasShadow).castOutput fun x => by
    apply congrArg (fun z : Bool => [z])
    rw [← Bool.decide_and,decide_eq_decide]
    simp only [chosenAt]
    split <;> simp_all

private def vertexContains (b : ℕ) : WordQuery (vertexPickWord (b := b))
    (fun x => [decide (x.1.2 ∈ (x.1.1.assignment x.2).indices)]) :=
  let fields := WordQuery.id (vertexPickWord (b := b))
  (WordQuery.checkExists (n := fun x : VertexPick b => x.1.1.input.stateCount b) (dataWord := vertexPickWord)
    (p := fun x j => x.1.1.input.stateOrder b j = x.1.1.assignment x.2 ∧ x.1.2 ∈ (x.1.1.input.stateOrder b j).indices)
    (fields.right.right.right.left.pair fields) (stateContains b)).castOutput fun x => by
      apply congrArg (fun z : Bool => [z])
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨j,h,hi⟩
        exact h ▸ hi
      · intro hi
        obtain ⟨j,h⟩ := (x.1.1.input.stateOrder b).surjective (x.1.1.assignment x.2)
        exact ⟨j,h,h.symm ▸ hi⟩

private def selectedShadow (b : ℕ) : WordQuery (shadowPickWord (b := b)) (fun x => [decide (x.2 ∈ x.1.shadows)]) :=
  let fields := WordQuery.id (shadowPickWord (b := b))
  (WordQuery.checkExists (n := fun x : ShadowPick b => x.1.input.G.n) (dataWord := shadowPickWord)
    (p := fun x v => x.2 ∈ (x.1.assignment v).indices) (fields.right.left.pair fields) (vertexContains b)).castOutput fun x => by
      apply congrArg (fun z : Bool => [z])
      apply decide_eq_decide.mpr
      simp only [CoverPoint.shadows,mem_biUnion,mem_univ,true_and]

def selectedShadows (b : ℕ) : WordQuery (CoverPoint.word (b := b)) (fun x => setWord x.shadows) :=
  let fields := WordQuery.id (CoverPoint.word (b := b))
  let size := fields.right.right.pipe (shadowSize.reindex (fun p : CoverPoint b => p.input))
  (WordQuery.writeMask (n := fun p : CoverPoint b => p.input.G.n*p.input.G.n) (dataWord := solutionData)
    (p := fun x i => i ∈ x.shadows) (size.pair (dataQuery b)) (selectedShadow b)).castOutput fun x => by
      have h : univ.filter (fun i => i ∈ x.shadows) = x.shadows := by simp
      rw [h]

end WeightedECSS.ThinInput
