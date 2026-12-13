module

public import Solution.Banks.Input
public import Solution.Banks.BankEndpoints
import all Solution.Banks.Input
import Solution.Graph.DegreeEncoding
import Solution.Graph.Connectivity
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.MaskOperations
import Solution.Machines.MaskTests
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Test whether two labels are opposite choices in a complementary bank. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private structure Data where
  input : Input
  between : input.G.betweenChildren input.F input.X

private def Data.word (a : Data) : Word :=
  frameWord a.input.parsed (frameWord (componentsTable a.input) (setWord (a.input.U.biUnion id)))

private def prepareData : WordQuery (Input.parsed ∘ Data.input) Data.word :=
  let raw := WordQuery.id Input.parsed
  (raw.pair (componentMasks.pair eligibleShore)).reindex Data.input

private abbrev EdgeIndex := (a : Data) × E a.input.G
private def edgeWord (e : EdgeIndex) : Word := frameWord (List.replicate e.2.val true) e.1.word

private def endpointTicks (side : Bool) : WordQuery edgeWord
    (fun e => List.replicate (e.1.input.G.arcEnds (e.2,side)).1.val true) :=
  let raw := WordQuery.id edgeWord
  let ends := (raw.left.pair raw.right.left.left).mapOutput Machine.edgeEndpointsAt
    (fun e => Machine.runs_edgeEndpointsAt e.1.input.G e.2)
  match side with
  | false => ends.left
  | true => ends.right

private def endpointBlock (side : Bool) : WordQuery edgeWord
    (fun e => setWord (e.1.input.G.bankEndpoint e.1.input.F e.2 side)) :=
  let table := (WordQuery.id edgeWord).right.right.left
  (endpointTicks side).batchLookup (n := fun e : EdgeIndex => e.1.input.G.n)
    (i := fun e : EdgeIndex => (e.1.input.G.arcEnds (e.2,side)).1)
    (record := fun (e : EdgeIndex) (v : V e.1.input.G) => setWord (e.1.input.G.component e.1.input.F v)) table

private def inCandidates : WordQuery edgeWord (fun e => [decide (e.2 ∈ e.1.input.X)]) :=
  let raw := WordQuery.id edgeWord
  raw.left.maskBit raw.right.left.right.right.right.right.left

private def insideEligible : WordQuery edgeWord (fun e => [decide (e.2 ∈ e.1.input.G.internal e.1.input.X (e.1.input.U.biUnion id))]) :=
  let mask := (WordQuery.id edgeWord).right.right.right
  (inCandidates.andBit (((endpointTicks false).maskBit mask).andBit ((endpointTicks true).maskBit mask))).castOutput fun e => by
    congr 1
    rw [← Bool.decide_and,← Bool.decide_and]
    exact decide_eq_decide.mpr (by simp only [Graph.internal,mem_filter,Graph.arcEnds,Bool.false_eq_true,ite_true,ite_false,Prod.fst_swap])

private abbrev PairIndex := (e : EdgeIndex) × E e.1.input.G
private def pairWord (b : PairIndex) : Word := frameWord (List.replicate b.2.val true) (edgeWord b.1)
private def secondEdge (b : PairIndex) : EdgeIndex := ⟨b.1.1,b.2⟩

private def secondEdgeWord : WordQuery pairWord (fun b => edgeWord (secondEdge b)) :=
  let raw := WordQuery.id pairWord
  raw.left.pair raw.right.right

private def nativeBankEquality : WordQuery pairWord (fun b => [
    decide ((b.1.1.input.G.bankEndpoint b.1.1.input.F b.1.2 false =
      b.1.1.input.G.bankEndpoint b.1.1.input.F b.2 false ∧
      b.1.1.input.G.bankEndpoint b.1.1.input.F b.1.2 true =
      b.1.1.input.G.bankEndpoint b.1.1.input.F b.2 true) ∨
    (b.1.1.input.G.bankEndpoint b.1.1.input.F b.1.2 false =
      b.1.1.input.G.bankEndpoint b.1.1.input.F b.2 true ∧
      b.1.1.input.G.bankEndpoint b.1.1.input.F b.1.2 true =
      b.1.1.input.G.bankEndpoint b.1.1.input.F b.2 false))]) :=
  let raw := WordQuery.id pairWord
  let l (side : Bool) := raw.right.pipe ((endpointBlock side).reindex Sigma.fst)
  let r (side : Bool) := secondEdgeWord.pipe ((endpointBlock side).reindex secondEdge)
  let eq (side side' : Bool) := ((l side).pair (r side')).mapOutput Machine.equalMasks
    (fun b => Machine.runs_equalMasks
      (b.1.1.input.G.bankEndpoint b.1.1.input.F b.1.2 side)
      (b.1.1.input.G.bankEndpoint b.1.1.input.F b.2 side'))
  (((eq false false).andBit (eq true true)).orBit ((eq false true).andBit (eq true false))).castOutput
    (fun _ => by simp only [Bool.decide_or,Bool.decide_and])

private abbrev Candidates := {b : PairIndex // b.1.2 ∈ b.1.1.input.X ∧ b.2 ∈ b.1.1.input.X}
private def candidatesWord (b : Candidates) : Word := pairWord b.val

private def sameBankQuery : WordQuery candidatesWord
    (fun b => [decide (b.1.1.1.input.G.sameLocalBank b.1.1.1.input.F b.1.1.2 b.1.2)]) :=
  (nativeBankEquality.reindex (Subtype.val : Candidates → PairIndex)).castOutput fun b => by
    simp only [Function.comp_def]
    congr 1
    exact decide_eq_decide.mpr ((b.1.1.1.input.G.sameLocalBank_iff_endpoints
      (b.1.1.1.between b.1.1.2 b.property.1) (b.1.1.1.between b.1.2 b.property.2)).symm)

private def pairLabelTicks : WordQuery pairWord (fun b => List.replicate b.1.1.input.G.m true) :=
  (WordQuery.id pairWord).right.right.left.pipe (labels.reindex fun b : PairIndex => b.1.1.input)

private def pairMask : WordQuery pairWord (fun p => setWord ({p.1.2,p.2} : Edges p.1.1.input.G)) :=
  let raw := WordQuery.id pairWord
  let zero := pairLabelTicks.mapOutput (Machine.mapWord (fun _ => [false]) []) (output := fun b => setWord (∅ : Edges b.1.1.input.G))
    (fun b => by
      simpa only [List.append_nil,List.flatMap_def,List.map_replicate,List.flatten_replicate_singleton,setWord,
        notMem_empty,decide_false,List.ofFn_const] using Machine.runs_mapWord (fun _ => [false]) [] (List.replicate b.1.1.input.G.m true))
  let first := (raw.left.pair zero).mapOutput Machine.insertMaskBit (fun b =>
    Machine.runs_insertMaskBit (∅ : Edges b.1.1.input.G) b.2)
  (raw.right.left.pair first).mapOutput Machine.insertMaskBit (fun b =>
    Machine.runs_insertMaskBit (insert b.2 (∅ : Edges b.1.1.input.G)) b.1.2)

private def pairWithForest : WordQuery pairWord (fun p => setWord (p.1.1.input.F ∪ ({p.1.2,p.2} : Edges p.1.1.input.G))) :=
  let raw := WordQuery.id pairWord
  let F := raw.right.right.left.right.right.right.left
  (F.pair pairMask).mapOutput (Machine.zipMasks (· || ·)) fun p => by
    have h := Machine.runs_zipMasks (· || ·) (setWord p.1.1.input.F) (setWord ({p.1.2,p.2} : Edges p.1.1.input.G))
      (by simp only [setWord,List.length_ofFn])
    have he := zipMasks_setWord (· || ·) p.1.1.input.F {p.1.2,p.2} (p.1.1.input.F ∪ {p.1.2,p.2})
      (fun e => by rw [← Bool.decide_or]; exact decide_eq_decide.mpr mem_union.symm)
    rwa [he] at h

private abbrev PairVertex := (p : PairIndex) × V p.1.1.input.G
private def pairVertexWord (b : PairVertex) : Word := frameWord (List.replicate b.2.val true) (pairWord b.1)

private def pairDegrees (forest : Bool) : WordQuery pairVertexWord
    (fun b => natWord (b.1.1.1.input.G.degree
      ((if forest then b.1.1.1.input.F else ∅) ∪ {b.1.1.2,b.1.2}) b.2)) :=
  let raw := WordQuery.id pairVertexWord
  let graph := raw.right.right.right.left.left
  let mask := match forest with
    | false => (raw.right.pipe (pairMask.reindex Sigma.fst)).castOutput fun b => by simp
    | true => raw.right.pipe (pairWithForest.reindex Sigma.fst)
  (raw.left.pair (graph.pair mask)).mapOutput Machine.degreeOnMask (fun b =>
    Machine.runs_degreeOnMask b.1.1.1.input.G _ b.2)

private def pairingDegree (b : PairVertex) : Prop :=
  0 < b.1.1.1.input.G.degree {b.1.1.2,b.1.2} b.2 →
    b.1.1.1.input.G.degree (b.1.1.1.input.F ∪ {b.1.1.2,b.1.2}) b.2 ≤ 2

private def goodPairVertex : WordQuery pairVertexWord (fun b => [decide (pairingDegree b)]) :=
  let z := WordQuery.const pairVertexWord (natWord 0)
  let limit := WordQuery.const pairVertexWord (natWord 3)
  (((z.compareNat (pairDegrees false)).notBit).orBit ((pairDegrees true).compareNat limit)).castOutput fun b => by
    congr 1
    rw [← decide_not,← Bool.decide_or]
    apply decide_eq_decide.mpr
    simp only [pairingDegree,Bool.false_eq_true,ite_true,ite_false,empty_union]
    omega

private def pairOpposite : WordQuery candidatesWord
    (fun b => [decide (b.1.1.1.input.G.oppositeChoices b.1.1.1.input.F b.1.1.2 b.1.2)]) :=
  let raw := WordQuery.id pairWord
  let count := raw.right.right.left.pipe (vertices.reindex fun b : PairIndex => b.1.1.input)
  let deg := (count.pair raw).checkAll (n := fun b => b.1.1.input.G.n) (dataWord := pairWord)
    (p := fun b (v : V b.1.1.input.G) => pairingDegree ⟨b,v⟩) goodPairVertex
  let ne := (raw.left.natValue.eqNat raw.right.left.natValue).notBit
  (((ne.reindex Subtype.val).andBit sameBankQuery).andBit (deg.reindex Subtype.val)).castOutput fun b => by
    congr 1
    rw [← decide_not,← Bool.decide_and,← Bool.decide_and]
    exact decide_eq_decide.mpr (by simp only [Graph.oppositeChoices,Fin.val_inj,pairingDegree,and_assoc,ne_comm])

private def pairFilter (a : Data) (e f : E a.input.G) : Prop :=
  e ∈ a.input.X ∧ f ∈ a.input.X ∧ a.input.G.oppositeChoices a.input.F e f

private def pairFilterQuery : WordQuery pairWord (fun b => [decide (pairFilter b.1.1 b.1.2 b.2)]) :=
  let raw := WordQuery.id pairWord
  let both := (raw.right.pipe (inCandidates.reindex Sigma.fst)).andBit (secondEdgeWord.pipe (inCandidates.reindex secondEdge))
  ⟨both.machine.chooseQuery pairOpposite.machine (Machine.constantWord [false]),fun b => by
    have hFlag := both.runs b
    rw [← Bool.decide_and] at hFlag
    exact Machine.runs_chooseQuery _ _ _ hFlag
      (fun h => by
        have hp : b.1.2 ∈ b.1.1.input.X ∧ b.2 ∈ b.1.1.input.X := of_decide_eq_true h
        have hr := pairOpposite.runs ⟨b,hp⟩
        simpa only [candidatesWord,pairFilter,hp.1,hp.2,true_and] using hr)
      (fun h => by
        have hn : ¬ pairFilter b.1.1 b.1.2 b.2 := fun hp => of_decide_eq_false h ⟨hp.1,hp.2.1⟩
        rw [decide_eq_false hn]
        exact Machine.runs_constantWord _ [false])⟩

end WeightedECSS.Bank
