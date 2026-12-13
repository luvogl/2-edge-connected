module

public import Solution.Banks.PathConnectors
public import Solution.Banks.PathOrientationEncoding
import all Solution.Banks.PathConnectors
import all Solution.Banks.PathOrientationEncoding
import all Solution.Banks.OptionSemantics
import all Solution.Banks.OptionEncoding
import all Solution.Banks.BankLeaders
import all Solution.Banks.QuotientEncoding
import all Solution.Banks.ComplementaryLabels
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import Solution.Graph.ForestPaths
import Solution.Machines.BitQueries
import Solution.Machines.ComponentMasks
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Emit the physical choice mask for a union of quotient paths. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private def PathChoices.pathData (p : PathChoices) : PathData := ⟨p.data.quotient,p.labels,p.paths⟩

private def PathChoices.wire (p : PathChoices) : Word :=
  frameWord p.pathData.word (optionsTable p.data)

private def PathChoices.rawWire (p : PathChoices) : Word :=
  frameWord p.data.labelWord (setWord p.labels)

private def preparePathChoices : WordQuery PathChoices.rawWire PathChoices.wire :=
  let raw := WordQuery.id PathChoices.rawWire
  let a := raw.left.left.pipe (quotientGraph.reindex PathChoices.data)
  let opts := raw.left.pipe (optionsTableQuery.reindex PathChoices.data)
  (a.pair raw.right).pair opts

private abbrev ChoiceEdge := (p : PathChoices) × E p.data.quotient
private abbrev ChosenEdge := {p : ChoiceEdge // p.2 ∈ p.1.labels}

private def choiceEdgeWire (p : ChoiceEdge) : Word :=
  frameWord (List.replicate p.2.val true) p.1.wire

private def choicePathEdge (p : ChoiceEdge) : PathEdge := ⟨p.1.pathData,p.2⟩

private def choicePathEdgeQuery : WordQuery choiceEdgeWire (fun p => pathEdgeWord (choicePathEdge p)) :=
  let raw := WordQuery.id choiceEdgeWire
  raw.left.pair raw.right.left

private def choiceLabelTicks : WordQuery PathChoices.wire (fun p => List.replicate p.data.quotient.m true) :=
  (WordQuery.id PathChoices.wire).left.pipe (pathLabelTicks.reindex PathChoices.pathData)

private def chosenEdgeWire (p : ChosenEdge) : Word := choiceEdgeWire p.val

private def chosenOption (p : ChosenEdge) : OptionIndex := p.val.1.optionAt ⟨p.val.2,p.property⟩

private def chosenOptionRecord : WordQuery chosenEdgeWire (fun p => optionRecord (chosenOption p)) :=
  let raw := WordQuery.id chosenEdgeWire
  (raw.left.batchLookup (n := fun p : ChosenEdge => p.val.1.data.input.G.m) (i := fun p => p.val.2)
    (record := fun p e => optionIndexWire ⟨p.val.1.data,e⟩) raw.right.right).castOutput
      (fun p => by
        have h : p.val.2 ∈ p.val.1.data.options := (chosenOption p).property
        simp only [optionIndexWire,h,dite_true]
        rfl)

private def xorBit {A : Type} {input : A → Word} {x y : A → Bool}
    (p : WordQuery input (fun a => [x a])) (q : WordQuery input (fun a => [y a])) :
    WordQuery input (fun a => [x a ^^ y a]) :=
  ⟨Machine.combineBits Bool.xor p.machine q.machine,
    fun a => Machine.runs_combineBits _ _ _ (p.runs a) (q.runs a)⟩

private def PathChoices.transition (p : PathChoices) (e : E p.data.quotient) : Bool :=
  if e ∈ p.labels then p.data.quotient.bankTransition p.sign e else false

private def edgeSelected : WordQuery choiceEdgeWire (fun p => [decide (p.2 ∈ p.1.labels)]) :=
  let raw := WordQuery.id choiceEdgeWire
  raw.left.maskBit raw.right.left.right

private def pathTransitionBit : WordQuery choiceEdgeWire (fun p => [p.1.transition p.2]) :=
  let bits := (xorBit chosenOptionRecord.left chosenOptionRecord.right.left).notBit
  ⟨edgeSelected.machine.chooseQuery bits.machine (Machine.constantWord [false]),fun p =>
    Machine.runs_chooseQuery _ _ _ (edgeSelected.runs p)
      (fun he => by
        have h := of_decide_eq_true he
        simpa only [PathChoices.transition,h,ite_true,chosenEdgeWire,bankTransition,PathChoices.sign,
          chosenOption,PathChoices.optionAt] using bits.runs ⟨p,h⟩)
      (fun he => by
        have h := of_decide_eq_false he
        simpa only [PathChoices.transition,h,ite_false] using Machine.runs_constantWord (choiceEdgeWire p) [false])⟩

private def pathTransitionMask : WordQuery PathChoices.wire
    (fun p => setWord (univ.filter fun e => p.transition e = true)) :=
  let raw := WordQuery.id PathChoices.wire
  (choiceLabelTicks.pair raw).writeMask (n := fun p => p.data.quotient.m) (dataWord := PathChoices.wire)
    (p := fun p e => p.transition e = true) (pathTransitionBit.castOutput fun p => by simp)

private def chosenParity : WordQuery chosenEdgeWire (fun p =>
    [p.val.1.data.quotient.pathParity p.val.1.labels (p.val.1.data.quotient.bankTransition p.val.1.sign)
      (p.val.1.data.quotient.edgePathRoot p.val.1.paths p.val.2) (p.val.1.data.quotient.edgeStart p.val.1.paths p.val.2)]) :=
  let raw := WordQuery.id chosenEdgeWire
  let data := choicePathEdgeQuery.reindex (Subtype.val : ChosenEdge → ChoiceEdge)
  let mask := raw.right.pipe (pathTransitionMask.reindex fun p : ChosenEdge => p.val.1)
  (prefixParity (fun p => choicePathEdge p.val) data (fun p => p.val.1.transition) mask).castOutput fun p => by
    simp only [choicePathEdge,PathChoices.pathData,pathParity]
    congr 4
    exact sum_congr rfl fun e he => by rw [PathChoices.transition,ite_eq_left (p.val.1.data.quotient.path_subset _ _ _ he)]

private def pathChoiceBit : WordQuery chosenEdgeWire (fun p =>
    [p.val.1.data.quotient.connectorChoice p.val.1.paths p.val.1.sign p.val.2]) :=
  let data := choicePathEdgeQuery.reindex (Subtype.val : ChosenEdge → ChoiceEdge)
  let side := data.pipe (pathSide.reindex fun p : ChosenEdge => choicePathEdge p.val)
  let sign := (side.choose chosenOptionRecord.right.left chosenOptionRecord.left).castOutput
    (fun p => by
      cases h : p.val.1.data.quotient.edgeFromSide p.val.1.paths p.val.2 <;>
        simp [choicePathEdge,PathChoices.pathData,h,PathChoices.sign,chosenOption,PathChoices.optionAt])
  xorBit chosenParity sign

private def chosenPhysicalTicks : WordQuery chosenEdgeWire (fun p =>
    List.replicate (p.val.1.choice ⟨p.val.2,p.property⟩).val true) :=
  let raw := WordQuery.id chosenEdgeWire
  (pathChoiceBit.choose chosenOptionRecord.right.right raw.left).castOutput
    (fun p => by unfold PathChoices.choice physicalOption; split <;> rfl)

private def choiceSingleton (p : ChoiceEdge) : Edges p.1.data.input.G :=
  if h : p.2 ∈ p.1.labels then {p.1.choice ⟨p.2,h⟩} else ∅

private def connectorSingletons : WordQuery choiceEdgeWire (fun p => setWord (choiceSingleton p)) :=
  let raw := WordQuery.id choiceEdgeWire
  let width := raw.right.pipe (choiceLabelTicks.reindex Sigma.fst)
  let w := width.reindex (Subtype.val : ChosenEdge → ChoiceEdge)
  let single := (chosenPhysicalTicks.pair (w.pair (WordQuery.const chosenEdgeWire []))).mapOutput
    Machine.singletonMask (fun p => Machine.runs_singletonMask (p.val.1.choice ⟨p.val.2,p.property⟩) [])
  let empty := width.mapOutput (output := fun p => setWord (∅ : Edges p.1.data.input.G))
    (Machine.mapWord (fun _ => [false]) []) fun p => by
    simpa [setWord, List.ofFn_const,List.flatMap_replicate] using
      Machine.runs_mapWord (fun _ => [false]) [] (List.replicate p.1.data.quotient.m true)
  ⟨edgeSelected.machine.chooseQuery single.machine empty.machine,fun p =>
    Machine.runs_chooseQuery _ _ _ (edgeSelected.runs p)
      (fun h => by
        have hp := of_decide_eq_true h
        simpa only [choiceSingleton,hp,dite_true,chosenEdgeWire] using single.runs ⟨p,hp⟩)
      (fun h => by
        have hp := of_decide_eq_false h
        simpa only [choiceSingleton,hp,dite_false] using empty.runs p)⟩

private def connectorsQuery : WordQuery PathChoices.wire (fun p => setWord p.connectors) :=
  let raw := WordQuery.id PathChoices.wire
  let records := (choiceLabelTicks.pair raw).indexedFramed (n := fun p => p.data.quotient.m)
    (dataWord := PathChoices.wire) (entry := fun p e => setWord (choiceSingleton ⟨p,e⟩)) connectorSingletons
  (choiceLabelTicks.pair records).mapOutput Machine.unionMasks fun p => by
    let xs : List (Edges p.data.input.G) := List.ofFn fun e : E p.data.quotient => choiceSingleton ⟨p,e⟩
    have hu : xs.toFinset.biUnion id = p.connectors := by
      ext f
      simp only [mem_biUnion,List.mem_toFinset,xs,List.mem_ofFn,id_eq,p.connectors_mem]
      constructor
      · rintro ⟨A,⟨e,rfl⟩,hf⟩
        by_cases he : e ∈ p.labels
        · exact ⟨⟨e,he⟩,(mem_singleton.mp (by simpa only [choiceSingleton,he,dite_true] using hf)).symm⟩
        · simp [choiceSingleton,he] at hf
      · rintro ⟨e,rfl⟩
        exact ⟨_,⟨e.val,rfl⟩,by simp [choiceSingleton,e.property]⟩
    simpa only [xs,List.map_ofFn,Function.comp_def,hu] using Machine.runs_unionMasks xs

end WeightedECSS.Bank
