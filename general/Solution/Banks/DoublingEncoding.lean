module

public import Solution.Banks.Doubling
import all Solution.Banks.Doubling
import all Solution.Banks.OptionSemantics
import all Solution.Banks.OptionEncoding
import all Solution.Banks.BankLeaders
import all Solution.Banks.ComplementaryLabels
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import Solution.Machines.ComponentMasks
import Solution.Machines.Conditional
import Solution.Machines.MaskOperations
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Use the stored alternate labels to materialize the doubled banks. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private structure DoubleInput where
  data : Data
  labels : Edges data.input.G
  leaders : labels ⊆ data.leaders

private def DoubleInput.word (a : DoubleInput) : Word := frameWord a.data.labelWord (setWord a.labels)

private def DoubleInput.cached (a : DoubleInput) : Word :=
  frameWord a.word (optionsTable a.data)

private def prepareDoubling : WordQuery DoubleInput.word DoubleInput.cached :=
  let raw := WordQuery.id DoubleInput.word
  raw.pair (raw.left.pipe (optionsTableQuery.reindex DoubleInput.data))

private abbrev DoubleIndex := (a : DoubleInput) × E a.data.input.G

private def doubleIndexWord (p : DoubleIndex) : Word :=
  frameWord (List.replicate p.2.val true) p.1.cached

private abbrev DoubleSelected := {p : DoubleIndex // p.2 ∈ p.1.labels}

private def doubleSelectedWord (p : DoubleSelected) : Word := doubleIndexWord p.val

private def doubleSelectedOption (p : DoubleSelected) : OptionIndex :=
  ⟨⟨p.val.1.data,p.val.2⟩,p.val.1.data.leader_option (p.val.1.leaders p.property)⟩

private def alternateTicks : WordQuery doubleSelectedWord
    (fun p => List.replicate (p.val.1.data.alternate p.val.2).val true) :=
  let raw := WordQuery.id doubleSelectedWord
  let record := (raw.left.batchLookup (n := fun p : DoubleSelected => p.val.1.data.input.G.m)
    (i := fun p => p.val.2) (record := fun p e => optionIndexWire ⟨p.val.1.data,e⟩) raw.right.right).castOutput
    (right := fun p => optionRecord (doubleSelectedOption p))
    (fun p => by
      have hp : p.val.2 ∈ p.val.1.data.options := (doubleSelectedOption p).property
      simp only [optionIndexWire,hp,dite_true]
      rfl)
  record.right.right.castOutput fun p => by
    have h : p.val.2 ∈ p.val.1.data.options := (doubleSelectedOption p).property
    rw [p.val.1.data.alternate_option h]
    rfl

private def alternateMask (p : DoubleIndex) : Edges p.1.data.input.G :=
  if p.2 ∈ p.1.labels then {p.1.data.alternate p.2} else ∅

private def doublingWidth : WordQuery DoubleInput.cached (fun a => List.replicate a.data.input.G.m true) :=
  (WordQuery.id DoubleInput.cached).left.left.left.pipe (dataLabelTicks.reindex DoubleInput.data)

private def alternateMaskQuery : WordQuery doubleIndexWord (fun p => setWord (alternateMask p)) :=
  let raw := WordQuery.id doubleIndexWord
  let width := raw.right.pipe (doublingWidth.reindex Sigma.fst)
  let w := width.reindex (Subtype.val : DoubleSelected → DoubleIndex)
  let single := (alternateTicks.pair (w.pair (WordQuery.const doubleSelectedWord []))).mapOutput
    Machine.singletonMask (fun p => Machine.runs_singletonMask (p.val.1.data.alternate p.val.2) [])
  let empty := width.mapOutput (output := fun p => setWord (∅ : Edges p.1.data.input.G))
    (Machine.mapWord (fun _ => [false]) []) fun p => by
      simpa [setWord,List.ofFn_const,List.flatMap_replicate] using
        Machine.runs_mapWord (fun _ => [false]) [] (List.replicate p.1.data.input.G.m true)
  let test := raw.left.maskBit raw.right.left.right
  ⟨test.machine.chooseQuery single.machine empty.machine,fun p =>
    Machine.runs_chooseQuery _ _ _ (test.runs p)
      (fun h => by
        have hp := of_decide_eq_true h
        simpa only [alternateMask,hp,ite_true,doubleSelectedWord] using single.runs ⟨p,hp⟩)
      (fun h => by
        have hp := of_decide_eq_false h
        simpa only [alternateMask,hp,ite_false] using empty.runs p)⟩

private def allAlternates : WordQuery DoubleInput.cached (fun p => setWord (p.labels.image p.data.alternate)) :=
  let raw := WordQuery.id DoubleInput.cached
  let batch := (doublingWidth.pair raw).indexedFramed (n := fun p => p.data.input.G.m)
    (dataWord := DoubleInput.cached) (entry := fun p e => setWord (alternateMask ⟨p,e⟩)) alternateMaskQuery
  (doublingWidth.pair batch).mapOutput Machine.unionMasks fun p => by
    let masks : List (Edges p.data.input.G) := List.ofFn fun e : E p.data.input.G => alternateMask ⟨p,e⟩
    have hu : masks.toFinset.biUnion id = p.labels.image p.data.alternate := by
      ext f
      simp only [masks,mem_biUnion,List.mem_toFinset,List.mem_ofFn,id_eq,mem_image]
      constructor
      · rintro ⟨A,⟨e,rfl⟩,hf⟩
        by_cases he : e ∈ p.labels
        · exact ⟨e,he,(mem_singleton.mp (by simpa only [alternateMask,he,ite_true] using hf)).symm⟩
        · simp [alternateMask,he] at hf
      · rintro ⟨e,he,rfl⟩
        exact ⟨_,⟨e,rfl⟩,by simp [alternateMask,he]⟩
    simpa only [masks,List.map_ofFn,Function.comp_def,hu] using Machine.runs_unionMasks masks

private def doubleBanksQuery : WordQuery DoubleInput.word (fun a => setWord (a.data.doubleBanks a.labels)) :=
  let raw := WordQuery.id DoubleInput.word
  (raw.right.pair (prepareDoubling.pipe allAlternates)).mapOutput (Machine.zipMasks (· || ·)) fun a => by
    have h := Machine.runs_zipMasks (· || ·) (setWord a.labels) (setWord (a.labels.image a.data.alternate)) (by simp [setWord])
    rwa [zipMasks_setWord (· || ·) _ _ (a.data.doubleBanks a.labels)
      (fun e => by simp only [Data.doubleBanks,mem_union,Bool.decide_or])] at h

end WeightedECSS.Bank
